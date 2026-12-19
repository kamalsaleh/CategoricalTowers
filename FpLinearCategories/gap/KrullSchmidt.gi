# SPDX-License-Identifier: GPL-2.0-or-later

# Only a proof of locality permits returning fail to the decomposition.
BindGlobal( "FP_LINEAR_FIND_PROJECTOR",
  function ( F, matrices, A, X )
    local p, test, d, values, coefficients, es;

    d := Length( matrices );
    if d = 1 then
        return fail;
    fi;
    p := FP_LINEAR_BASIS_PROJECTOR( F, matrices );
    if p <> fail then
        return p;
    fi;
    test := FP_LINEAR_IS_LOCAL_MATRIX_ALGEBRA( matrices, F );
    if test = true then
        return fail;
    fi;
    p := FP_LINEAR_SMALL_PROJECTOR( F, matrices );
    if p <> fail then
        return p;
    fi;
    # Before giving up or enumerating indefinitely, try the full
    # quotient of End(X). Its verified family replaces all partial
    # corner splittings, even if the current corner is proper.
    if IsIdenticalObj( F, Rationals ) then
        es := PrimitiveIdempotentsFromWedderburnDecomposition( A, X );
        if es <> fail and Length( es ) > 1 then
            return rec( family := es );
        fi;
    fi;
    if test = fail then
        Error( "no splitting element found and locality of the rational corner is undecided" );
    fi;
    # Only proved nonlocality permits an unbounded search.
    if IsIdenticalObj( F, Rationals ) then
        return FP_LINEAR_SPARSE_PROJECTOR( matrices, 5, infinity );
    fi;
    values := AsList( F );
    for coefficients in IteratorOfCartesianProduct( ListWithIdenticalEntries( d, values ) ) do
        p := FP_LINEAR_PRIMARY_PROJECTOR( F, Sum( [ 1 .. d ], i -> coefficients[i] * matrices[i] ) );
        if p <> fail then
            return p;
        fi;
    od;
    Error( "no projector found in a nonlocal finite algebra" );
end );

# For B of dimension n^2, try the action on a right ideal fB of
# dimension n. A faithful action identifies B with all n by n matrices.
BindGlobal( "FP_LINEAR_DIAGONAL_PROJECTORS_OR_FAIL",
  function ( matrices, unit, p )
    local d, n, rank, f, ideal, action, inverse;

    d := Length( matrices );
    n := RootInt( d );
    if n < 3 or n^2 <> d then
        return fail;
    fi;
    rank := RankMat( p );
    if rank = n then
        f := unit * p;
    elif d - rank = n then
        f := unit - unit * p;
    else
        return fail;
    fi;
    ideal := BaseMat( List( matrices, m -> f * m ) );
    if Length( ideal ) <> n then
        return fail;
    fi;
    action := List( matrices, m -> Flat( List( ideal, w -> SolutionMat( ideal, w * m ) ) ) );
    if RankMat( action ) <> d then
        return fail;
    fi;
    # Pull back the diagonal matrix units in row-major order.
    inverse := action^-1;
    return List( [ 1 .. n ], i -> inverse[( i - 1 ) * n + i] );
end );

BindGlobal( "FP_LINEAR_ENDOMORPHISM_FIELD",
  function ( A )
    local k;

    k := CommutativeSemiringOfLinearCategory( A );
    if not IsHomalgInternalRingRep( k ) or not IsFieldForHomalg( k ) or
       not ( IsFinite( k!.ring ) or IsIdenticalObj( k!.ring, Rationals ) ) then
        Error( "endomorphism computations require an internal finite field or the rationals" );
    fi;
    return k!.ring;
end );

BindGlobal( "FP_LINEAR_RIGHT_MULTIPLICATION_MATRICES",
  function ( A, basis )
    return List( basis, b -> List( basis, c ->
        CoefficientsOfMorphism( A, PreCompose( A, c, b ) ) ) );
end );

InstallMethod( IsLocalEndomorphismAlgebra, [ IsCapCategory, IsCapCategoryObject ],
  function ( A, X )
    local basis, matrices;

    basis := BasisOfExternalHom( A, X, X );
    matrices := FP_LINEAR_RIGHT_MULTIPLICATION_MATRICES( A, basis );
    return FP_LINEAR_LOCALITY_WITH_WITNESSES( matrices, FP_LINEAR_ENDOMORPHISM_FIELD( A ) );
end );

InstallMethod( NontrivialIdempotentOfObject, [ IsCapCategory, IsCapCategoryObject ],
  function ( A, X )
    local basis, matrices, p, unit;

    basis := BasisOfExternalHom( A, X, X );
    if IsEmpty( basis ) then
        return fail;
    fi;
    matrices := FP_LINEAR_RIGHT_MULTIPLICATION_MATRICES( A, basis );
    p := FP_LINEAR_FIND_PROJECTOR( FP_LINEAR_ENDOMORPHISM_FIELD( A ), matrices, A, X );
    if IsRecord( p ) then
        return p.family[1];
    elif p = fail then
        return fail;
    fi;
    unit := CoefficientsOfMorphism( A, IdentityMorphism( A, X ) );
    return LinearCombinationOfMorphisms( A, X, unit * p, basis, X );
end );

InstallMethod( IsLocalEndomorphismAlgebra, [ IsCapCategoryObject ],
    X -> IsLocalEndomorphismAlgebra( CapCategory( X ), X ) );

InstallMethod( NontrivialIdempotentOfObject, [ IsCapCategoryObject ],
    X -> NontrivialIdempotentOfObject( CapCategory( X ), X ) );

BindGlobal( "FP_LINEAR_PRIMITIVE_PROJECTORS",
  function ( A, X )
    local F, coordinates, combine, basis, pending, result, e, rows, corner, matrices, p, f, unit, projectors;

    F := FP_LINEAR_ENDOMORPHISM_FIELD( A );
    coordinates := f -> CoefficientsOfMorphism( A, f );
    basis := BasisOfExternalHom( A, X, X );
    if IsEmpty( basis ) then
        return [];
    fi;
    combine := row -> LinearCombinationOfMorphisms( A, X, row, basis, X );
    pending := [ IdentityMorphism( A, X ) ];
    result := [];
    while not IsEmpty( pending ) do
        e := Remove( pending );
        corner := FP_LINEAR_CORNER_REPRESENTATION( A, e, basis, coordinates, combine );
        rows := corner.rows;
        matrices := corner.matrices;
        p := FP_LINEAR_FIND_PROJECTOR( F, matrices, A, X );
        if IsRecord( p ) then
            return p.family;
        elif p = fail then
            Add( result, e );
        else
            unit := SolutionMat( rows, coordinates( e ) );
            if IsIdenticalObj( F, Rationals ) then
                projectors := FP_LINEAR_DIAGONAL_PROJECTORS_OR_FAIL( matrices, unit, p );
                if projectors <> fail then
                    Append( result, List( projectors, row -> combine( row * rows ) ) );
                    continue;
                fi;
            fi;
            f := combine( unit * p * rows );
            Add( pending, e - f );
            Add( pending, f );
        fi;
    od;
    return result;
end );

# Restrict the regular representation algorithm to its supported scalars.
BindGlobal( "FP_LINEAR_HAS_ENDOMORPHISM_FIELD", function ( C )
    local k;

    if not ( HasIsHomFiniteLinearCategory( C ) and IsHomFiniteLinearCategory( C )
             and HasCommutativeSemiringOfLinearCategory( C ) ) then
        return false;
    fi;
    k := CommutativeSemiringOfLinearCategory( C );
    return IsHomalgInternalRingRep( k ) and IsFieldForHomalg( k ) and
        ( IsFinite( k!.ring ) or IsIdenticalObj( k!.ring, Rationals ) );
end );

# Expose the categorical dependencies of the algebra routines to CAP.
CAP_INTERNAL_ADD_REPLACEMENTS_FOR_METHOD_RECORD( rec(
    FP_LINEAR_PRIMITIVE_PROJECTORS := [
        [ "IdentityMorphism", 1 ], [ "BasisOfExternalHom", 1 ],
        [ "PreCompose", 1 ], [ "CoefficientsOfMorphism", 1 ],
        [ "LinearCombinationOfMorphisms", 1 ], [ "SubtractionForMorphisms", 1 ] ],
    FP_LINEAR_TEST_PRIMITIVITY := [
        [ "IsIdempotent", 1 ], [ "IsZeroForMorphisms", 1 ],
        [ "BasisOfExternalHom", 1 ], [ "PreCompose", 1 ],
        [ "CoefficientsOfMorphism", 1 ], [ "LinearCombinationOfMorphisms", 1 ] ],
) );

AddDerivationToCAP( PrimitiveIdempotentsOfIdentity,
    "Split the regular representation of the endomorphism algebra into primitive corners",
    [ [ IdentityMorphism, 1 ], [ BasisOfExternalHom, 1 ], [ PreCompose, 1 ],
      [ CoefficientsOfMorphism, 1 ], [ LinearCombinationOfMorphisms, 1 ], [ SubtractionForMorphisms, 1 ] ],
    { cat, a } -> FP_LINEAR_PRIMITIVE_PROJECTORS( cat, a )
    : CategoryFilter := FP_LINEAR_HAS_ENDOMORPHISM_FIELD );

InstallMethod( PrimitiveIdempotentsOfObject, [ IsCapCategory, IsCapCategoryObject ],
  function ( A, X )
    if CanCompute( A, "PrimitiveIdempotentsOfIdentity" ) then
        return PrimitiveIdempotentsOfIdentity( A, X );
    fi;
    return FP_LINEAR_PRIMITIVE_PROJECTORS( A, X );
end );

InstallMethod( KrullSchmidtDecomposition,
        [ IsCapCategory, IsCapCategoryObject ],
  function ( C, M )
    local es, splittings;

    if CanCompute( C, "KrullSchmidtDecompositionOfObjectOrFail" ) then
        splittings := KrullSchmidtDecompositionOfObjectOrFail( M );
        if splittings = fail then
            Error( "no decomposition found; use KrullSchmidtDecompositionOfObjectOrFail to handle failure" );
        fi;
        return rec( embeddings := splittings[1], projections := splittings[2],
            summands := List( splittings[1], Source ),
            idempotents := ListN( splittings[2], splittings[1], { p, i } -> PreCompose( C, p, i ) ) );
    fi;
    es := PrimitiveIdempotentsOfObject( M );
    splittings := List( es, IdempotentSplittingOrFail );
    if fail in splittings then
        Error( "could not split all primitive idempotents" );
    fi;
    return rec( idempotents := es, summands := List( splittings, s -> Source( s[1] ) ),
                embeddings := List( splittings, s -> s[1] ),
                projections := List( splittings, s -> s[2] ) );
end );

InstallMethod( IndecomposableSummands, [ IsCapCategory, IsCapCategoryObject ],
  function ( C, M )
    if CanCompute( C, "IndecomposableSummandsOfObject" ) then
        return IndecomposableSummandsOfObject( C, M );
    fi;
    return KrullSchmidtDecomposition( M ).summands;
end );

InstallMethod( IsIndecomposable, [ IsCapCategory, IsCapCategoryObject ],
  function ( C, M )
    if CanCompute( C, "IsIndecomposableObject" ) then
        return IsIndecomposableObject( C, M );
    fi;
    return Length( IndecomposableSummands( M ) ) = 1;
end );

InstallMethod( PrimitiveIdempotentsOfObject, [ IsCapCategoryObject ],
    M -> PrimitiveIdempotentsOfObject( CapCategory( M ), M ) );

InstallMethod( KrullSchmidtDecomposition, [ IsCapCategoryObject ],
    M -> KrullSchmidtDecomposition( CapCategory( M ), M ) );

InstallMethod( IndecomposableSummands, [ IsCapCategoryObject ],
    M -> IndecomposableSummands( CapCategory( M ), M ) );

InstallMethod( IsIndecomposable, [ IsCapCategoryObject ],
    M -> IsIndecomposable( CapCategory( M ), M ) );

# In an additive closure a formal sum already comes with splitting maps.
# A nonprimitive idempotent on a single entry need not split here.
InstallMethod( IsIndecomposable, [ IsAdditiveClosureCategory, IsAdditiveClosureObject ],
  function ( D, M )
    local C;

    C := UnderlyingCategory( D );
    if CanCompute( C, "IsZeroForObjects" ) and
       Number( ObjectList( M ), x -> not IsZeroForObjects( C, x ) ) > 1 then
        return false;
    fi;
    TryNextMethod( );
end );

BindGlobal( "FP_LINEAR_LOCAL_VERTEX_CLOSURE", NewFilter( "FP_LINEAR_LOCAL_VERTEX_CLOSURE" ) );

# Every formal sum is already a decomposition if all vertices have
# local endomorphism rings. An undecided rational corner is insufficient.
BindGlobal( "FP_LINEAR_HAS_LOCAL_VERTICES", function ( D )
    local A;
    if not IsAdditiveClosureCategory( D ) then
        return false;
    fi;
    A := UnderlyingCategory( D );
    return IsFpAlgebroidFromDataTables( A ) and FP_LINEAR_HAS_ENDOMORPHISM_FIELD( A ) and
        ForAll( SetOfObjects( A ), x -> DimensionOfExternalHom( A, x, x ) = 1 or
            IsLocalEndomorphismAlgebra( x ) = true );
end );

InstallMethod( Finalize, [ IsAdditiveClosureCategory ],
  function ( D )
    if not IsFinalized( D ) and FP_LINEAR_HAS_LOCAL_VERTICES( D ) then
        SetFilterObj( D, FP_LINEAR_LOCAL_VERTEX_CLOSURE );
        SetIsKrullSchmidtCategory( D, true );
    fi;
    TryNextMethod( );
end );

CAP_INTERNAL_ADD_REPLACEMENTS_FOR_METHOD_RECORD( rec(
    FP_LINEAR_SPLIT_BY_ENTRIES := [
        [ "ObjectConstructor", 1 ],
        [ "InjectionOfCofactorOfDirectSumWithGivenDirectSum", 1 ],
        [ "ProjectionInFactorOfDirectSumWithGivenDirectSum", 1 ],
        [ "IsZeroForMorphisms", 1 ],
        [ "PreCompose", 1 ],
        [ "IsIsomorphism", 1 ],
        [ "InverseForMorphisms", 1 ],
        [ "SubtractionForMorphisms", 1 ],
        [ "ZeroObject", 1 ],
        [ "ZeroMorphism", 1 ],
        [ "UniversalMorphismFromDirectSum", 1 ],
        [ "UniversalMorphismIntoDirectSum", 1 ] ],
) );

BindGlobal( "FP_LINEAR_ENTRY_SPLITTING_OPERATIONS",
    [ [ ObjectConstructor, 1 ],
      [ InjectionOfCofactorOfDirectSumWithGivenDirectSum, 1 ],
      [ ProjectionInFactorOfDirectSumWithGivenDirectSum, 1 ],
      [ IsZeroForMorphisms, 1 ],
      [ PreCompose, 1 ],
      [ IsIsomorphism, 1 ],
      [ InverseForMorphisms, 1 ],
      [ SubtractionForMorphisms, 1 ],
      [ ZeroObject, 1 ],
      [ ZeroMorphism, 1 ],
      [ UniversalMorphismFromDirectSum, 1 ],
      [ UniversalMorphismIntoDirectSum, 1 ] ] );

AddDerivationToCAP( IdempotentSplitting,
    "Split idempotents by invertible entries between indecomposable vertices",
    FP_LINEAR_ENTRY_SPLITTING_OPERATIONS,
  function ( cat, e )
    local pair;
    pair := FP_LINEAR_SPLIT_BY_ENTRIES( cat, e );
    Assert( 0, pair <> fail );
    return pair;
end : CategoryFilter := FP_LINEAR_LOCAL_VERTEX_CLOSURE );

# Without a locality certificate, an invertible entry still gives a
# retract. A stalled residual is inconclusive, even after good pivots.
AddDerivationToCAP( IdempotentSplittingOrFail,
    "Try to split the entire projector by invertible entries",
    FP_LINEAR_ENTRY_SPLITTING_OPERATIONS,
    { cat, e } -> FP_LINEAR_SPLIT_BY_ENTRIES( cat, e )
    : CategoryFilter := D -> IsAdditiveClosureCategory( D ) and
        not FP_LINEAR_LOCAL_VERTEX_CLOSURE( D ) and
        IsFpAlgebroidFromDataTables( UnderlyingCategory( D ) ) and
        FP_LINEAR_HAS_ENDOMORPHISM_FIELD( D ) );

AddDerivationToCAP( KrullSchmidtDecompositionOfObject,
    "Read off the summands of a formal sum of indecomposable vertices",
    [ [ ObjectConstructor, 2 ], [ InjectionOfCofactorOfDirectSumWithGivenDirectSum, 2 ],
      [ ProjectionInFactorOfDirectSumWithGivenDirectSum, 2 ] ],
  function ( cat, a )
    local diagram, indices;
    diagram := List( ObjectList( a ), x -> ObjectConstructor( cat, [ x ] ) );
    indices := [ 1 .. Length( diagram ) ];
    return [ List( indices, i -> InjectionOfCofactorOfDirectSumWithGivenDirectSum( cat, diagram, i, a ) ),
             List( indices, i -> ProjectionInFactorOfDirectSumWithGivenDirectSum( cat, diagram, i, a ) ) ];
end : CategoryFilter := FP_LINEAR_LOCAL_VERTEX_CLOSURE );

InstallMethod( KrullSchmidtDecomposition, [ IsAdditiveClosureCategory, IsAdditiveClosureObject ],
  function ( D, M )
    local objects, diagram, indices, embeddings, projections;

    if CanCompute( D, "KrullSchmidtDecompositionOfObject" ) then
        TryNextMethod( );
    fi;
    objects := ObjectList( M );
    if Length( objects ) < 2 or not CanCompute( D, "IsZeroForObjects" ) then
        TryNextMethod( );
    fi;
    diagram := List( objects, x -> ObjectConstructor( D, [ x ] ) );
    indices := Filtered( [ 1 .. Length( diagram ) ], i -> not IsZeroForObjects( D, diagram[i] ) );
    if not ForAll( indices, i -> Length( PrimitiveIdempotentsOfObject( diagram[i] ) ) = 1 ) then
        TryNextMethod( );
    fi;

    embeddings := List( indices, i -> InjectionOfCofactorOfDirectSumWithGivenDirectSum( D, diagram, i, M ) );
    projections := List( indices, i -> ProjectionInFactorOfDirectSumWithGivenDirectSum( D, diagram, i, M ) );
    return rec( idempotents := ListN( projections, embeddings, { p, e } -> PreCompose( D, p, e ) ),
                summands := diagram{indices}, embeddings := embeddings, projections := projections );
end );

# Lift representatives in the right regular algebra in the supplied order.
BindGlobal( "FP_LINEAR_LIFT_PROJECTORS",
  function ( A, X, basis, representatives )
    local d, unit, remaining, result, lift, e, bound;

    d := Length( basis );
    unit := CoefficientsOfMorphism( A, IdentityMorphism( A, X ) );
    remaining := IdentityMat( d );
    result := [];
    for lift in representatives do
        # Work in the complementary corner to preserve orthogonality.
        e := remaining * lift * remaining;
        # The polynomial 3t^2 - 2t^3 squares the idempotency defect
        # up to a polynomial factor. The radical satisfies J^d = 0.
        bound := 1;
        while bound < d and e^2 <> e do
            e := 3*e^2 - 2*e^3;
            bound := 2*bound;
        od;
        Add( result, LinearCombinationOfMorphisms( A, X, unit * e, basis, X ) );
        remaining := remaining - e;
    od;
    return result;
end );

InstallMethod( PrimitiveIdempotentsFromSplitQuotient,
        [ IsCapCategory, IsCapCategoryObject, IsList ],
  function ( A, X, blocks )
    local basis, d, valid, matrices, images, size, i, j, block, offset,
          representatives, lift, units;

    if not IsIdenticalObj( FP_LINEAR_ENDOMORPHISM_FIELD( A ), Rationals ) then
        Error( "the split quotient method requires rational coefficients" );
    fi;
    basis := BasisOfExternalHom( A, X, X );
    d := Length( basis );
    if d = 0 and IsEmpty( blocks ) then
        return [];
    fi;
    valid := B -> IsDenseList( B ) and Length( B ) = d and
        ForAll( B, m -> IsMatrix( m ) and Length( m ) = Length( B[1] ) and
            Length( m[1] ) = Length( m ) and ForAll( Flat( m ), IsRat ) );
    if d = 0 or IsEmpty( blocks ) or not IsDenseList( blocks ) or not ForAll( blocks, valid ) then
        return fail;
    fi;
    matrices := FP_LINEAR_RIGHT_MULTIPLICATION_MATRICES( A, basis );
    images := List( [ 1 .. d ], i -> Flat( List( blocks, B -> B[i] ) ) );
    size := Length( images[1] );
    # Surjectivity onto a semisimple algebra kills the radical.
    # Equality of dimensions then identifies the kernel.
    if RankMat( images ) <> size or
       d - size <> Dimension( RadicalOfAlgebra( AlgebraWithOne( Rationals, matrices, "basis" ) ) ) then
        return fail;
    fi;
    for i in [ 1 .. d ] do
        for j in [ 1 .. d ] do
            if matrices[j][i] * images <> Flat( List( blocks, B -> B[i] * B[j] ) ) then
                return fail;
            fi;
        od;
    od;
    representatives := [];
    offset := 0;
    units := IdentityMat( size );
    for block in blocks do
        for i in [ 1 .. Length( block[1] ) ] do
            lift := SolutionMat( images, units[offset + ( i - 1 ) * Length( block[1] ) + i] );
            Add( representatives, Sum( ListN( lift, matrices, { c, m } -> c*m ) ) );
        od;
        offset := offset + Length( block[1] )^2;
    od;
    return FP_LINEAR_LIFT_PROJECTORS( A, X, basis, representatives );
end );

InstallMethod( PrimitiveIdempotentsFromSplitQuotient, [ IsCapCategoryObject, IsList ],
    { X, blocks } -> PrimitiveIdempotentsFromSplitQuotient( CapCategory( X ), X, blocks ) );

BindGlobal( "FP_LINEAR_TEST_PRIMITIVITY",
  function ( A, e )
    local X, basis, combine, corner;

    X := Source( e );
    if not IsIdenticalObj( A, CapCategory( e ) ) or not IsEqualForObjects( A, X, Range( e ) ) or
       IsZeroForMorphisms( A, e ) or not IsCongruentForMorphisms( A, PreCompose( A, e, e ), e ) then
        return false;
    fi;
    basis := BasisOfExternalHom( A, X, X );
    combine := row -> LinearCombinationOfMorphisms( A, X, row, basis, X );
    corner := FP_LINEAR_CORNER_REPRESENTATION( A, e, basis, f -> CoefficientsOfMorphism( A, f ), combine );
    return FP_LINEAR_LOCALITY_WITH_WITNESSES( corner.matrices, FP_LINEAR_ENDOMORPHISM_FIELD( A ) );
end );

# The legacy diagnostic can return fail. Never cache an undecided test
# as a boolean property of a CAP morphism.
AddDerivationToCAP( IsPrimitiveIdempotentMorphism,
    "Test locality in the corner algebra without choosing a splitting",
    [ [ IsIdempotent, 1 ], [ IsZeroForMorphisms, 1 ], [ BasisOfExternalHom, 1 ],
      [ PreCompose, 1 ], [ CoefficientsOfMorphism, 1 ], [ LinearCombinationOfMorphisms, 1 ] ],
  function ( cat, e )
    local result;

    result := FP_LINEAR_TEST_PRIMITIVITY( cat, e );
    if result = fail then
        Error( "locality of the corner algebra is undecided" );
    fi;
    return result;
end : CategoryFilter := FP_LINEAR_HAS_ENDOMORPHISM_FIELD );

InstallMethod( IsPrimitiveIdempotent, [ IsCapCategory, IsCapCategoryMorphism ],
    FP_LINEAR_TEST_PRIMITIVITY );

InstallMethod( IsPrimitiveIdempotent, [ IsCapCategoryMorphism ],
    e -> IsPrimitiveIdempotent( CapCategory( e ), e ) );

InstallMethod( VerifyPrimitiveIdempotents, [ IsCapCategory, IsCapCategoryObject, IsList ],
  function ( A, X, family )
    local i, j, checks;

    if not IsIdenticalObj( A, CapCategory( X ) ) or not IsDenseList( family ) then
        return false;
    fi;
    if IsEmpty( family ) then
        return IsZeroForMorphisms( A, IdentityMorphism( A, X ) );
    fi;
    if not ForAll( family, e -> IsCapCategoryMorphism( e ) and IsIdenticalObj( CapCategory( e ), A )
            and IsEqualForObjects( A, Source( e ), X ) and IsEqualForObjects( A, Range( e ), X ) )
       or not IsCongruentForMorphisms( A, Sum( family ), IdentityMorphism( A, X ) ) then
        return false;
    fi;
    for i in [ 1 .. Length( family ) ] do
        for j in [ 1 .. i - 1 ] do
            if not IsZeroForMorphisms( A, PreCompose( A, family[i], family[j] ) ) or
               not IsZeroForMorphisms( A, PreCompose( A, family[j], family[i] ) ) then
                return false;
            fi;
        od;
    od;
    checks := List( family, e -> IsPrimitiveIdempotent( A, e ) );
    if false in checks then
        return false;
    elif fail in checks then
        return fail;
    fi;
    return true;
end );

InstallMethod( VerifyPrimitiveIdempotents, [ IsCapCategoryObject, IsList ],
    { X, family } -> VerifyPrimitiveIdempotents( CapCategory( X ), X, family ) );

BindGlobal( "FP_LINEAR_DESCEND_RETRACTS",
  function ( Q, X, d, survives )
    local projectors, keep, summands;
    # A retract vanishes exactly when its projector vanishes. Keep the
    # original positions, even for repeated isomorphic summands.
    projectors := List( d.idempotents, e -> MorphismConstructor( Q, X, e, X ) );
    keep := PositionsProperty( projectors, survives );
    summands := List( d.summands{keep}, Y -> ObjectConstructor( Q, Y ) );
    return rec( summands := summands, idempotents := projectors{keep},
        embeddings := ListN( summands, d.embeddings{keep},
            { Y, i } -> MorphismConstructor( Q, Y, i, X ) ),
        projections := ListN( summands, d.projections{keep},
            { Y, p } -> MorphismConstructor( Q, X, p, Y ) ) );
end );

BindGlobal( "FP_LINEAR_DESCEND_PAIR",
  function ( Q, X, pair, compose, survives )
    local d;
    d := FP_LINEAR_DESCEND_RETRACTS( Q, X,
        rec( embeddings := pair[1], projections := pair[2], summands := List( pair[1], Source ),
             idempotents := ListN( pair[2], pair[1], compose ) ), survives );
    SetKrullSchmidtDecompositionFromAmbientCategory( X, d );
    return d;
end );

InstallMethod( KrullSchmidtDecompositionFromAmbientCategory, [ IsQuotientCategoryObject ],
    X -> KrullSchmidtDecompositionFromAmbientCategory( CapCategory( X ), X ) );

InstallMethod( KrullSchmidtDecompositionFromAmbientCategory,
    [ IsQuotientCategory and IsAdditiveCategory, IsQuotientCategoryObject ],
  function ( Q, X )
    local d;

    if not IsIdenticalObj( Q, CapCategory( X ) ) then
        Error( "the object must belong to the supplied quotient category" );
    fi;
    d := KrullSchmidtDecomposition( UnderlyingCell( X ) );
    return FP_LINEAR_DESCEND_RETRACTS( Q, X, d, e -> not IsZeroForMorphisms( Q, e ) );
end );

# Empirical crossover for cold decompositions. Compare exact integers,
# including the zero algebra, without forming a ratio.
BindGlobal( "FP_LINEAR_PREFER_AMBIENT_DIMENSIONS",
    { a, q } -> 5 * q > 4 * a );

BindGlobal( "FP_LINEAR_PREFER_AMBIENT_DECOMPOSITION",
  function ( Q, X )
    local T, C, H;

    if HasPrimitiveIdempotentsOfIdentity( X ) or HasPrimitiveIdempotentsOfObject( X ) or
       ValueOption( "UseQuotientDimensionHeuristic" ) = false then
        return false;
    fi;
    T := UnderlyingCell( X );
    C := CapCategory( T );
    # Compare ranks over the same field. Never build two external bases
    # to decide, or assume a specialised ambient splitting method exists.
    if not HasRangeCategoryOfHomomorphismStructure( C ) or
       not HasRangeCategoryOfHomomorphismStructure( Q ) then
        return false;
    fi;
    H := RangeCategoryOfHomomorphismStructure( C );
    if not IsIdenticalObj( H, RangeCategoryOfHomomorphismStructure( Q ) ) or
       not IsCategoryOfRows( H ) or
       not IsFieldForHomalg( CommutativeSemiringOfLinearCategory( H ) ) or
       not CanCompute( Q, "HomomorphismStructureOnObjects" ) or
       not CanCompute( C, "HomomorphismStructureOnObjects" ) or
       not CanCompute( C, "BasisOfExternalHom" ) or
       not CanCompute( C, "CoefficientsOfMorphism" ) then
        return false;
    fi;
    if CanCompute( C, "DimensionOfExternalHom" ) and CanCompute( Q, "DimensionOfExternalHom" ) then
        return FP_LINEAR_PREFER_AMBIENT_DIMENSIONS(
            DimensionOfExternalHom( C, T, T ), DimensionOfExternalHom( Q, X, X ) ) and
            CanSplitIdempotents( C, T );
    fi;
    return FP_LINEAR_PREFER_AMBIENT_DIMENSIONS(
        RankOfObject( HomomorphismStructureOnObjects( T, T ) ),
        RankOfObject( HomomorphismStructureOnObjects( X, X ) ) ) and
        CanSplitIdempotents( C, T );
end );

# A cached failure is not a family of retracts.
BindGlobal( "FP_LINEAR_HAS_CACHED_DECOMPOSITION",
    X -> HasKrullSchmidtDecompositionOfObject( X ) or
         HasKrullSchmidtDecomposition( X ) or
         ( HasKrullSchmidtDecompositionOfObjectOrFail( X ) and
           KrullSchmidtDecompositionOfObjectOrFail( X ) <> fail ) );

# Both operations can reuse a certified family of splittings.
BindGlobal( "FP_LINEAR_QUOTIENT_DECOMPOSITION",
  function ( Q, X )
    if not IsIdenticalObj( Q, CapCategory( X ) ) then
        Error( "the object must belong to the supplied quotient category" );
    fi;
    if HasKrullSchmidtDecomposition( X ) then
        return KrullSchmidtDecomposition( X );
    fi;
    if HasKrullSchmidtDecompositionFromAmbientCategory( X ) or
       FP_LINEAR_HAS_CACHED_DECOMPOSITION( UnderlyingCell( X ) ) then
        return KrullSchmidtDecompositionFromAmbientCategory( X );
    fi;
    if CanCompute( Q, "BasisOfExternalHom" ) and CanCompute( Q, "CoefficientsOfMorphism" ) then
        return fail;
    fi;
    return KrullSchmidtDecompositionFromAmbientCategory( X );
end );

InstallMethod( KrullSchmidtDecomposition,
    [ IsQuotientCategory and IsAdditiveCategory, IsQuotientCategoryObject ],
  function ( Q, X )
    local d;
    d := FP_LINEAR_QUOTIENT_DECOMPOSITION( Q, X );
    if d = fail then
        if FP_LINEAR_PREFER_AMBIENT_DECOMPOSITION( Q, X ) then
            return KrullSchmidtDecompositionFromAmbientCategory( X );
        fi;
        TryNextMethod( );
    fi;
    return d;
end );

InstallMethod( PrimitiveIdempotentsOfObject,
    [ IsQuotientCategory and IsAdditiveCategory, IsQuotientCategoryObject ],
  function ( Q, X )
    local d;
    d := FP_LINEAR_QUOTIENT_DECOMPOSITION( Q, X );
    if d = fail then
        TryNextMethod( );
    fi;
    return d.idempotents;
end );

# Local endomorphism rings descend to local rings or the zero ring.
# Record this before CAP selects the derived operations.
InstallMethod( Finalize, [ IsQuotientCategory and IsAdditiveCategory ],
  function ( Q )
    local C;
    C := AmbientCategory( Q );
    if HasIsKrullSchmidtCategory( C ) and IsKrullSchmidtCategory( C ) and
       not HasIsKrullSchmidtCategory( Q ) then
        SetIsKrullSchmidtCategory( Q, true );
    fi;
    TryNextMethod( );
end );

AddDerivationToCAP( KrullSchmidtDecompositionOfObject,
    "Descend surviving indecomposable retracts along the quotient functor",
    [ [ KrullSchmidtDecompositionOfObject, 1, AmbientCategory ],
      [ PreCompose, 2, AmbientCategory ], [ IsZeroForMorphisms, 2 ] ],
  function ( cat, a )
    local ambient, pair, d;
    ambient := AmbientCategory( cat );
    if HasKrullSchmidtDecompositionFromAmbientCategory( a ) then
        d := KrullSchmidtDecompositionFromAmbientCategory( a );
    else
        pair := KrullSchmidtDecompositionOfObject( ambient, UnderlyingCell( a ) );
        d := FP_LINEAR_DESCEND_PAIR( cat, a, pair,
            { p, i } -> PreCompose( ambient, p, i ), e -> not IsZeroForMorphisms( cat, e ) );
    fi;
    return [ d.embeddings, d.projections ];
end : CategoryFilter := Q -> IsQuotientCategory( Q ) and HasIsKrullSchmidtCategory( Q ) and IsKrullSchmidtCategory( Q ),
      CategoryGetters := rec( ambient := AmbientCategory ),
      # Reserve unconditional descent for categories lacking a cheaper direct route.
      Weight := 10000 );

CAP_INTERNAL_ADD_REPLACEMENTS_FOR_METHOD_RECORD( rec(
    FP_LINEAR_LIFT_PROJECTOR := [ [ "CoefficientsOfMorphism", 1 ], [ "LinearCombinationOfMorphisms", 1 ],
        [ "PreCompose", 1 ], [ "IsCongruentForMorphisms", 1 ] ],
) );

AddDerivationToCAP( IdempotentSplitting,
    "Strictify a quotient idempotent and project its ambient splitting",
    [ [ IdempotentSplitting, 1, AmbientCategory ],
      [ CoefficientsOfMorphism, 1, AmbientCategory ],
      [ LinearCombinationOfMorphisms, 1, AmbientCategory ],
      [ PreCompose, 1, AmbientCategory ], [ MorphismConstructor, 2 ],
      [ IsCongruentForMorphisms, 1, AmbientCategory ], [ ObjectConstructor, 1 ] ],
  function ( cat, e )
    local ambient, s, X, Y;
    ambient := AmbientCategory( cat );
    s := IdempotentSplitting( ambient, FP_LINEAR_LIFT_PROJECTOR( ambient, UnderlyingCell( e ) ) );
    X := Source( e );
    Y := ObjectConstructor( cat, Source( s[1] ) );
    return [ MorphismConstructor( cat, Y, s[1], X ), MorphismConstructor( cat, X, s[2], Y ) ];
end : CategoryFilter := Q -> IsQuotientCategory( Q ) and FP_LINEAR_HAS_ENDOMORPHISM_FIELD( AmbientCategory( Q ) ),
      CategoryGetters := rec( ambient := AmbientCategory ) );

AddDerivationToCAP( KrullSchmidtDecompositionOfObject,
    "Reuse ambient retracts or split primitive idempotents in the quotient",
    [ [ PrimitiveIdempotentsOfIdentity, 1 ], [ IdempotentSplitting, 1 ] ],
  function ( cat, a )
    local d, pairs;
    if CanCompute( AmbientCategory( cat ), "KrullSchmidtDecompositionOfObject" ) and
       ( HasKrullSchmidtDecompositionFromAmbientCategory( a ) or
         FP_LINEAR_HAS_CACHED_DECOMPOSITION( UnderlyingCell( a ) ) or
         FP_LINEAR_PREFER_AMBIENT_DECOMPOSITION( cat, a ) ) then
        d := KrullSchmidtDecompositionFromAmbientCategory( a );
        return [ d.embeddings, d.projections ];
    fi;
    pairs := List( PrimitiveIdempotentsOfIdentity( cat, a ), e -> IdempotentSplitting( cat, e ) );
    return [ List( pairs, s -> s[1] ), List( pairs, s -> s[2] ) ];
end : CategoryFilter := Q -> IsQuotientCategory( Q ) and HasIsKrullSchmidtCategory( Q ) and IsKrullSchmidtCategory( Q ),
      WeightLoopMultiple := 1 );

# A quotient may kill an unsplittable summand. Handle the zero and
# identity classes before trying a particular strict lift upstairs.
AddDerivationToCAP( IdempotentSplittingOrFail,
    "Try to split a strict lift and descend its two maps",
    [ [ IdempotentSplittingOrFail, 1, AmbientCategory ],
      [ CoefficientsOfMorphism, 1, AmbientCategory ],
      [ LinearCombinationOfMorphisms, 1, AmbientCategory ],
      [ PreCompose, 1, AmbientCategory ], [ MorphismConstructor, 2 ],
      [ IsCongruentForMorphisms, 1, AmbientCategory ], [ ObjectConstructor, 1 ],
      [ IsZeroForMorphisms, 1 ], [ ZeroObject, 1 ], [ ZeroMorphism, 2 ],
      [ IdentityMorphism, 1 ], [ IsCongruentForMorphisms, 1 ] ],
  function ( cat, e )
    local ambient, s, X, Y;
    X := Source( e );
    if IsZeroForMorphisms( cat, e ) then
        Y := ZeroObject( cat );
        return [ ZeroMorphism( cat, Y, X ), ZeroMorphism( cat, X, Y ) ];
    elif IsCongruentForMorphisms( cat, e, IdentityMorphism( cat, X ) ) then
        return [ e, e ];
    fi;
    ambient := AmbientCategory( cat );
    s := IdempotentSplittingOrFail( ambient, FP_LINEAR_LIFT_PROJECTOR( ambient, UnderlyingCell( e ) ) );
    if s = fail then
        return fail;
    fi;
    Y := ObjectConstructor( cat, Source( s[1] ) );
    return [ MorphismConstructor( cat, Y, s[1], X ), MorphismConstructor( cat, X, s[2], Y ) ];
end : CategoryFilter := Q -> IsQuotientCategory( Q ) and FP_LINEAR_HAS_ENDOMORPHISM_FIELD( AmbientCategory( Q ) ),
      CategoryGetters := rec( ambient := AmbientCategory ) );

# A partial ambient decomposition is sufficient even when the quotient
# has no coordinates. Only cache a complete descended family.
AddDerivationToCAP( KrullSchmidtDecompositionOfObjectOrFail,
    "Descend an available ambient decomposition through an additive quotient",
    [ [ KrullSchmidtDecompositionOfObjectOrFail, 1, AmbientCategory ],
      [ IsZeroForObjects, 1 ], [ PreCompose, 2, AmbientCategory ], [ IsZeroForMorphisms, 2 ] ],
  function ( cat, a )
    local ambient, pair, d;
    if IsZeroForObjects( cat, a ) then
        return [ [ ], [ ] ];
    fi;
    if HasKrullSchmidtDecompositionFromAmbientCategory( a ) then
        d := KrullSchmidtDecompositionFromAmbientCategory( a );
    else
        ambient := AmbientCategory( cat );
        pair := KrullSchmidtDecompositionOfObjectOrFail( ambient, UnderlyingCell( a ) );
        if pair = fail then
            return fail;
        fi;
        d := FP_LINEAR_DESCEND_PAIR( cat, a, pair,
            { p, i } -> PreCompose( ambient, p, i ), e -> not IsZeroForMorphisms( cat, e ) );
    fi;
    return [ d.embeddings, d.projections ];
end : CategoryFilter := Q -> IsQuotientCategory( Q ) and HasIsAdditiveCategory( Q ) and IsAdditiveCategory( Q ),
      CategoryGetters := rec( ambient := AmbientCategory ),
      # Prefer the total dispatcher and the direct partial derivation.
      Weight := 20000 );
