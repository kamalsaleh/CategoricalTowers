# SPDX-License-Identifier: GPL-2.0-or-later

# Sufficient condition: every division factor is commutative or
# quaternion over Q. This bound passes to matrix rings, corners and
# quotients. In an additive closure each simple factor already occurs
# in a diagonal vertex corner. Do not infer this from finite type.
BindGlobal( "FP_LINEAR_KNOWN_DIVISION_FACTORS", NewFilter( "FP_LINEAR_KNOWN_DIVISION_FACTORS" ) );

BindGlobal( "FP_LINEAR_SUPPORTED_FACTORS", function ( C )
    local ranks;

    while ( ( IsAdditiveClosureCategory( C ) or IsIdempotentCompletion( C ) ) and HasUnderlyingCategory( C ) ) or
          ( IsQuotientCategory( C ) and HasAmbientCategory( C ) ) do
        if IsQuotientCategory( C ) then
            C := AmbientCategory( C );
        else
            C := UnderlyingCategory( C );
        fi;
    od;

    if FP_LINEAR_KNOWN_DIVISION_FACTORS( C ) or
       ( IsCategoryOfRows( C ) and HasUnderlyingRing( C ) and IsFieldForHomalg( UnderlyingRing( C ) ) ) then
        return true;
    elif IsFpAlgebroidFromDataTables( C ) and HasHomomorphismStructureOnObjectsRanks( C ) then
        # A noncommutative division algebra has dimension d^2 [Z:Q],
        # d >= 2. Below eight the only possibility is a Q-quaternion.
        ranks := HomomorphismStructureOnObjectsRanks( C );
        return ForAll( [ 1 .. Length( ranks ) ], i -> ranks[i][i] < 8 );
    fi;
    return false;
end );

# false certifies a local corner. fail is inconclusive and must discard
# every projector collected so far. A record replaces the entire family.
BindGlobal( "FP_LINEAR_FIND_PROJECTOR",
  function ( F, matrices, A, X )
    local p, test, d, values, coefficients, es;

    d := Length( matrices );
    if d = 1 then
        return false;
    fi;
    p := FP_LINEAR_BASIS_PROJECTOR( F, matrices );
    if p <> fail then
        return p;
    fi;
    test := FP_LINEAR_IS_LOCAL_MATRIX_ALGEBRA( matrices, F );
    if test = true then
        return false;
    fi;
    p := FP_LINEAR_SMALL_PROJECTOR( F, matrices );
    if p <> fail then
        return p;
    fi;
    # Before giving up or enumerating indefinitely, try the full
    # quotient of End(X). Its verified family replaces all partial
    # corner splittings, even if the current corner is proper.
    if IsIdenticalObj( F, Rationals ) and CanCompute( A, "IsCompleteFamilyOfPrimitiveOrthogonalIdempotentsOrFail" ) then
        es := FP_LINEAR_WEDDERBURN_PROJECTORS_OR_FAIL( A, X );
        if es <> fail and Length( es ) > 1 then
            return rec( family := es );
        fi;
    fi;
    # The only undecided case is a noncommutative simple quotient
    # of dimension greater than four. With the bound above this cannot
    # be a division ring, so exhaustive projector search terminates.
    if test = fail and not FP_LINEAR_SUPPORTED_FACTORS( A ) then
        return fail;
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

BindGlobal( "FP_LINEAR_LOCALITY_OF_ENDOMORPHISMS",
  function ( A, X )
    local basis, matrices, test;

    basis := BasisOfExternalHom( A, X, X );
    matrices := FP_LINEAR_RIGHT_MULTIPLICATION_MATRICES( A, basis );
    test := FP_LINEAR_LOCALITY_WITH_WITNESSES( matrices, FP_LINEAR_ENDOMORPHISM_FIELD( A ) );
    if test = fail and FP_LINEAR_SUPPORTED_FACTORS( A ) then
        return false;
    fi;
    return test;
end );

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
    if FP_LINEAR_HECKE.worker <> fail and IsIdenticalObj( F, Rationals ) and Length( basis ) > 1 then
        rows := FP_LINEAR_HECKE_FAMILY( FP_LINEAR_RIGHT_MULTIPLICATION_MATRICES( A, basis ) );
        if rows <> fail then
            return List( rows, combine );
        fi;
        # Keep the native search available if lattice reduction was inconclusive.
    fi;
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
            return fail;
        elif p = false then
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
BindGlobal( "FP_LINEAR_HAS_INTERNAL_ENDOMORPHISM_FIELD", function ( C )
    local k;

    if not ( HasIsHomFiniteLinearCategory( C ) and IsHomFiniteLinearCategory( C )
             and HasCommutativeSemiringOfLinearCategory( C ) ) then
        return false;
    fi;
    k := CommutativeSemiringOfLinearCategory( C );
    return IsHomalgInternalRingRep( k ) and IsFieldForHomalg( k );
end );

# Each normalized row is a linear combination of the original powers.
# Keep the pivots in insertion order. A dependent row leaves the basis
# unchanged and returns its coefficients in the original power basis.
BindGlobal( "FP_LINEAR_EXTEND_POWER_BASIS", function ( state, row )
    local pivots, rows, certificates, r, coeffs, i, a, pivot;

    pivots := state[1];
    rows := state[2];
    certificates := state[3];
    r := Length( rows );
    coeffs := ListWithIdenticalEntries( r, Zero( row[1] ) );
    for i in [ 1 .. r ] do
        a := row[pivots[i]];
        if not IsZero( a ) then
            row := row - a * rows[i];
            coeffs := coeffs + a * certificates[i];
        fi;
    od;
    pivot := PositionProperty( row, x -> not IsZero( x ) );
    if pivot = fail then
        return coeffs;
    fi;

    a := Inverse( row[pivot] );
    Add( pivots, pivot );
    Add( rows, a * row );
    Add( certificates, Concatenation( -a * coeffs, [ a ] ) );
    return fail;
end );

# The first dependence among positive powers gives f^s (1-u) = 0
# with u in (f). Thus u^n acts as the identity on (f^s) and belongs
# to (f^s) for n >= s. This avoids solving in the full endomorphism ring.
# A zero exponent signals a finished projector. Otherwise retain the
# last power, its exponent and the dimension for the two-sided solve.
BindGlobal( "FP_LINEAR_FITTING_PROBE", function ( cat, f, bound )
    local h, powers, state, r, row, d, coeffs, s, weights, u, n;

    h := PreCompose( cat, f, f );
    if IsCongruentForMorphisms( cat, h, f ) then
        return [ f, 0, 0 ];
    fi;

    powers := [ f ];
    state := [ [], [], [] ];
    row := CoefficientsOfMorphism( cat, f );
    FP_LINEAR_EXTEND_POWER_BASIS( state, row );
    d := Length( row );
    for r in [ 1 .. d ] do
        row := CoefficientsOfMorphism( cat, h );
        coeffs := FP_LINEAR_EXTEND_POWER_BASIS( state, row );
        if coeffs <> fail then
            break;
        fi;
        if r+1 >= bound then
            # Dense rational powers can cause severe coefficient growth
            # in the stabilized solve. Continue elimination when more
            # than a quarter of the coordinates are nonzero.
            if IsIdenticalObj( CommutativeSemiringOfLinearCategory( cat )!.ring, Rationals )
               and 4 * Number( row, x -> not IsZero( x ) ) > d then
                bound := infinity;
            else
                return [ h, r+1, d ];
            fi;
        fi;
        Add( powers, h );
        h := PreCompose( cat, h, f );
    od;

    s := PositionProperty( coeffs, c -> not IsZero( c ) );
    if s = fail then
        return [ h, 0, 0 ];
    fi;

    weights := Concatenation( List( [ s+1 .. r ], j -> -coeffs[j] / coeffs[s] ),
                              [ One( coeffs[s] ) / coeffs[s] ] );
    u := LinearCombinationOfMorphisms( cat, Source( f ), weights, powers{[ 1 .. r+1-s ]}, Source( f ) );
    n := 1;
    while n < s do
        u := PreCompose( cat, u, u );
        n := 2*n;
    od;

    return [ u, 0, 0 ];
end );

# Reuse the last tested power rather than starting again at f.
BindGlobal( "FP_LINEAR_ADAPTIVE_FITTING", function ( cat, f, bound )
    local probe, g, n, b;

    probe := FP_LINEAR_FITTING_PROBE( cat, f, bound );
    g := probe[1];
    n := probe[2];
    if n = 0 then
        return g;
    fi;
    while n < probe[3] do
        g := PreCompose( cat, g, g );
        n := 2*n;
    od;
    b := SolveLinearSystemInAbCategory( cat,
        [ [ PreCompose( cat, g, g ) ] ], [ [ g ] ], [ g ] )[1];
    return PreCompose( cat, PreCompose( cat, g, b ), g );
end );

CAP_INTERNAL_ADD_REPLACEMENTS_FOR_METHOD_RECORD( rec(
    FP_LINEAR_FITTING_PROBE := [ [ "PreCompose", 5 ], [ "IsCongruentForMorphisms", 1 ],
        [ "CoefficientsOfMorphism", 3 ], [ "LinearCombinationOfMorphisms", 1 ] ],
    FP_LINEAR_ADAPTIVE_FITTING := [ [ "PreCompose", 9 ], [ "IsCongruentForMorphisms", 1 ],
        [ "CoefficientsOfMorphism", 3 ], [ "LinearCombinationOfMorphisms", 1 ],
        [ "SolveLinearSystemInAbCategory", 1 ] ],
) );

AddDerivationToCAP( FittingIdempotent,
    "Compute the Fitting idempotent from coordinates of positive powers",
    [ [ PreCompose, 5 ], [ IsCongruentForMorphisms, 1 ],
      [ CoefficientsOfMorphism, 3 ], [ LinearCombinationOfMorphisms, 1 ] ],
    function ( cat, f )
        return FP_LINEAR_FITTING_PROBE( cat, f, infinity )[1];
    end : CategoryFilter := FP_LINEAR_HAS_INTERNAL_ENDOMORPHISM_FIELD );

AddDerivationToCAP( FittingIdempotent,
    "Test short power relations before solving a two-sided equation",
    [ [ PreCompose, 9 ], [ IsCongruentForMorphisms, 1 ],
      [ CoefficientsOfMorphism, 3 ], [ LinearCombinationOfMorphisms, 1 ],
      [ SolveLinearSystemInAbCategory, 1 ] ],
    function ( cat, f )
        return FP_LINEAR_ADAPTIVE_FITTING( cat, f, 4 );
    end : CategoryFilter := FP_LINEAR_HAS_INTERNAL_ENDOMORPHISM_FIELD );

BindGlobal( "FP_LINEAR_HAS_ENDOMORPHISM_FIELD", function ( C )
    local k;

    if not FP_LINEAR_HAS_INTERNAL_ENDOMORPHISM_FIELD( C ) then
        return false;
    fi;
    k := CommutativeSemiringOfLinearCategory( C );
    return IsFinite( k!.ring ) or IsIdenticalObj( k!.ring, Rationals );
end );

# Expose the categorical dependencies of the algebra routines to CAP.
CAP_INTERNAL_ADD_REPLACEMENTS_FOR_METHOD_RECORD( rec(
    FP_LINEAR_RIGHT_MULTIPLICATION_MATRICES := [ [ "PreCompose", 1 ], [ "CoefficientsOfMorphism", 1 ] ],
    FP_LINEAR_LOCALITY_OF_ENDOMORPHISMS := [
        [ "BasisOfExternalHom", 1 ], [ "PreCompose", 1 ], [ "CoefficientsOfMorphism", 1 ] ],
    FP_LINEAR_PRIMITIVE_PROJECTORS := [
        [ "IdentityMorphism", 1 ], [ "BasisOfExternalHom", 1 ],
        [ "PreCompose", 1 ], [ "CoefficientsOfMorphism", 1 ],
        [ "LinearCombinationOfMorphisms", 1 ], [ "SubtractionForMorphisms", 1 ] ],
    FP_LINEAR_TEST_PRIMITIVITY := [
        [ "IsIdempotent", 1 ], [ "IsZeroForMorphisms", 1 ],
        [ "BasisOfExternalHom", 1 ], [ "PreCompose", 1 ],
        [ "CoefficientsOfMorphism", 1 ], [ "LinearCombinationOfMorphisms", 1 ] ],
) );

BindGlobal( "FP_LINEAR_TOTAL_ENDOMORPHISM_FIELD", function ( C )
    return FP_LINEAR_HAS_ENDOMORPHISM_FIELD( C ) and
        ( IsFinite( CommutativeSemiringOfLinearCategory( C )!.ring ) or FP_LINEAR_SUPPORTED_FACTORS( C ) );
end );

AddDerivationToCAP( IsLocalEndomorphismRing,
    "Decide locality when all division factors are supported",
    [ [ BasisOfExternalHom, 1 ], [ PreCompose, 1 ], [ CoefficientsOfMorphism, 1 ] ],
    { cat, a } -> FP_LINEAR_LOCALITY_OF_ENDOMORPHISMS( cat, a )
    : CategoryFilter := FP_LINEAR_TOTAL_ENDOMORPHISM_FIELD );

# Give the partial searches a high cost so that wrapper methods take priority.
AddDerivationToCAP( IsLocalEndomorphismRingOrFail,
    "Try to certify locality in the right regular representation",
    [ [ BasisOfExternalHom, 1 ], [ PreCompose, 1 ], [ CoefficientsOfMorphism, 1 ] ],
    { cat, a } -> FP_LINEAR_LOCALITY_OF_ENDOMORPHISMS( cat, a )
    : CategoryFilter := C -> FP_LINEAR_HAS_ENDOMORPHISM_FIELD( C ) and not FP_LINEAR_TOTAL_ENDOMORPHISM_FIELD( C ),
      Weight := 1000 );

AddDerivationToCAP( NontrivialIdempotentOfObjectOrFail,
    "Find a proper projector in the right regular representation",
    [ [ BasisOfExternalHom, 1 ], [ PreCompose, 1 ], [ CoefficientsOfMorphism, 2 ],
      [ IdentityMorphism, 1 ], [ LinearCombinationOfMorphisms, 1 ] ],
  function ( cat, X )
    local basis, matrices, F, rows, row, p, unit;

    basis := BasisOfExternalHom( cat, X, X );
    if Length( basis ) <= 1 then
        return fail;
    fi;
    F := FP_LINEAR_ENDOMORPHISM_FIELD( cat );
    matrices := FP_LINEAR_RIGHT_MULTIPLICATION_MATRICES( cat, basis );
    rows := fail;
    if FP_LINEAR_HECKE.worker <> fail and IsIdenticalObj( F, Rationals ) then
        rows := FP_LINEAR_HECKE_FAMILY( matrices );
    fi;
    if rows = fail then
        p := FP_LINEAR_FIND_PROJECTOR( F, matrices, cat, X );
        if IsRecord( p ) then
            return p.family[1];
        elif p = fail or p = false then
            return fail;
        fi;
        unit := CoefficientsOfMorphism( cat, IdentityMorphism( cat, X ) );
        row := unit * p;
    elif Length( rows ) = 1 then
        return fail;
    else
        row := rows[1];
    fi;
    return LinearCombinationOfMorphisms( cat, X, row, basis, X );
end : CategoryFilter := FP_LINEAR_HAS_ENDOMORPHISM_FIELD );

AddDerivationToCAP( PrimitiveIdempotentsOfIdentity,
    "Split the regular representation of the endomorphism algebra into primitive corners",
    [ [ IdentityMorphism, 1 ], [ BasisOfExternalHom, 1 ], [ PreCompose, 1 ],
      [ CoefficientsOfMorphism, 1 ], [ LinearCombinationOfMorphisms, 1 ], [ SubtractionForMorphisms, 1 ] ],
    { cat, a } -> FP_LINEAR_PRIMITIVE_PROJECTORS( cat, a )
    : CategoryFilter := FP_LINEAR_TOTAL_ENDOMORPHISM_FIELD );

AddDerivationToCAP( PrimitiveIdempotentsOfIdentityOrFail,
    "Try to split the regular representation of the endomorphism algebra into primitive corners",
    [ [ IdentityMorphism, 1 ], [ BasisOfExternalHom, 1 ], [ PreCompose, 1 ],
      [ CoefficientsOfMorphism, 1 ], [ LinearCombinationOfMorphisms, 1 ], [ SubtractionForMorphisms, 1 ] ],
    { cat, a } -> FP_LINEAR_PRIMITIVE_PROJECTORS( cat, a )
    : CategoryFilter := C -> FP_LINEAR_HAS_ENDOMORPHISM_FIELD( C ) and not FP_LINEAR_TOTAL_ENDOMORPHISM_FIELD( C ),
      Weight := 1000 );

BindGlobal( "FP_LINEAR_LOCAL_VERTEX_CLOSURE", NewFilter( "FP_LINEAR_LOCAL_VERTEX_CLOSURE" ) );

# Every formal sum is already a decomposition if all nonzero vertices have
# local endomorphism rings. An undecided rational corner is insufficient.
BindGlobal( "FP_LINEAR_HAS_LOCAL_VERTICES", function ( D )
    local A;
    if not IsAdditiveClosureCategory( D ) then
        return false;
    fi;
    A := UnderlyingCategory( D );
    return IsFpAlgebroidFromDataTables( A ) and FP_LINEAR_HAS_ENDOMORPHISM_FIELD( A ) and
        ForAll( SetOfObjects( A ), x -> DimensionOfExternalHom( A, x, x ) <= 1 or
            FP_LINEAR_LOCALITY_OF_ENDOMORPHISMS( A, x ) = true );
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
    [ [ IsZeroForObjects, 2 ], [ ObjectConstructor, 2 ], [ InjectionOfCofactorOfDirectSumWithGivenDirectSum, 2 ],
      [ ProjectionInFactorOfDirectSumWithGivenDirectSum, 2 ] ],
  function ( cat, a )
    local diagram, indices;
    diagram := List( ObjectList( a ), x -> ObjectConstructor( cat, [ x ] ) );
    indices := PositionsProperty( diagram, x -> not IsZeroForObjects( cat, x ) );
    return [ List( indices, i -> InjectionOfCofactorOfDirectSumWithGivenDirectSum( cat, diagram, i, a ) ),
             List( indices, i -> ProjectionInFactorOfDirectSumWithGivenDirectSum( cat, diagram, i, a ) ) ];
end : CategoryFilter := FP_LINEAR_LOCAL_VERTEX_CLOSURE );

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

# The matrices in each block represent the external Hom basis in
# precomposition order. Check that the map onto the product of blocks
# is multiplicative and surjective with radical kernel before lifting.
BindGlobal( "FP_LINEAR_PROJECTORS_FROM_BLOCKS_OR_FAIL",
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

BindGlobal( "FP_LINEAR_TEST_PRIMITIVITY",
  function ( A, e )
    local X, basis, combine, corner, test;

    X := Source( e );
    if not IsIdenticalObj( A, CapCategory( e ) ) or not IsEqualForObjects( A, X, Range( e ) ) or
       IsZeroForMorphisms( A, e ) or not IsCongruentForMorphisms( A, PreCompose( A, e, e ), e ) then
        return false;
    fi;
    basis := BasisOfExternalHom( A, X, X );
    combine := row -> LinearCombinationOfMorphisms( A, X, row, basis, X );
    corner := FP_LINEAR_CORNER_REPRESENTATION( A, e, basis, f -> CoefficientsOfMorphism( A, f ), combine );
    test := FP_LINEAR_LOCALITY_WITH_WITNESSES( corner.matrices, FP_LINEAR_ENDOMORPHISM_FIELD( A ) );
    if test = fail and FP_LINEAR_SUPPORTED_FACTORS( A ) then
        return false;
    fi;
    return test;
end );

# The corner test can return fail. Never cache an undecided test
# as a boolean property of a CAP morphism.
AddDerivationToCAP( IsPrimitiveIdempotentMorphism,
    "Test locality in the corner algebra without choosing a splitting",
    [ [ IsIdempotent, 1 ], [ IsZeroForMorphisms, 1 ], [ BasisOfExternalHom, 1 ],
      [ PreCompose, 1 ], [ CoefficientsOfMorphism, 1 ], [ LinearCombinationOfMorphisms, 1 ] ],
    { cat, e } -> FP_LINEAR_TEST_PRIMITIVITY( cat, e )
    : CategoryFilter := FP_LINEAR_TOTAL_ENDOMORPHISM_FIELD );

AddDerivationToCAP( IsPrimitiveIdempotentMorphismOrFail,
    "Test locality of the corner and preserve an undecided result",
    [ [ IsIdempotent, 1 ], [ IsZeroForMorphisms, 1 ], [ BasisOfExternalHom, 1 ],
      [ PreCompose, 1 ], [ CoefficientsOfMorphism, 1 ], [ LinearCombinationOfMorphisms, 1 ] ],
    { cat, e } -> FP_LINEAR_TEST_PRIMITIVITY( cat, e )
    : CategoryFilter := C -> FP_LINEAR_HAS_ENDOMORPHISM_FIELD( C ) and not FP_LINEAR_TOTAL_ENDOMORPHISM_FIELD( C ),
      Weight := 1000 );

# Keep the original positions, including repeated isomorphic summands.
# A retract vanishes precisely when its projector vanishes.
BindGlobal( "FP_LINEAR_DESCEND_PAIR",
  function ( Q, X, pair, compose, survives )
    local projectors, keep, summands;

    projectors := ListN( pair[2], pair[1], compose );
    keep := PositionsProperty( projectors, e -> survives( MorphismConstructor( Q, X, e, X ) ) );
    summands := List( pair[1]{keep}, i -> ObjectConstructor( Q, Source( i ) ) );
    return [ ListN( summands, pair[1]{keep}, { Y, i } -> MorphismConstructor( Q, Y, i, X ) ),
             ListN( summands, pair[2]{keep}, { Y, p } -> MorphismConstructor( Q, X, p, Y ) ) ];
end );

# Empirical crossover for cold decompositions. Compare exact integers,
# including the zero algebra, without forming a ratio.
BindGlobal( "FP_LINEAR_PREFER_AMBIENT_DIMENSIONS",
    { a, q } -> 5 * q > 4 * a );

BindGlobal( "FP_LINEAR_PREFER_AMBIENT_DECOMPOSITION",
  function ( Q, X )
    local T, C, H;

    if HasPrimitiveIdempotentsOfIdentity( X ) or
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
            CanCompute( C, "KrullSchmidtDecompositionOfObject" );
    fi;
    return FP_LINEAR_PREFER_AMBIENT_DIMENSIONS(
        RankOfObject( HomomorphismStructureOnObjects( T, T ) ),
        RankOfObject( HomomorphismStructureOnObjects( X, X ) ) ) and
        CanCompute( C, "KrullSchmidtDecompositionOfObject" );
end );

# A cached failure is not a family of retracts.
BindGlobal( "FP_LINEAR_HAS_CACHED_DECOMPOSITION",
    X -> HasKrullSchmidtDecompositionOfObject( X ) or
         ( HasKrullSchmidtDecompositionOfObjectOrFail( X ) and
           KrullSchmidtDecompositionOfObjectOrFail( X ) <> fail ) );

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
    local ambient, pair;
    ambient := AmbientCategory( cat );
    pair := KrullSchmidtDecompositionOfObject( ambient, UnderlyingCell( a ) );
    return FP_LINEAR_DESCEND_PAIR( cat, a, pair,
        { p, i } -> PreCompose( ambient, p, i ), e -> not IsZeroForMorphisms( cat, e ) );
end : CategoryFilter := Q -> IsQuotientCategory( Q ) and HasIsKrullSchmidtCategory( Q ) and IsKrullSchmidtCategory( Q ),
      CategoryGetters := rec( ambient := AmbientCategory ),
      # Reserve unconditional descent for categories lacking a cheaper direct route.
      Weight := 10000 );

AddDerivationToCAP( IdempotentSplitting,
    "Strictify a quotient idempotent and project its ambient splitting",
    [ [ IdempotentSplitting, 1, AmbientCategory ],
      [ FittingIdempotent, 1, AmbientCategory ],
      [ MorphismConstructor, 2 ], [ ObjectConstructor, 1 ] ],
  function ( cat, e )
    local ambient, s, X, Y;
    ambient := AmbientCategory( cat );
    s := IdempotentSplitting( ambient, FittingIdempotent( ambient, UnderlyingCell( e ) ) );
    X := Source( e );
    Y := ObjectConstructor( cat, Source( s[1] ) );
    return [ MorphismConstructor( cat, Y, s[1], X ), MorphismConstructor( cat, X, s[2], Y ) ];
end : CategoryFilter := IsQuotientCategory,
      CategoryGetters := rec( ambient := AmbientCategory ) );

# Optional optimisation. The direct derivation remains available even
# if the ambient category cannot decompose its objects.
BindGlobal( "FP_LINEAR_DESCEND_AMBIENT_DECOMPOSITION",
  function ( cat, a )
    local ambient, T, pair;

    ambient := AmbientCategory( cat );
    T := UnderlyingCell( a );
    if HasKrullSchmidtDecompositionOfObjectOrFail( T ) and
       KrullSchmidtDecompositionOfObjectOrFail( T ) <> fail then
        pair := KrullSchmidtDecompositionOfObjectOrFail( T );
    else
        pair := KrullSchmidtDecompositionOfObject( T );
    fi;
    return FP_LINEAR_DESCEND_PAIR( cat, a, pair,
        { p, i } -> PreCompose( ambient, p, i ), e -> not IsZeroForMorphisms( cat, e ) );
end );

AddDerivationToCAP( KrullSchmidtDecompositionOfObject,
    "Reuse ambient retracts or split primitive idempotents in the quotient",
    [ [ PrimitiveIdempotentsOfIdentity, 1 ], [ IdempotentSplitting, 1 ] ],
  function ( cat, a )
    local ambient, T, pairs;
    ambient := AmbientCategory( cat );
    T := UnderlyingCell( a );
    if CanCompute( ambient, "KrullSchmidtDecompositionOfObject" ) and
       ( ValueOption( "UseAmbientDecomposition" ) = true or
         FP_LINEAR_HAS_CACHED_DECOMPOSITION( T ) or
         FP_LINEAR_PREFER_AMBIENT_DECOMPOSITION( cat, a ) ) then
        return FP_LINEAR_DESCEND_AMBIENT_DECOMPOSITION( cat, a );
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
      [ FittingIdempotent, 1, AmbientCategory ],
      [ MorphismConstructor, 2 ], [ ObjectConstructor, 1 ],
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
    s := IdempotentSplittingOrFail( ambient, FittingIdempotent( ambient, UnderlyingCell( e ) ) );
    if s = fail then
        return fail;
    fi;
    Y := ObjectConstructor( cat, Source( s[1] ) );
    return [ MorphismConstructor( cat, Y, s[1], X ), MorphismConstructor( cat, X, s[2], Y ) ];
end : CategoryFilter := IsQuotientCategory,
      CategoryGetters := rec( ambient := AmbientCategory ) );

# A partial ambient decomposition is sufficient even when the quotient
# has no coordinates. Only cache a complete descended family.
AddDerivationToCAP( KrullSchmidtDecompositionOfObjectOrFail,
    "Descend an available ambient decomposition through an additive quotient",
    [ [ KrullSchmidtDecompositionOfObjectOrFail, 1, AmbientCategory ],
      [ IsZeroForObjects, 1 ], [ PreCompose, 2, AmbientCategory ], [ IsZeroForMorphisms, 2 ] ],
  function ( cat, a )
    local ambient, pair;
    if IsZeroForObjects( cat, a ) then
        return [ [ ], [ ] ];
    fi;
    ambient := AmbientCategory( cat );
    pair := KrullSchmidtDecompositionOfObjectOrFail( ambient, UnderlyingCell( a ) );
    if pair = fail then
        return fail;
    fi;
    return FP_LINEAR_DESCEND_PAIR( cat, a, pair,
        { p, i } -> PreCompose( ambient, p, i ), e -> not IsZeroForMorphisms( cat, e ) );
end : CategoryFilter := Q -> IsQuotientCategory( Q ) and HasIsAdditiveCategory( Q ) and IsAdditiveCategory( Q ),
      CategoryGetters := rec( ambient := AmbientCategory ),
      # Prefer the total dispatcher and the direct partial derivation.
      Weight := 20000 );
