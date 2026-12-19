# SPDX-License-Identifier: GPL-2.0-or-later

# In CAP composition order the two homogeneous equations are
# (1-e) u 1 = 0 and 1 u (1-d) = 0.
BindGlobal( "FP_LINEAR_KAROUBI_HOMS",
  function ( K, C, k )
    local H;

    AddBasisOfExternalHom( K, function ( K, S, T )
        local X, Y, e, d, a, b, basis;

        X := ObjectDatum( K, S )[1];
        Y := ObjectDatum( K, T )[1];
        e := ObjectDatum( K, S )[2];
        d := ObjectDatum( K, T )[2];
        a := IdentityMorphism( C, X );
        b := IdentityMorphism( C, Y );
        if IsCongruentForMorphisms( C, e, a ) and IsCongruentForMorphisms( C, d, b ) then
            basis := BasisOfExternalHom( C, X, Y );
        elif IsFpAlgebroidFromDataTables( C ) and IsHomalgInternalRingRep( k ) and IsFieldForHomalg( k ) then
            basis := FP_LINEAR_TABLE_CORNER_BASIS( C, e, d );
        elif CanCompute( C, "BasisOfSolutionsOfHomogeneousLinearSystemInLinearCategory" ) then
            basis := List( BasisOfSolutionsOfHomogeneousLinearSystemInLinearCategory( C,
                [ [ a - e ], [ a ] ], [ [ b ], [ b - d ] ] ), sol -> sol[1] );
        else
            basis := List( BasisOfExternalHom( C, X, Y ),
                f -> PreCompose( C, PreCompose( C, e, f ), d ) );
            basis := FP_LINEAR_CATEGORY_COMPLEMENT( [], basis );
        fi;
        return List( basis, f -> MorphismConstructor( K, S, f, T ) );
    end );
    AddCoefficientsOfMorphism( K, function ( K, f )
        local basis, rows, x, n;

        basis := BasisOfExternalHom( K, Source( f ), Range( f ) );
        if IsEmpty( basis ) then
            return [];
        fi;
        rows := List( basis, b -> CoefficientsOfMorphism( C, UnderlyingMorphism( b ) ) );
        x := CoefficientsOfMorphism( C, UnderlyingMorphism( f ) );
        n := Length( x );
        return EntriesOfHomalgMatrixAsListList( RightDivide(
            HomalgMatrix( [ x ], 1, n, k ), HomalgMatrix( rows, Length( rows ), n, k ) ) )[1];
    end );

    H := CategoryOfRows( k );
    SetRangeCategoryOfHomomorphismStructure( K, H );
    AddDistinguishedObjectOfHomomorphismStructure( K, K -> ObjectConstructor( H, 1 ) );
    AddHomomorphismStructureOnObjects( K, { K, S, T } ->
        ObjectConstructor( H, Length( BasisOfExternalHom( K, S, T ) ) ) );
    AddHomomorphismStructureOnMorphismsWithGivenObjects( K, function ( K, s, a, b, t )
        local rows;
        if RankOfObject( s ) = 0 or RankOfObject( t ) = 0 then
            return ZeroMorphism( H, s, t );
        fi;
        rows := List( BasisOfExternalHom( K, Range( a ), Source( b ) ),
            f -> CoefficientsOfMorphism( K, PreCompose( K, PreCompose( K, a, f ), b ) ) );
        return MorphismConstructor( H, s, HomalgMatrix( rows, RankOfObject( s ), RankOfObject( t ), k ), t );
    end );
    AddInterpretMorphismAsMorphismFromDistinguishedObjectToHomomorphismStructureWithGivenObjects( K,
        { K, s, f, t } -> MorphismConstructor( H, s,
            HomalgMatrixListList( [ CoefficientsOfMorphism( K, f ) ], 1, RankOfObject( t ), k ), t ) );
    AddInterpretMorphismFromDistinguishedObjectToHomomorphismStructureAsMorphism( K,
        { K, S, T, f } -> LinearCombinationOfMorphisms( K, S,
            EntriesOfHomalgMatrixAsListList( UnderlyingMatrix( f ) )[1], BasisOfExternalHom( K, S, T ), T ) );
end );

BindGlobal( "FP_LINEAR_KAROUBI_SUMS",
  function ( K, C )
    local ambient;

    ambient := X -> PairOfObjectAndIdempotent( X )[1];
    AddZeroObject( K, function ( K )
        local Z;
        Z := ZeroObject( C );
        return ObjectConstructor( K, [ Z, IdentityMorphism( C, Z ) ] );
    end );
    AddDirectSum( K, function ( K, diagram )
        local objects, sum, e;
        if IsEmpty( diagram ) then
            return ZeroObject( K );
        fi;
        objects := List( diagram, ambient );
        sum := DirectSum( C, objects );
        e := DirectSumFunctorialWithGivenDirectSums( C, sum, objects,
            List( diagram, X -> ObjectDatum( K, X )[2] ), objects, sum );
        return ObjectConstructor( K, [ sum, e ] );
    end );
    AddUniversalMorphismIntoDirectSumWithGivenDirectSum( K, { K, diagram, S, maps, T } ->
        MorphismConstructor( K, S, UniversalMorphismIntoDirectSumWithGivenDirectSum( C,
            List( diagram, ambient ), ambient( S ), List( maps, UnderlyingMorphism ), ambient( T ) ), T ) );
    AddUniversalMorphismFromDirectSumWithGivenDirectSum( K, { K, diagram, T, maps, S } ->
        MorphismConstructor( K, S, UniversalMorphismFromDirectSumWithGivenDirectSum( C,
            List( diagram, ambient ), ambient( T ), List( maps, UnderlyingMorphism ), ambient( S ) ), T ) );
end );

InstallMethod( IdempotentCompletion, [ IsCapCategory ],
  FunctionWithNamedArguments( [ [ "FinalizeCategory", true ] ],
  function ( CAP_NAMED_ARGUMENTS, C )
    local K, k, ambient, idem;

    K := CreateCapCategoryWithDataTypes( Concatenation( "IdempotentCompletion( ", Name( C ), " )" ),
        IsIdempotentCompletion, IsObjectInIdempotentCompletion, IsMorphismInIdempotentCompletion,
        IsCapCategoryTwoCell, CapJitDataTypeOfNTupleOf( 2, CapJitDataTypeOfObjectOfCategory( C ),
            CapJitDataTypeOfMorphismOfCategory( C ) ), CapJitDataTypeOfMorphismOfCategory( C ), fail );
    SetUnderlyingCategory( K, C );
    SetIsIdempotentCompleteCategory( K, true );
    ambient := X -> PairOfObjectAndIdempotent( X )[1];
    idem := X -> PairOfObjectAndIdempotent( X )[2];

    AddObjectConstructor( K, function ( K, pair )
        Assert( 0, IsList( pair ) and Length( pair ) = 2 and IsCapCategoryObject( pair[1] )
            and IsCapCategoryMorphism( pair[2] ) and IsIdenticalObj( CapCategory( pair[1] ), C )
            and IsIdenticalObj( CapCategory( pair[2] ), C ) );
        return CreateCapCategoryObjectWithAttributes( K, PairOfObjectAndIdempotent, NTuple( 2, pair[1], pair[2] ) );
    end );
    AddObjectDatum( K, { K, X } -> PairOfObjectAndIdempotent( X ) );
    AddMorphismConstructor( K, function ( K, S, f, T )
        Assert( 0, IsCapCategoryMorphism( f ) and IsIdenticalObj( CapCategory( f ), C ) );
        return CreateCapCategoryMorphismWithAttributes( K, S, T, UnderlyingMorphism, f );
    end );
    AddMorphismDatum( K, { K, f } -> UnderlyingMorphism( f ) );
    if CanCompute( C, "IsEqualForObjects" ) and CanCompute( C, "IsEqualForMorphisms" ) then
        AddIsEqualForObjects( K, { K, X, Y } -> IsEqualForObjects( C, ambient( X ), ambient( Y ) )
            and IsEqualForMorphisms( C, idem( X ), idem( Y ) ) );
        AddIsEqualForMorphisms( K, { K, f, g } ->
            IsEqualForMorphisms( C, UnderlyingMorphism( f ), UnderlyingMorphism( g ) ) );
    fi;
    if CanCompute( C, "IsCongruentForMorphisms" ) then
        AddIsCongruentForMorphisms( K, { K, f, g } ->
            IsCongruentForMorphisms( C, UnderlyingMorphism( f ), UnderlyingMorphism( g ) ) );
    fi;
    if ForAll( [ "IsEqualForObjects", "IsWellDefinedForObjects", "IsWellDefinedForMorphisms",
                 "IsCongruentForMorphisms", "PreCompose" ], op -> CanCompute( C, op ) ) then
        AddIsWellDefinedForObjects( K, function ( K, X )
            local e;
            e := idem( X );
            return IsWellDefinedForObjects( C, ambient( X ) ) and IsWellDefinedForMorphisms( C, e )
                and IsEqualForObjects( C, Source( e ), ambient( X ) )
                and IsEqualForObjects( C, Range( e ), ambient( X ) )
                and IsCongruentForMorphisms( C, PreCompose( C, e, e ), e );
        end );
        AddIsWellDefinedForMorphisms( K, function ( K, f )
            local u;
            u := UnderlyingMorphism( f );
            return IsWellDefinedForObjects( K, Source( f ) ) and IsWellDefinedForObjects( K, Range( f ) )
                and IsWellDefinedForMorphisms( C, u )
                and IsEqualForObjects( C, Source( u ), ambient( Source( f ) ) )
                and IsEqualForObjects( C, Range( u ), ambient( Range( f ) ) )
                and IsCongruentForMorphisms( C,
                    PreCompose( C, PreCompose( C, idem( Source( f ) ), u ), idem( Range( f ) ) ), u );
        end );
    fi;
    AddIdentityMorphism( K, { K, X } -> MorphismConstructor( K, X, idem( X ), X ) );
    if CanCompute( C, "PreCompose" ) then
        AddPreCompose( K, { K, f, g } -> MorphismConstructor( K, Source( f ),
            PreCompose( C, UnderlyingMorphism( f ), UnderlyingMorphism( g ) ), Range( g ) ) );
    fi;
    if CanCompute( C, "ZeroMorphism" ) then
        AddZeroMorphism( K, { K, X, Y } ->
            MorphismConstructor( K, X, ZeroMorphism( C, ambient( X ), ambient( Y ) ), Y ) );
    fi;
    if HasIsAbCategory( C ) and IsAbCategory( C ) then
        SetIsAbCategory( K, true );
        if CanCompute( C, "AdditionForMorphisms" ) then
            AddAdditionForMorphisms( K, { K, f, g } -> MorphismConstructor( K, Source( f ),
                AdditionForMorphisms( C, UnderlyingMorphism( f ), UnderlyingMorphism( g ) ), Range( f ) ) );
        fi;
        if CanCompute( C, "AdditiveInverseForMorphisms" ) then
            AddAdditiveInverseForMorphisms( K, { K, f } -> MorphismConstructor( K, Source( f ),
                AdditiveInverseForMorphisms( C, UnderlyingMorphism( f ) ), Range( f ) ) );
        fi;
    fi;
    if HasIsLinearCategoryOverCommutativeRing( C ) and IsLinearCategoryOverCommutativeRing( C )
       and HasCommutativeSemiringOfLinearCategory( C ) then
        k := CommutativeSemiringOfLinearCategory( C );
        SetIsLinearCategoryOverCommutativeRing( K, true );
        SetCommutativeSemiringOfLinearCategory( K, k );
        if CanCompute( C, "MultiplyWithElementOfCommutativeSemiringForMorphisms" ) then
            AddMultiplyWithElementOfCommutativeSemiringForMorphisms( K, { K, r, f } ->
                MorphismConstructor( K, Source( f ),
                    MultiplyWithElementOfCommutativeSemiringForMorphisms( C, r, UnderlyingMorphism( f ) ), Range( f ) ) );
        fi;
        if IsHomalgRing( k ) and IsFieldForHomalg( k ) and CanCompute( C, "BasisOfExternalHom" )
           and CanCompute( C, "CoefficientsOfMorphism" ) and CanCompute( C, "IsCongruentForMorphisms" ) then
            SetIsLinearCategoryOverCommutativeRingWithFinitelyGeneratedFreeExternalHoms( K, true );
            FP_LINEAR_KAROUBI_HOMS( K, C, k );
        fi;
    fi;
    if HasIsAdditiveCategory( C ) and IsAdditiveCategory( C ) then
        SetIsAdditiveCategory( K, true );
        if ForAll( [ "ZeroObject", "DirectSum", "DirectSumFunctorialWithGivenDirectSums",
                     "UniversalMorphismIntoDirectSumWithGivenDirectSum",
                     "UniversalMorphismFromDirectSumWithGivenDirectSum" ], op -> CanCompute( C, op ) ) then
            K!.supports_empty_limits := true;
            FP_LINEAR_KAROUBI_SUMS( K, C );
        fi;
    elif CanCompute( C, "ZeroObject" ) then
        AddZeroObject( K, K -> ObjectConstructor( K, [ ZeroObject( C ), IdentityMorphism( C, ZeroObject( C ) ) ] ) );
    elif IsFpAlgebroidFromDataTables( C ) and not IsEmpty( SetOfObjects( C ) ) then
        # The zero idempotent on any vertex represents a zero object.
        AddZeroObject( K, function ( K )
            local X;
            X := SetOfObjects( C )[1];
            return ObjectConstructor( K, [ X, ZeroMorphism( C, X, X ) ] );
        end );
    fi;
    AddIdempotentSplitting( K,
      function ( cat, e )
        local X, f, Y;
        X := Source( e );
        f := UnderlyingMorphism( e );
        Y := ObjectConstructor( cat, [ ObjectDatum( cat, X )[1], f ] );
        return [ MorphismConstructor( cat, Y, f, X ), MorphismConstructor( cat, X, f, Y ) ];
    end );

    if CAP_NAMED_ARGUMENTS.FinalizeCategory then
        Finalize( K );
    fi;
    return K;
end ) );

InstallMethod( EmbeddingFunctorIntoIdempotentCompletion, [ IsCapCategory ],
  function ( C )
    local K, F;

    K := IdempotentCompletion( C );
    F := CapFunctor( "Embedding into the idempotent completion", C, K );
    AddObjectFunction( F, X -> ObjectConstructor( K, [ X, IdentityMorphism( C, X ) ] ) );
    AddMorphismFunction( F, { S, f, T } -> MorphismConstructor( K, S, f, T ) );
    return F;
end );

# Peel off a summand whenever an entry of the remaining projector is an
# isomorphism. For a sum of indecomposables a nonzero idempotent cannot
# lie in the radical. Off-diagonal pivots matter in positive characteristic.
BindGlobal( "FP_LINEAR_SPLIT_BY_ENTRIES",
  function ( D, e )
    local X, diagram, indices, inc, pr, parts, pivot, pair, a, b, u, i, p, objects;

    X := Source( e );
    diagram := List( ObjectList( X ), x -> ObjectConstructor( D, [ x ] ) );
    indices := [ 1 .. Length( diagram ) ];
    inc := List( indices, j -> InjectionOfCofactorOfDirectSumWithGivenDirectSum( D, diagram, j, X ) );
    pr := List( indices, j -> ProjectionInFactorOfDirectSumWithGivenDirectSum( D, diagram, j, X ) );
    parts := [];
    while not IsZeroForMorphisms( D, e ) do
        pivot := fail;
        for pair in IteratorOfCartesianProduct( [ indices, indices ] ) do
            a := PreCompose( D, inc[pair[1]], e );
            b := PreCompose( D, e, pr[pair[2]] );
            u := PreCompose( D, a, pr[pair[2]] );
            if not IsZeroForMorphisms( D, u ) and IsIsomorphism( D, u ) then
                pivot := InverseForMorphisms( D, u );
                break;
            fi;
        od;
        if pivot = fail then
            return fail;
        fi;
        i := a;
        p := PreCompose( D, b, pivot );
        Add( parts, [ i, p ] );
        e := e - PreCompose( D, p, i );
    od;
    if IsEmpty( parts ) then
        return [ ZeroMorphism( D, ZeroObject( D ), X ), ZeroMorphism( D, X, ZeroObject( D ) ) ];
    fi;
    objects := List( parts, s -> Source( s[1] ) );
    return [ UniversalMorphismFromDirectSum( D, objects, X, List( parts, s -> s[1] ) ),
             UniversalMorphismIntoDirectSum( D, objects, X, List( parts, s -> s[2] ) ) ];
end );

BindGlobal( "FP_LINEAR_HAS_ENTRY_SPLITTING",
    C -> IsAdditiveClosureCategory( C ) and IsFpAlgebroidFromDataTables( UnderlyingCategory( C ) )
         and IsFieldForHomalg( CommutativeSemiringOfLinearCategory( C ) ) and CanCompute( C, "IsIsomorphism" )
         and CanCompute( C, "InverseForMorphisms" ) );

InstallMethod( CanSplitIdempotents, [ IsCapCategory ],
    C -> CanCompute( C, "IdempotentSplitting" ) or
         ( CanCompute( C, "ImageEmbedding" ) and CanCompute( C, "CoastrictionToImage" ) ) or
         ( CanCompute( C, "KernelEmbedding" ) and CanCompute( C, "KernelLift" )
           and CanCompute( C, "SubtractionForMorphisms" ) ) );

InstallMethod( CanSplitIdempotents, [ IsCapCategory, IsCapCategoryObject ],
    { C, X } -> CanSplitIdempotents( C ) );

InstallMethod( CanSplitIdempotents, [ IsAdditiveClosureCategory, IsAdditiveClosureObject ],
  function ( D, X )
    local k;

    if CanSplitIdempotents( D ) then
        return true;
    fi;
    if not FP_LINEAR_HAS_ENTRY_SPLITTING( D ) then
        return false;
    fi;
    k := CommutativeSemiringOfLinearCategory( D );
    # Over local endomorphism rings a nonzero projector has an
    # invertible entry. An undecided locality test gives no certificate.
    return IsHomalgInternalRingRep( k ) and
        ( IsFinite( k!.ring ) or IsIdenticalObj( k!.ring, Rationals ) ) and
        ForAll( ObjectList( X ), x -> IsLocalEndomorphismAlgebra( x ) = true );
end );

InstallMethod( SplittingOfIdempotent, [ IsCapCategoryMorphism ],
  e -> SplittingOfIdempotent( CapCategory( e ), e ) );

InstallMethod( SplittingOfIdempotent, [ IsCapCategory, IsCapCategoryMorphism ],
  function ( C, e )
    local X, Y, i, p, a;

    if not IsIdenticalObj( C, CapCategory( e ) ) then
        Error( "the idempotent must belong to the given category" );
    fi;
    X := Source( e );
    if not IsEqualForObjects( C, X, Range( e ) ) or
       not IsCongruentForMorphisms( C, PreCompose( C, e, e ), e ) then
        Error( "the given morphism must be an idempotent endomorphism" );
    fi;
    if IsCongruentForMorphisms( C, e, IdentityMorphism( C, X ) ) then
        i := e;
        p := e;
    elif CanCompute( C, "IdempotentSplitting" ) then
        a := IdempotentSplitting( C, e );
        i := a[1];
        p := a[2];
    elif CanCompute( C, "ZeroObject" ) and CanCompute( C, "ZeroMorphism" ) and
         IsCongruentForMorphisms( C, e, ZeroMorphism( C, X, X ) ) then
        Y := ZeroObject( C );
        i := ZeroMorphism( C, Y, X );
        p := ZeroMorphism( C, X, Y );
    elif CanCompute( C, "ImageEmbedding" ) and CanCompute( C, "CoastrictionToImage" ) then
        i := ImageEmbedding( C, e );
        p := CoastrictionToImage( C, e );
    elif CanCompute( C, "KernelEmbedding" ) and CanCompute( C, "KernelLift" ) then
        a := IdentityMorphism( C, X ) - e;
        i := KernelEmbedding( C, a );
        p := KernelLift( C, a, X, e );
    elif CanCompute( C, "IdempotentSplittingOrFail" ) then
        a := IdempotentSplittingOrFail( C, e );
        if a = fail then
            Error( "no splitting found; use the idempotent completion" );
        fi;
        i := a[1];
        p := a[2];
    else
        Error( "no splitting available in the given category; use its idempotent completion" );
    fi;
    return rec( summand := Source( i ), inclusion := i, projection := p );
end );

InstallMethod( ExtendFunctorFromIdempotentCompletion, [ IsCapFunctor ],
  function ( F )
    local K, D, G, split;

    K := IdempotentCompletion( SourceOfFunctor( F ) );
    D := RangeOfFunctor( F );
    G := CapFunctor( "Extension from the idempotent completion", K, D );
    split := function ( X )
        local e, s;
        e := ApplyFunctor( F, ObjectDatum( K, X )[2] );
        if CanCompute( D, "IdempotentSplitting" ) then
            return IdempotentSplitting( D, e );
        fi;
        if CanCompute( D, "IdempotentSplittingOrFail" ) then
            s := IdempotentSplittingOrFail( D, e );
            if s = fail then
                Error( "cannot extend the functor without a splitting of the image idempotent" );
            fi;
            return s;
        fi;
        # Compatibility with older target categories.
        s := SplittingOfIdempotent( e );
        return [ s.inclusion, s.projection ];
    end;
    AddObjectFunction( G, X -> Source( split( X )[1] ) );
    AddMorphismFunction( G, { S, f, T } -> PreCompose( D,
        PreCompose( D, split( Source( f ) )[1], ApplyFunctor( F, UnderlyingMorphism( f ) ) ),
        split( Range( f ) )[2] ) );
    return G;
end );

InstallMethod( ExtendFunctorToIdempotentCompletions, [ IsCapFunctor ],
  function ( F )
    local K, L, G;

    K := IdempotentCompletion( SourceOfFunctor( F ) );
    L := IdempotentCompletion( RangeOfFunctor( F ) );
    G := CapFunctor( "Functor on idempotent completions", K, L );
    AddObjectFunction( G, X -> ObjectConstructor( L, [ ApplyFunctor( F, ObjectDatum( K, X )[1] ),
        ApplyFunctor( F, ObjectDatum( K, X )[2] ) ] ) );
    AddMorphismFunction( G, { S, f, T } ->
        MorphismConstructor( L, S, ApplyFunctor( F, UnderlyingMorphism( f ) ), T ) );
    return G;
end );

# In the algebra k[f], the descending chain of ideals (f^n) stabilizes
# by d = dim End(X). Solve f^(2d) b = f^d in k[f]. Then e = f^d b
# satisfies e^2 = e. In the quotient w^d = w^(2d) = w, hence [e] = w.
BindGlobal( "FP_LINEAR_LIFT_PROJECTOR",
  function ( C, f )
    local X, k, coordinates, d, powers, i, coeffs, e;
    X := Source( f );
    if IsCongruentForMorphisms( C, PreCompose( C, f, f ), f ) then
        return f;
    fi;
    k := CommutativeSemiringOfLinearCategory( C );
    if not IsHomalgInternalRingRep( k ) or not IsFieldForHomalg( k ) then
        Error( "strictification requires an internal coefficient field" );
    fi;
    coordinates := g -> CoefficientsOfMorphism( C, g );
    d := Length( coordinates( f ) );
    powers := [ f ];
    for i in [ 2 .. 3*d - 1 ] do
        Add( powers, PreCompose( C, powers[i-1], f ) );
    od;
    coeffs := SolutionMat( List( powers{[ 2*d .. 3*d - 1 ]}, coordinates ),
                          coordinates( powers[d] ) );
    if coeffs = fail then
        Error( "failed to express the stabilized power" );
    fi;
    e := LinearCombinationOfMorphisms( C, X, coeffs, powers{[ d .. 2*d - 1 ]}, X );
    if not IsCongruentForMorphisms( C, PreCompose( C, e, e ), e ) then
        Error( "strict idempotent failed verification" );
    fi;
    return e;
end );

InstallMethod( StrictifyIdempotent, [ IsQuotientCategoryMorphism ],
  function ( w )
    local Q, C, f, X, e;

    Q := CapCategory( w );
    C := AmbientCategory( Q );
    f := UnderlyingCell( w );
    X := Source( f );
    if not IsEqualForObjects( C, X, Range( f ) ) or
       not IsCongruentForMorphisms( Q, PreCompose( Q, w, w ), w ) then
        Error( "expected an idempotent modulo the quotient ideal" );
    fi;
    e := FP_LINEAR_LIFT_PROJECTOR( C, f );
    if not IsCongruentForMorphisms( Q, MorphismConstructor( Q, Source( w ), e, Range( w ) ), w ) then
        Error( "the lift does not represent the quotient idempotent" );
    fi;
    return e;
end );
