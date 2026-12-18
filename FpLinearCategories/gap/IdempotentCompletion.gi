# SPDX-License-Identifier: GPL-2.0-or-later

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
    elif IsIdempotentCompletion( C ) then
        Y := ObjectConstructor( C, [ ObjectDatum( C, X )[1], UnderlyingMorphism( e ) ] );
        i := MorphismConstructor( C, Y, UnderlyingMorphism( e ), X );
        p := MorphismConstructor( C, X, UnderlyingMorphism( e ), Y );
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
    else
        Error( "no splitting available in the given category; use its idempotent completion" );
    fi;
    return rec( summand := Source( i ), inclusion := i, projection := p );
end );
