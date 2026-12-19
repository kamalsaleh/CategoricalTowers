# SPDX-License-Identifier: GPL-2.0-or-later

InstallMethod( FUNCTOR_CATEGORIES_MORITA_DATA, [ IsFpAlgebroidFromDataTables ],
  function ( A )
    local data, B, PA, PB, U, V, F, G, unit, counit, vertices, reps, parts, embedding, on_vertices,
          in_rows, restrict, summands, diagram, blocks, assemble, extract;

    data := FP_LINEAR_MORITA_DATA( A );
    B := data.basic;
    PA := PreSheaves( A );
    if IsIdenticalObj( A, B ) then
        F := IdentityFunctor( PA );
        unit := NaturalTransformation( F, F );
        AddNaturalTransformationFunction( unit, { s, M, t } -> IdentityMorphism( PA, M ) );
        return rec( forward := F, backward := F, unit := unit, counit := unit );
    fi;

    PB := PreSheaves( B );
    U := Target( PA );
    V := Target( PB );
    vertices := SetOfObjects( A );
    reps := data.representatives;
    parts := data.parts;
    embedding := EmbeddingFunctorOfBasicAlgebroidIntoIdempotentCompletion( A );
    on_vertices := FunctorToAdditiveClosureOfBasicAlgebroid( A );

    # The canonical row categories can be distinct even over the same field.
    in_rows := { W, f } -> MorphismConstructor( W, RankOfObject( Source( f ) ) / W,
        UnderlyingMatrix( f ), RankOfObject( Range( f ) ) / W );

    # Restrict the contravariant action of the underlying arrow to the two images.
    restrict := function ( M, a )
        local h, e, f;
        h := UnderlyingMorphism( ApplyFunctor( embedding, a ) );
        e := reps[ObjectIndex( Source( a ) )];
        f := reps[ObjectIndex( Range( a ) )];
        return in_rows( V, PreCompose( U, ImageEmbedding( U, M( f ) ),
            PreCompose( U, M( h ), CoastrictionToImage( U, M( e ) ) ) ) );
    end;
    F := CapFunctor( "Morita equivalence to presheaves on the basic algebroid", PA, PB );
    AddObjectFunction( F, M -> CreatePreSheafByValues( PB,
        List( reps, e -> RankOfObject( ImageObject( U, M( e ) ) ) / V ),
        List( SetOfGeneratingMorphisms( B ), a -> restrict( M, a ) ) ) );
    AddMorphismFunction( F, { s, eta, t } -> CreatePreSheafMorphismByValues( PB, s,
        List( reps, e -> in_rows( V, ImageObjectFunctorial( U,
            Source( eta )( e ), eta( Source( e ) ), Range( eta )( e ) ) ) ), t ) );

    # Extend contravariantly to matrices of maps between direct sums.
    summands := x -> ObjectList( ApplyFunctor( on_vertices, x ) );
    diagram := { N, x } -> List( summands( x ), b -> N( b ) );
    blocks := function ( N, a )
        local m;
        m := ApplyFunctor( on_vertices, a );
        return in_rows( U, MorphismBetweenDirectSums( V,
            diagram( N, Range( a ) ), List( [ 1 .. NrCols( m ) ], j ->
                List( [ 1 .. NrRows( m ) ], i -> N( m[i,j] ) ) ),
            diagram( N, Source( a ) ) ) );
    end;
    G := CapFunctor( "Morita equivalence from presheaves on the basic algebroid", PB, PA );
    AddObjectFunction( G, N -> CreatePreSheafByValues( PA,
        List( vertices, x -> RankOfObject( DirectSum( V, diagram( N, x ) ) ) / U ),
        List( SetOfGeneratingMorphisms( A ), a -> blocks( N, a ) ) ) );
    AddMorphismFunction( G, { s, eta, t } -> CreatePreSheafMorphismByValues( PA, s,
        List( vertices, x -> in_rows( U, DirectSumFunctorial( V,
            diagram( Source( eta ), x ), List( summands( x ), b -> eta( b ) ),
            diagram( Range( eta ), x ) ) ) ), t ) );

    # M(x) -> direct sum of the images, one for each occurrence.
    assemble := function ( M, x )
        local maps;
        maps := List( parts[ObjectIndex( x )], z -> PreCompose( U,
            M( z.inclusion ), CoastrictionToImage( U, M( reps[z.index] ) ) ) );
        return UniversalMorphismIntoDirectSum( U, List( maps, Range ), M( x ), maps );
    end;
    unit := NaturalTransformation( IdentityFunctor( PA ), PreCompose( F, G ) );
    AddNaturalTransformationFunction( unit, { s, M, t } ->
        CreatePreSheafMorphismByValues( PA, s, List( vertices, x -> assemble( M, x ) ), t ) );

    # The first occurrence of a representative uses the idempotent itself
    # as both inclusion and projection, even for repeated summands.
    extract := function ( N, GN, j )
        local e, x, pos, projection;
        e := reps[j];
        x := Source( e );
        pos := PositionProperty( parts[ObjectIndex( x )], z -> z.index = j );
        projection := ProjectionInFactorOfDirectSum( V, diagram( N, x ), pos );
        return PreCompose( V, in_rows( V, ImageEmbedding( U, GN( e ) ) ), projection );
    end;
    counit := NaturalTransformation( PreCompose( G, F ), IdentityFunctor( PB ) );
    AddNaturalTransformationFunction( counit, { s, N, t } ->
        CreatePreSheafMorphismByValues( PB, s,
            List( [ 1 .. Length( reps ) ], j -> extract( N, ApplyFunctor( G, N ), j ) ), t ) );
    return rec( forward := F, backward := G, unit := unit, counit := counit );
end );

InstallMethod( MoritaEquivalenceToPreSheavesOfBasicAlgebroid, [ IsFpAlgebroidFromDataTables ],
    A -> FUNCTOR_CATEGORIES_MORITA_DATA( A ).forward );

InstallMethod( MoritaEquivalenceFromPreSheavesOfBasicAlgebroid, [ IsFpAlgebroidFromDataTables ],
    A -> FUNCTOR_CATEGORIES_MORITA_DATA( A ).backward );

InstallMethod( UnitOfMoritaEquivalenceOfPreSheaves, [ IsFpAlgebroidFromDataTables ],
    A -> FUNCTOR_CATEGORIES_MORITA_DATA( A ).unit );

InstallMethod( CounitOfMoritaEquivalenceOfPreSheaves, [ IsFpAlgebroidFromDataTables ],
    A -> FUNCTOR_CATEGORIES_MORITA_DATA( A ).counit );

InstallMethod( MoritaEquivalenceOfPreSheaves, [ IsFpAlgebroidFromDataTables ],
  function ( A )
    local data, inverse;

    data := FUNCTOR_CATEGORIES_MORITA_DATA( A );
    inverse := function ( F, G, eta, invert_source )
        local C, D;
        C := SourceOfFunctor( F );
        D := RangeOfFunctor( F );
        return function ( M, h, N )
            local s, t;
            if not IsIdenticalObj( CapCategory( M ), C ) or not IsIdenticalObj( CapCategory( N ), C )
               or not IsIdenticalObj( CapCategory( h ), D )
               or not IsEqualForObjects( D, Source( h ), ApplyFunctor( F, M ) )
               or not IsEqualForObjects( D, Range( h ), ApplyFunctor( F, N ) ) then
                Error( "the morphism must act between the given Morita images" );
            fi;
            s := ApplyNaturalTransformation( eta, M );
            t := ApplyNaturalTransformation( eta, N );
            if invert_source then
                s := InverseForMorphisms( C, s );
            else
                t := InverseForMorphisms( C, t );
            fi;
            return PreCompose( C, s, PreCompose( C, ApplyFunctor( G, h ), t ) );
        end;
    end;
    return rec( forward := data.forward, backward := data.backward,
                unit := data.unit, counit := data.counit,
                inverse_on_forward_hom := inverse( data.forward, data.backward, data.unit, false ),
                inverse_on_backward_hom := inverse( data.backward, data.forward, data.counit, true ) );
end );

InstallMethod( MoritaEquivalenceOfPreSheavesByCochains, [ IsFpAlgebroidFromDataTables ],
  function ( A )
    local mor, functor, transformation;

    if not IsBoundGlobal( "ExtendFunctorToHomotopyCategoriesByCochains" ) or
       not IsBoundGlobal( "ExtendNaturalTransformationToHomotopyCategoriesByCochains" ) then
        Error( "load HomotopyCategories to extend the Morita equivalence" );
    fi;
    # Resolve the optional operations only after the package is loaded.
    functor := ValueGlobal( "ExtendFunctorToHomotopyCategoriesByCochains" );
    transformation := ValueGlobal( "ExtendNaturalTransformationToHomotopyCategoriesByCochains" );
    mor := MoritaEquivalenceOfPreSheaves( A );
    return rec( forward := functor( mor.forward ), backward := functor( mor.backward ),
                unit := transformation( mor.unit ), counit := transformation( mor.counit ) );
end );
