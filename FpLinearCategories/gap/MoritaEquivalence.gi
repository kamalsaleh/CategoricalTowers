# SPDX-License-Identifier: GPL-2.0-or-later

# Find an isomorphism between the images of two primitive idempotents.
# If they are isomorphic, the nonunits in their local endomorphism ring
# form a proper subspace, so some projected basis map is invertible.
BindGlobal( "FP_LINEAR_IDENTIFY_SUMMAND",
  function ( A, representatives, e )
    local i, r, maps, u, rows, x, v;

    for i in [ 1 .. Length( representatives ) ] do
        r := representatives[i];
        maps := FP_LINEAR_TABLE_CORNER_BASIS( A, e, r );
        if IsEmpty( maps ) then
            continue;
        fi;
        for u in FP_LINEAR_TABLE_CORNER_BASIS( A, r, e ) do
            rows := List( maps, g -> CoefficientsList( PreCompose( A, u, g ) ) );
            x := SolutionMat( rows, CoefficientsList( r ) );
            if x <> fail then
                v := LinearCombinationOfMorphisms( A, Source( e ), x, maps, Source( r ) );
                if IsEqualForMorphisms( A, PreCompose( A, v, u ), e ) then
                    return rec( index := i, inclusion := u, projection := v );
                fi;
            fi;
        od;
    od;
    return rec( index := Length( representatives ) + 1, inclusion := e, projection := e );
end );

# Share the vertex order with the direct Gabriel quiver computation.
InstallMethod( FP_LINEAR_PRIMITIVE_CLASSES,
        [ IsFpAlgebroidFromDataTables ],
  function ( A )
    local vertices, summands, classify;

    # Keep the first representative of each isomorphism class in vertex order.
    vertices := SetOfObjects( A );
    summands := Concatenation( List( vertices, PrimitiveIdempotentsOfObject ) );
    classify := function ( state, e )
        local reps, part;
        reps := state.representatives;
        part := FP_LINEAR_IDENTIFY_SUMMAND( A, reps, e );
        if part.index > Length( reps ) then
            reps := Concatenation( reps, [ e ] );
        fi;
        return rec( representatives := reps, parts := Concatenation( state.parts, [ part ] ) );
    end;
    return Iterated( Concatenation( [ rec( representatives := [], parts := [] ) ], summands ), classify );
end );

# A morphism f:X->Y becomes the matrix (inclusion_i * f * projection_j).
BindGlobal( "FP_LINEAR_FUNCTOR_TO_BASIC_PROJECTIVES",
  function ( A, B, K, projects, parts, coordinates )
    local D, vertices, F;

    D := AdditiveClosure( B );
    vertices := SetOfObjects( B );
    F := CapFunctor( "Decomposition into basic projectives", A, D );
    AddObjectFunction( F, X -> ObjectConstructor( D,
        List( parts[ObjectIndex( X )], s -> vertices[s.index] ) ) );
    AddMorphismFunction( F,
      function ( source, f, target )
        local block;

        block := function ( s, t )
            local h;

            h := PreCompose( A, PreCompose( A, s.inclusion, f ), t.projection );
            h := MorphismConstructor( K, projects[s.index], h, projects[t.index] );
            return MorphismConstructor( B, vertices[s.index], coordinates( s.index, h, t.index ), vertices[t.index] );
        end;
        return MorphismConstructor( D, source, List( parts[ObjectIndex( Source( f ) )],
            s -> List( parts[ObjectIndex( Target( f ) )], t -> block( s, t ) ) ), target );
    end );
    return F;
end );

InstallMethod( FP_LINEAR_MORITA_DATA,
        [ IsFpAlgebroidFromDataTables ],
  function ( A )
    local vertices, classes, representatives, parts, K, projects, tables, B, k, decomposable;

    if HasIsBasicAlgebroid( A ) and IsBasicAlgebroid( A ) then
        return rec( basic := A );
    fi;
    vertices := SetOfObjects( A );
    # A decomposable vertex already rules out basicness. Avoid computing
    # radical powers just to rediscover this before classifying summands.
    k := CommutativeSemiringOfLinearCategory( A );
    decomposable := IsHomalgInternalRingRep( k ) and IsFieldForHomalg( k )
        and ( IsFinite( k!.ring ) or IsIdenticalObj( k!.ring, Rationals ) )
        and ForAny( vertices, X -> Length( BasisOfExternalHom( A, X, X ) ) > 1
            and Length( PrimitiveIdempotentsOfObject( X ) ) > 1 );
    if not decomposable and IsSplitBasicAlgebroid( A ) then
        return rec( basic := A );
    fi;
    classes := FP_LINEAR_PRIMITIVE_CLASSES( A );
    representatives := classes.representatives;
    parts := List( vertices, X -> Filtered( classes.parts,
        s -> ObjectIndex( Range( s.inclusion ) ) = ObjectIndex( X ) ) );
    if Length( representatives ) = Length( parts ) and ForAll( parts, l -> Length( l ) = 1 ) then
        SetIsBasicAlgebroid( A, true );
        return rec( basic := A );
    fi;

    K := IdempotentCompletion( A );
    projects := List( representatives, e -> ObjectConstructor( K, [ Source( e ), e ] ) );
    tables := DataTablesOfLinearCategory( K, projects );
    B := AlgebroidFromDataTables( tables );
    SetIsBasicAlgebroid( B, true );
    return rec( basic := B, representatives := representatives, parts := parts,
                projects := projects, coordinates := tables[8] );
end );

InstallMethod( BasicAlgebroid, [ IsFpAlgebroidFromDataTables ],
  A -> FP_LINEAR_MORITA_DATA( A ).basic );

InstallMethod( FunctorToAdditiveClosureOfBasicAlgebroid, [ IsFpAlgebroidFromDataTables ],
  function ( A )
    local data;

    data := FP_LINEAR_MORITA_DATA( A );
    if IsIdenticalObj( A, data.basic ) then
        return InclusionFunctorInAdditiveClosure( A );
    fi;
    return FP_LINEAR_FUNCTOR_TO_BASIC_PROJECTIVES( A, data.basic, IdempotentCompletion( A ),
        data.projects, data.parts, data.coordinates.inverse_on_morphisms );
end );

InstallMethod( EmbeddingFunctorOfBasicAlgebroidIntoIdempotentCompletion, [ IsFpAlgebroidFromDataTables ],
  function ( A )
    local data, embedding;

    data := FP_LINEAR_MORITA_DATA( A );
    if IsIdenticalObj( A, data.basic ) then
        return EmbeddingFunctorIntoIdempotentCompletion( A );
    fi;
    embedding := CapFunctor( "Embedding of the basic algebroid", data.basic, IdempotentCompletion( A ) );
    AddObjectFunction( embedding, data.coordinates.embedding_on_objects );
    AddMorphismFunction( embedding, data.coordinates.embedding_on_morphisms );
    return embedding;
end );

InstallMethod( EmbeddingFunctorOfBasicAlgebroid, [ IsFpAlgebroidFromDataTables ],
  function ( A )
    local B, P, J, embedding;

    B := BasicAlgebroid( A );
    if IsIdenticalObj( A, B ) then
        return PreCompose( InclusionFunctorInAdditiveClosure( A ),
            EmbeddingFunctorIntoFreydCategory( AdditiveClosure( A ) ) );
    fi;

    # Retain the presentation by 1-e only for the Freyd realization.
    P := FreydCategory( AdditiveClosure( A ) );
    J := EmbeddingFunctorOfBasicAlgebroidIntoIdempotentCompletion( A );
    embedding := CapFunctor( "Embedding of the basic projectives", B, P );
    AddObjectFunction( embedding, function ( X )
        local e;
        e := ObjectDatum( ApplyFunctor( J, X ) )[2];
        return ObjectConstructor( P, AsAdditiveClosureMorphism( IdentityMorphism( A, Source( e ) ) - e ) );
    end );
    AddMorphismFunction( embedding, { s, f, t } -> MorphismConstructor( P, s,
        AsAdditiveClosureMorphism( UnderlyingMorphism( ApplyFunctor( J, f ) ) ), t ) );
    return embedding;
end );

InstallMethod( MoritaEquivalenceToBasicAlgebroid, [ IsFpAlgebroidFromDataTables ],
  function ( A )
    local B, P, Q, decompose, forward;

    B := BasicAlgebroid( A );
    P := FreydCategory( AdditiveClosure( A ) );
    if IsIdenticalObj( A, B ) then
        return IdentityFunctor( P );
    fi;
    Q := FreydCategory( AdditiveClosure( B ) );
    decompose := ExtendFunctorWithAdditiveRangeToFunctorFromAdditiveClosureOfSource(
        FunctorToAdditiveClosureOfBasicAlgebroid( A ) );

    # Extend from projectives to all finitely presented modules. In the
    # forward direction the image of a relation is already a presentation.
    forward := CapFunctor( "Morita equivalence to the basic algebroid", P, Q );
    AddObjectFunction( forward, X -> ObjectConstructor( Q, ApplyFunctor( decompose, RelationMorphism( X ) ) ) );
    AddMorphismFunction( forward, { s, f, t } ->
        MorphismConstructor( Q, s, ApplyFunctor( decompose, UnderlyingMorphism( f ) ), t ) );

    return forward;
end );

InstallMethod( MoritaEquivalenceFromBasicAlgebroid, [ IsFpAlgebroidFromDataTables ],
  function ( A )
    local B, P, Q, realize, backward;

    B := BasicAlgebroid( A );
    P := FreydCategory( AdditiveClosure( A ) );
    if IsIdenticalObj( A, B ) then
        return IdentityFunctor( P );
    fi;
    Q := FreydCategory( AdditiveClosure( B ) );
    realize := ExtendFunctorWithAdditiveRangeToFunctorFromAdditiveClosureOfSource(
        EmbeddingFunctorOfBasicAlgebroid( A ) );

    # The chosen summands in P are themselves presented objects.
    backward := CapFunctor( "Morita equivalence from the basic algebroid", Q, P );
    AddObjectFunction( backward, X -> CokernelObject( P, ApplyFunctor( realize, RelationMorphism( X ) ) ) );
    AddMorphismFunction( backward, { s, f, t } -> CokernelObjectFunctorialWithGivenCokernelObjects( P,
        s, ApplyFunctor( realize, RelationMorphism( Source( f ) ) ),
        ApplyFunctor( realize, UnderlyingMorphism( f ) ),
        ApplyFunctor( realize, RelationMorphism( Target( f ) ) ), t ) );
    return backward;
end );

InstallMethod( MorphismFromBasicProjectiveMatrix,
        [ IsFpAlgebroidFromDataTables, IsCapCategoryObject, IsAdditiveClosureMorphism, IsCapCategoryObject ],
  function ( A, X, matrix, Y )
    local data, F, D, J, left, right, entry;

    data := FP_LINEAR_MORITA_DATA( A );
    F := FunctorToAdditiveClosureOfBasicAlgebroid( A );
    D := RangeOfFunctor( F );
    if not IsIdenticalObj( A, CapCategory( X ) ) or not IsIdenticalObj( A, CapCategory( Y ) )
       or not IsIdenticalObj( D, CapCategory( matrix ) )
       or not IsEqualForObjects( D, Source( matrix ), ApplyFunctor( F, X ) )
       or not IsEqualForObjects( D, Range( matrix ), ApplyFunctor( F, Y ) ) then
        Error( "the matrix must act between the given basic projective sums" );
    fi;
    if NrRows( matrix ) = 0 or NrCols( matrix ) = 0 then
        return ZeroMorphism( A, X, Y );
    elif IsIdenticalObj( data.basic, A ) then
        return matrix[1,1];
    fi;
    J := EmbeddingFunctorOfBasicAlgebroidIntoIdempotentCompletion( A );
    left := data.parts[ObjectIndex( X )];
    right := data.parts[ObjectIndex( Y )];
    entry := function ( i, j )
        local h;
        h := UnderlyingMorphism( ApplyFunctor( J, matrix[i,j] ) );
        return PreCompose( A, left[i].projection, PreCompose( A, h, right[j].inclusion ) );
    end;
    return Sum( [ 1 .. NrRows( matrix ) ], i -> Sum( [ 1 .. NrCols( matrix ) ], j -> entry( i, j ) ) );
end );
