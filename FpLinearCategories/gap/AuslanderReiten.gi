# SPDX-License-Identifier: GPL-2.0-or-later

# Use an immutable snapshot of the ordered list as the cache key.
InstallMethodWithCache( FP_LINEAR_AR_TABLES, [ IsCapCategory, IsDenseList ],
  function ( C, L )
    local tables, B;

    tables := DataTablesOfLinearCategory( C, L );
    B := AlgebroidFromDataTables( tables : FinalizeCategory := false );
    # Keep the actual lifts, including their radical-square parts. When
    # C lacks a basis operation the complete list supplies the intermediates
    # for the radical square in B.
    if CanCompute( C, "BasisOfIrreducibleMorphisms" ) then
        AddBasisOfIrreducibleMorphisms( B, function ( cat, x, y )
            local i, j;

            i := ObjectIndex( x );
            j := ObjectIndex( y );
            return List( BasisOfIrreducibleMorphisms( C, L[i], L[j] ), f ->
                MorphismConstructor( cat, x, tables[8].inverse_on_morphisms( i, f, j ), y ) );
        end );
    fi;
    Finalize( B );
    return rec( algebra := B, coordinates := tables[8] );
end );

InstallMethod( AuslanderAlgebra, [ IsCapCategory ],
    C -> FP_LINEAR_AR_TABLES( C, Immutable( CertifiedAdditiveGenerators( C ) ) ).algebra );

# Use the same ordered lifts for the table actions and the ambient maps.
BindGlobal( "FP_LINEAR_AR_LIFT", function ( data, L, a )
    return data.coordinates.embedding_on_morphisms(
        L[ObjectIndex( Source( a ) )], a, L[ObjectIndex( Range( a ) )] );
end );

InstallMethod( AuslanderReitenSpecies, [ IsCapCategory, IsDenseList ],
    { C, L } -> FP_LINEAR_AR_SPECIES( C, Immutable( L ) ) );

InstallMethodWithCache( FP_LINEAR_AR_SPECIES, [ IsCapCategory, IsDenseList ],
  function ( C, L )
    local data, B, model, S, lift;

    data := FP_LINEAR_AR_TABLES( C, L );
    B := data.algebra;
    if not IsBasicAlgebroid( B ) then
        Error( "expected pairwise non-isomorphic nonzero indecomposables" );
    fi;
    model := GabrielSpecies( B );
    S := FinQuiver( QuiverDatum( model ) );
    lift := f -> FP_LINEAR_AR_LIFT( data, L, f );
    SetFP_LINEAR_SPECIES_DATA( S, rec( model := model, objects := L,
        residues := List( SetOfObjects( model ), v -> List( ResidueBasisLifts( v ), lift ) ),
        spaces := List( SetOfMorphisms( model ), a -> List( IrreducibleMorphismBasis( a ), lift ) ) ) );
    return S;
end );

InstallMethodWithCache( FP_LINEAR_AR_DATA, [ IsCapCategory, IsDenseList ],
  function ( C, L )
    local data, B, Q, maps, split, indices;

    data := FP_LINEAR_AR_TABLES( C, L );
    B := data.algebra;
    split := IsSplitBasicAlgebroid( B );
    if split then
        Q := GabrielQuiver( B );
        indices := [ 1 .. NumberOfMorphisms( Q ) ];
        maps := List( MinimalSetOfGeneratingMorphisms( B ), a -> FP_LINEAR_AR_LIFT( data, L, a ) );
    else
        Q := AuslanderReitenSpecies( C, L );
        maps := List( SetOfMorphisms( Q ), IrreducibleMorphismBasis );
        indices := Concatenation( List( [ 1 .. Length( maps ) ],
            r -> ListWithIdenticalEntries( Length( maps[r] ), r ) ) );
        maps := Concatenation( maps );
    fi;
    return rec( algebra := B, quiver := Q, maps := maps, coordinates := data.coordinates, split := split,
        sources := IndicesOfSources( Q ){indices}, targets := IndicesOfTargets( Q ){indices} );
end );

BindGlobal( "FP_LINEAR_AR_INDEX", function ( C, data, X )
    local i;

    if not IsIdenticalObj( CapCategory( X ), C ) then
        Error( "the object must belong to the given category" );
    fi;
    i := data.coordinates.inverse_on_objects( X );
    if i = fail then
        Error( "the object must be a representative in the given list" );
    fi;
    return i;
end );

InstallMethod( AuslanderReitenQuiver, [ IsCapCategory, IsDenseList ],
    { C, L } -> FP_LINEAR_AR_DATA( C, Immutable( L ) ).quiver );

InstallMethod( IrreducibleMorphismsEndingIn, [ IsCapCategory, IsDenseList, IsCapCategoryObject ],
  function ( C, L, X )
    local data;

    data := FP_LINEAR_AR_DATA( C, Immutable( L ) );
    return data.maps{Positions( data.targets, FP_LINEAR_AR_INDEX( C, data, X ) )};
end );

InstallMethod( IrreducibleMorphismsStartingIn, [ IsCapCategory, IsDenseList, IsCapCategoryObject ],
  function ( C, L, X )
    local data;

    data := FP_LINEAR_AR_DATA( C, Immutable( L ) );
    return data.maps{Positions( data.sources, FP_LINEAR_AR_INDEX( C, data, X ) )};
end );

# Give CAP the ordered additive generators and the chosen arrow lifts
# without changing the ambient category or other orderings of the list.
InstallMethodWithCache( FP_LINEAR_AR_CATEGORY, [ IsCapCategory, IsDenseList ],
  function ( C, L )
    local W, data, sources, targets;

    data := FP_LINEAR_AR_DATA( C, L );
    sources := data.sources;
    targets := data.targets;
    W := WrapperCategory( C, rec( ) : FinalizeCategory := false );
    AddAdditiveGenerators( W, cat -> List( L, x -> AsObjectInWrapperCategory( cat, x ) ) );
    AddBasisOfIrreducibleMorphisms( W, function ( cat, x, y )
        local i, j, indices;

        i := FP_LINEAR_AR_INDEX( C, data, UnderlyingCell( x ) );
        j := FP_LINEAR_AR_INDEX( C, data, UnderlyingCell( y ) );
        indices := Intersection( Positions( sources, i ), Positions( targets, j ) );
        return List( data.maps{indices}, f -> AsMorphismInWrapperCategory( cat, f ) );
    end );
    Finalize( W );
    return W;
end );

# For isomorphic indecomposables the non-isomorphisms form a proper
# subspace, so some basis element must be an isomorphism.
BindGlobal( "FP_LINEAR_AR_IDENTIFICATION", function ( C, L, Y )
    local X, iso;

    for X in L do
        if IsEqualForObjects( C, X, Y ) then
            return IdentityMorphism( C, X );
        fi;
        iso := First( BasisOfExternalHom( C, X, Y ), f -> IsIsomorphism( C, f ) );
        if iso <> fail then
            return iso;
        fi;
    od;
    Error( "no representative of the translate found; check completeness of the list" );
end );

# Share the ordered labels with the projective resolutions, including
# at projective vertices where the incoming map is not epic.
InstallMethodWithCache( FP_LINEAR_INCOMING_COMPONENTS, [ IsCapCategory, IsDenseList, IsPosInt ],
  function ( C, L, j )
    local S, arrows, incoming, labels, lookup, indices, maps, select;

    S := AuslanderReitenSpecies( C, L );
    arrows := SetOfMorphisms( S );
    incoming := Positions( IndicesOfTargets( S ), j );
    lookup := p -> IrreducibleMorphismBasis( arrows[p[1]] )[p[2]];
    # An independently chosen CAP basis need not use the same lifts as
    # the species. Only reuse components that have exact arrow labels.
    if CanCompute( C, "ComponentsOfMinimalRightAlmostSplitMorphism" ) then
        maps := ComponentsOfMinimalRightAlmostSplitMorphism( C, L[j] );
        labels := Concatenation( List( incoming, r ->
            List( [ 1 .. Length( IrreducibleMorphismBasis( arrows[r] ) ) ], i -> [ r, i ] ) ) );
        indices := List( maps, f -> First( labels, p -> lookup( p ) = f ) );
        if not fail in indices then
            return rec( indices := indices, maps := maps );
        fi;
    fi;

    select := function ( r )
        local a, basis;
        a := arrows[r];
        basis := CAP_INTERNAL_INDEPENDENT_ORBIT_INDICES( SourceActionMatrices( a ) );
        if Length( basis ) <> ArrowValuations( S )[r][1] then
            Error( "inconsistent source multiplicity" );
        fi;
        return List( basis, i -> [ r, i ] );
    end;
    indices := Concatenation( List( incoming, select ) );
    return rec( indices := indices, maps := List( indices, lookup ) );
end );

InstallMethodWithCache( FP_LINEAR_VALUED_SEQUENCE, [ IsCapCategory, IsDenseList, IsPosInt ],
  function ( C, L, j )
    local components, maps, factors, p, kernel, iso;

    components := FP_LINEAR_INCOMING_COMPONENTS( C, L, j );
    maps := components.maps;
    if IsEmpty( maps ) then
        return fail;
    fi;
    factors := List( maps, Source );
    p := UniversalMorphismFromDirectSum( C, factors, L[j], maps );
    if not IsEpimorphism( C, p ) then
        return fail;
    fi;
    kernel := KernelEmbedding( C, p );
    iso := FP_LINEAR_AR_IDENTIFICATION( C, L, Source( kernel ) );
    return rec( pair := [ PreCompose( C, iso, kernel ), p ],
        indices := components.indices, factors := factors, maps := maps );
end );

InstallMethodWithCache( FP_LINEAR_AR_SEQUENCE, [ IsCapCategory, IsDenseList, IsPosInt ],
  function ( C, L, j )
    local W, pair, iso;

    if not FP_LINEAR_AR_DATA( C, L ).split then
        pair := FP_LINEAR_VALUED_SEQUENCE( C, L, j );
        if pair = fail then
            return fail;
        fi;
        return pair.pair;
    elif CanCompute( C, "AlmostSplitSequenceEndingInOrFail" ) then
        pair := AlmostSplitSequenceEndingInOrFail( C, L[j] );
    else
        W := FP_LINEAR_AR_CATEGORY( C, L );
        pair := AlmostSplitSequenceEndingInOrFail( W, AsObjectInWrapperCategory( W, L[j] ) );
        if pair <> fail then
            pair := List( pair, UnderlyingCell );
        fi;
    fi;
    if pair = fail then
        return fail;
    fi;
    iso := FP_LINEAR_AR_IDENTIFICATION( C, L, Source( pair[1] ) );
    return Immutable( [ PreCompose( C, iso, pair[1] ), pair[2] ] );
end );

InstallMethod( AlmostSplitSequenceEndingIn, [ IsAbelianCategory, IsDenseList, IsCapCategoryObject ],
  function ( C, L, X )
    local objects, data;

    objects := Immutable( L );
    data := FP_LINEAR_AR_DATA( C, objects );
    return FP_LINEAR_AR_SEQUENCE( C, objects, FP_LINEAR_AR_INDEX( C, data, X ) );
end );

InstallMethod( AuslanderReitenTranslate, [ IsAbelianCategory, IsDenseList, IsCapCategoryObject ],
  function ( C, L, X )
    local objects, data, j, W, translate;

    objects := Immutable( L );
    data := FP_LINEAR_AR_DATA( C, objects );
    j := FP_LINEAR_AR_INDEX( C, data, X );
    if not data.split then
        translate := FP_LINEAR_VALUED_SEQUENCE( C, objects, j );
        if translate = fail then
            return fail;
        fi;
        return Source( translate.pair[1] );
    elif CanCompute( C, "AuslanderReitenTranslateOrFail" ) then
        translate := AuslanderReitenTranslateOrFail( C, objects[j] );
    else
        W := FP_LINEAR_AR_CATEGORY( C, objects );
        translate := AuslanderReitenTranslateOrFail( W, AsObjectInWrapperCategory( W, objects[j] ) );
        if translate <> fail then
            translate := UnderlyingCell( translate );
        fi;
    fi;
    if translate = fail then
        return fail;
    fi;
    return Source( FP_LINEAR_AR_IDENTIFICATION( C, objects, translate ) );
end );

InstallMethod( MeshRelations, [ IsAbelianCategory, IsDenseList ],
  function ( C, L )
    local objects, data, B, vertices, sources, targets, ambient, inverse, mesh;

    objects := Immutable( L );
    data := FP_LINEAR_AR_DATA( C, objects );
    if not data.split then
        return ValuedMeshRelations( C, objects );
    fi;
    B := data.algebra;
    vertices := SetOfObjects( B );
    sources := data.sources;
    targets := data.targets;
    ambient := CanCompute( C, "BasisOfIrreducibleMorphisms" ) and
               CanCompute( C, "CoefficientsOfMorphismModuloRadicalSquare" );
    inverse := fail;

    mesh := function ( j )
        local sequence, i, incoming, factors, kernel, p, u, expand, terms, scale;

        sequence := FP_LINEAR_AR_SEQUENCE( C, objects, j );
        if sequence = fail then
            return fail;
        fi;
        i := FP_LINEAR_AR_INDEX( C, data, Source( sequence[1] ) );
        incoming := Positions( targets, j );
        factors := objects{sources{incoming}};
        # A specialized sequence can use another middle object, order or
        # normalization. Project only a kernel of the actual quiver row.
        kernel := sequence[1];
        if CanCompute( C, "AlmostSplitSequenceEndingInOrFail" ) then
            p := UniversalMorphismFromDirectSum( C, factors, objects[j], data.maps{incoming} );
            if not IsEqualForObjects( C, Source( p ), Source( sequence[2] ) ) or
               not IsCongruentForMorphisms( C, p, sequence[2] ) then
                u := KernelEmbedding( C, p );
                kernel := PreCompose( C, FP_LINEAR_AR_IDENTIFICATION( C, objects, Source( u ) ), u );
            fi;
        fi;
        # Expand each component of the kernel map, then append the
        # corresponding incoming arrow. Their sum is the zero composite.
        expand := function ( r )
            local a, m, leg, f, indices, coeffs, nonzero, lift;

            a := incoming[r];
            m := sources[a];
            leg := PreCompose( C, kernel, ProjectionInFactorOfDirectSum( C, factors, r ) );
            f := MorphismConstructor( B, vertices[i], data.coordinates.inverse_on_morphisms( i, leg, m ), vertices[m] );
            indices := Intersection( Positions( sources, i ), Positions( targets, m ) );
            if ambient then
                coeffs := CoefficientsOfMorphismModuloRadicalSquare( C, leg );
            elif CanCompute( B, "CoefficientsOfMorphismModuloRadicalSquare" ) then
                coeffs := CoefficientsOfMorphismModuloRadicalSquare( B, f );
            else
                coeffs := fail;
            fi;

            # The quotient only determines the quadratic part of the mesh.
            # Certify the lift before discarding any higher paths.
            if coeffs <> fail then
                nonzero := PositionsProperty( coeffs, c -> not IsZero( c ) );
                if IsEmpty( nonzero ) then
                    lift := ZeroMorphism( B, vertices[i], vertices[m] );
                else
                    lift := LinearCombinationOfMorphisms( B, vertices[i], coeffs{nonzero},
                        MinimalSetOfGeneratingMorphisms( B ){indices{nonzero}}, vertices[m] );
                fi;
                if IsCongruentForMorphisms( B, f, lift ) then
                    return List( nonzero, h -> [ coeffs[h], [ indices[h], a ] ] );
                fi;
            fi;

            if inverse = fail then
                inverse := InverseOfRealizationFunctorOfMinimalPresentation( MinimalPresentationOfAlgebroid( B ) );
            fi;
            return List( DecompositionIndicesOfMorphismInAlgebroid( ApplyFunctor( inverse, f ) ),
                term -> [ term[1], Concatenation( term[2], [ a ] ) ] );
        end;
        terms := Concatenation( List( [ 1 .. Length( incoming ) ], expand ) );
        scale := terms[1][1]^-1;
        return rec( source := i, target := j,
                    terms := List( terms, t -> [ scale * t[1], t[2] ] ) );
    end;
    return Filtered( List( [ 1 .. Length( objects ) ], mesh ), m -> m <> fail );
end );

InstallMethod( ValuedMeshRelations, [ IsAbelianCategory ],
    C -> ValuedMeshRelations( C, CertifiedAdditiveGenerators( C ) ) );

InstallMethod( ValuedMeshRelations, [ IsAbelianCategory, IsDenseList ],
  function ( C, L )
    local data, B, vertices, S, mesh;

    L := Immutable( L );
    S := AuslanderReitenSpecies( C, L );
    data := FP_LINEAR_AR_TABLES( C, L );
    B := data.algebra;
    vertices := SetOfObjects( B );
    mesh := function ( j )
        local seq, kernel, i, components, expand, terms, sum, legs, a, rows, action, orbit;

        seq := FP_LINEAR_VALUED_SEQUENCE( C, L, j );
        if seq = fail then
            return fail;
        fi;
        kernel := seq.pair[1];
        i := FP_LINEAR_AR_INDEX( C, data, Source( kernel ) );
        components := List( [ 1 .. Length( seq.maps ) ], r ->
            [ PreCompose( C, kernel, ProjectionInFactorOfDirectSum( C, seq.factors, r ) ), seq.maps[r] ] );
        sum := Sum( List( components, p -> PreCompose( C, p[1], p[2] ) ) );
        if not IsZeroForMorphisms( C, sum ) then
            Error( "the lifted mesh does not vanish" );
        fi;
        expand := function ( r )
            local last, m, first, leg, f, row;

            last := seq.indices[r];
            m := IndicesOfSources( S )[last[1]];
            first := Intersection( Positions( IndicesOfSources( S ), i ), Positions( IndicesOfTargets( S ), m ) );
            if Length( first ) <> 1 then
                Error( "missing arrow from the translate to the middle summand" );
            fi;
            leg := components[r][1];
            f := MorphismConstructor( B, vertices[i], data.coordinates.inverse_on_morphisms( i, leg, m ), vertices[m] );
            row := CoefficientsOfMorphismModuloRadicalSquare( B, f );
            if ForAll( row, IsZero ) then
                Error( "a component of the minimal left almost split map is zero modulo the radical square" );
            fi;
            return rec( arrow := first[1], row := row, last := last );
        end;
        legs := List( [ 1 .. Length( components ) ], expand );
        # Check the other half of the mesh: the kernel components must
        # form a basis over the division algebra at each middle vertex.
        for a in Positions( IndicesOfSources( S ), i ) do
            rows := List( Filtered( legs, l -> l.arrow = a ), l -> l.row );
            action := TargetActionMatrices( SetOfMorphisms( S )[a] );
            orbit := Concatenation( List( rows, row -> List( action, M -> row * M ) ) );
            if Length( rows ) <> ArrowValuations( S )[a][2] or RankMat( orbit ) <> Length( orbit ) then
                Error( "the kernel components do not give a basis over the target division algebra" );
            fi;
        od;
        terms := Concatenation( List( legs, l -> List( PositionsProperty( l.row, c -> not IsZero( c ) ),
            h -> [ l.row[h], [ [ l.arrow, h ], l.last ] ] ) ) );
        return rec( source := i, target := j, terms := terms, components := components );
    end;
    return Filtered( List( [ 1 .. Length( L ) ], mesh ), m -> m <> fail );
end );
