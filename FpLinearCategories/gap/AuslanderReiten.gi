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

InstallMethodWithCache( FP_LINEAR_AR_DATA, [ IsCapCategory, IsDenseList ],
  function ( C, L )
    local data, B, Q, maps;

    data := FP_LINEAR_AR_TABLES( C, L );
    B := data.algebra;
    if not IsSplitBasicAlgebroid( B ) then
        Error( "expected pairwise non-isomorphic nonzero indecomposables with split residue fields" );
    fi;
    Q := GabrielQuiver( B );
    maps := List( MinimalSetOfGeneratingMorphisms( B ), a ->
        data.coordinates.embedding_on_morphisms( L[ObjectIndex( Source( a ) )], a, L[ObjectIndex( Range( a ) )] ) );
    return rec( algebra := B, quiver := Q, maps := maps, coordinates := data.coordinates );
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
    return data.maps{Positions( IndicesOfTargets( data.quiver ), FP_LINEAR_AR_INDEX( C, data, X ) )};
end );

InstallMethod( IrreducibleMorphismsStartingIn, [ IsCapCategory, IsDenseList, IsCapCategoryObject ],
  function ( C, L, X )
    local data;

    data := FP_LINEAR_AR_DATA( C, Immutable( L ) );
    return data.maps{Positions( IndicesOfSources( data.quiver ), FP_LINEAR_AR_INDEX( C, data, X ) )};
end );

# Give CAP the ordered additive generators and the chosen arrow lifts
# without changing the ambient category or other orderings of the list.
InstallMethodWithCache( FP_LINEAR_AR_CATEGORY, [ IsCapCategory, IsDenseList ],
  function ( C, L )
    local W, data, sources, targets;

    data := FP_LINEAR_AR_DATA( C, L );
    sources := IndicesOfSources( data.quiver );
    targets := IndicesOfTargets( data.quiver );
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

InstallMethodWithCache( FP_LINEAR_AR_SEQUENCE, [ IsCapCategory, IsDenseList, IsPosInt ],
  function ( C, L, j )
    local W, pair, iso;

    if CanCompute( C, "AlmostSplitSequenceEndingInOrFail" ) then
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
    if CanCompute( C, "AuslanderReitenTranslateOrFail" ) then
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
    B := data.algebra;
    vertices := SetOfObjects( B );
    sources := IndicesOfSources( data.quiver );
    targets := IndicesOfTargets( data.quiver );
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
