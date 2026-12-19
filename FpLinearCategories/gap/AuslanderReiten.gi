# SPDX-License-Identifier: GPL-2.0-or-later

# Use an immutable snapshot of the ordered list as the cache key.
InstallMethodWithCache( FP_LINEAR_AR_DATA, [ IsCapCategory, IsDenseList ],
  function ( C, L )
    local tables, B, Q, maps;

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
    if not IsSplitBasicAlgebroid( B ) then
        Error( "expected pairwise non-isomorphic nonzero indecomposables with split residue fields" );
    fi;
    Q := GabrielQuiver( B );
    maps := List( MinimalSetOfGeneratingMorphisms( B ), a ->
        tables[8].embedding_on_morphisms( L[ObjectIndex( Source( a ) )], a, L[ObjectIndex( Range( a ) )] ) );
    return rec( algebra := B, quiver := Q, maps := maps, coordinates := tables[8] );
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

InstallMethodWithCache( FP_LINEAR_AR_SEQUENCE, [ IsCapCategory, IsDenseList, IsPosInt ],
  function ( C, L, j )
    local incoming, p, u, X, iso;

    incoming := IrreducibleMorphismsEndingIn( C, L, L[j] );
    if IsEmpty( incoming ) then
        return fail;
    fi;
    p := UniversalMorphismFromDirectSum( C, List( incoming, Source ), L[j], incoming );
    if not IsEpimorphism( C, p ) then
        return fail;
    fi;
    u := KernelEmbedding( C, p );

    # For isomorphic indecomposables the non-isomorphisms form a proper
    # subspace, so some basis element must be an isomorphism.
    for X in L do
        iso := First( BasisOfExternalHom( C, X, Source( u ) ), f -> IsIsomorphism( C, f ) );
        if iso <> fail then
            return Immutable( [ PreCompose( C, iso, u ), p ] );
        fi;
    od;
    Error( "no representative of the kernel found; check completeness of the list" );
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
    local sequence;

    sequence := AlmostSplitSequenceEndingIn( C, L, X );
    if sequence = fail then
        return fail;
    fi;
    return Source( sequence[1] );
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
        local sequence, i, incoming, factors, expand, terms, scale;

        sequence := FP_LINEAR_AR_SEQUENCE( C, objects, j );
        if sequence = fail then
            return fail;
        fi;
        i := FP_LINEAR_AR_INDEX( C, data, Source( sequence[1] ) );
        incoming := Positions( targets, j );
        factors := objects{sources{incoming}};
        # Expand each component of the kernel map, then append the
        # corresponding incoming arrow. Their sum is the zero composite.
        expand := function ( r )
            local a, m, leg, f, indices, coeffs, nonzero, lift;

            a := incoming[r];
            m := sources[a];
            leg := PreCompose( C, sequence[1], ProjectionInFactorOfDirectSum( C, factors, r ) );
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
