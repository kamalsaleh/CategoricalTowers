# SPDX-License-Identifier: GPL-2.0-or-later

# Minimality makes all restrictions from the preceding projective zero.
# Each lift starts at P_i, so evaluation lands in Hom(P_i,S_i).
BindGlobal( "FC_RELATION_EXT_BLOCK", function ( C, inclusion, simple, indices, lifts )
    local k, omega, basis, n, evaluate, pairing, matrix, inverse, combine, dual;

    k := CommutativeSemiringOfLinearCategory( C );
    omega := Source( inclusion );
    basis := BasisOfExternalHom( C, omega, simple );
    n := Length( indices );
    if Length( basis ) <> n then
        Error( "the syzygy dimension does not match the number of generators" );
    fi;
    evaluate := function ( f )
        if not IsIdenticalObj( CapCategory( f ), C ) or
           not IsEqualForObjects( C, Source( f ), omega ) or
           not IsEqualForObjects( C, Range( f ), simple ) then
            Error( "expected a map from the specified syzygy to the specified simple" );
        fi;
        return List( indices, h ->
            CoefficientsOfMorphism( C, PreCompose( C, lifts[h], f ) )[1] );
    end;
    pairing := List( basis, evaluate );
    inverse := [];
    if n > 0 then
        matrix := HomalgMatrix( pairing, n, n, k );
        if RowRankOfMatrix( matrix ) <> n then
            Error( "singular comparison pairing" );
        fi;
        inverse := EntriesOfHomalgMatrixAsListList( RightDivide( HomalgIdentityMatrix( n, k ), matrix ) );
    fi;
    combine := function ( maps, row )
        if Length( row ) <> n then
            Error( "wrong number of dual coordinates" );
        fi;
        if n = 0 then
            return ZeroMorphism( C, omega, simple );
        fi;
        return LinearCombinationOfMorphisms( C, omega, row, maps, simple );
    end;
    dual := List( inverse, row -> combine( basis, row ) );
    return rec( indices := indices, basis := basis, pairing := pairing, inverse := inverse,
        dual_basis := dual, to_dual := evaluate, from_dual := row -> combine( dual, row ) );
end );

InstallMethod( RelationExtComparison, [ IsPreSheafCategory ],
  function ( C )
    local A, Y, vertices, arrows, simples, projectives, indices, src, tgt, resolution,
          resolutions, first, lifted, relations, lift_relation, second, blocks;

    A := Source( C );
    if not IsFpAlgebroidFromDataTables( A ) or not FC_AR_PRESHEAVES( C ) then
        Error( "expected presheaves over an admissible data-table algebroid over a field" );
    fi;
    Y := YonedaEmbeddingOfSourceCategory( C );
    vertices := SetOfObjects( A );
    arrows := SetOfGeneratingMorphisms( A );
    simples := SimpleObjects( C );
    projectives := List( vertices, x -> ApplyFunctor( Y, x ) );
    indices := [ 1 .. Length( vertices ) ];
    src := List( arrows, a -> ObjectIndex( Source( a ) ) );
    tgt := List( arrows, a -> ObjectIndex( Range( a ) ) );

    # Fix P_j -> S_j to be the basis vector of the one-dimensional Hom.
    # The next projective cover is computed without the defining relations.
    resolution := function ( j )
        local p, u, e, v;

        p := BasisOfExternalHom( C, projectives[j], simples[j] )[1];
        u := KernelEmbedding( C, p );
        e := FC_AR_COVER( C, Source( u ) );
        v := KernelEmbedding( C, e );
        return rec( top := p, omega1 := u, cover := e, omega2 := v );
    end;
    resolutions := List( indices, resolution );
    first := List( [ 1 .. Length( arrows ) ], h ->
        LiftAlongMonomorphism( C, resolutions[tgt[h]].omega1, ApplyFunctor( Y, arrows[h] ) ) );
    lifted := List( [ 1 .. Length( arrows ) ], h ->
        Lift( C, first[h], resolutions[tgt[h]].cover ) );

    # Split each path at its last arrow. The weighted sum of lifted
    # paths vanishes after the cover and therefore factors through Omega^2.
    relations := MinimalSetOfDefiningRelationsOfAlgebroid( A );
    lift_relation := function ( r )
        local i, j, v, term, f;

        i := r[1]+1;
        j := r[2]+1;
        v := resolutions[j].omega2;
        term := function ( w )
            local h, word, prefix;
            h := Last( w )+1;
            word := 1 + w{[ 1 .. Length( w ) - 1 ]};
            prefix := PreComposeList( A, vertices[i], arrows{word}, vertices[src[h]] );
            return PreCompose( C, ApplyFunctor( Y, prefix ), lifted[h] );
        end;
        f := LinearCombinationOfMorphisms( C, projectives[i], r[3], List( r[4], term ), Range( v ) );
        return LiftAlongMonomorphism( C, v, f );
    end;
    second := List( relations, lift_relation );
    blocks := function ( inclusion, endpoints, maps )
        return List( indices, j -> List( indices, i -> FC_RELATION_EXT_BLOCK( C,
            inclusion( resolutions[j] ), simples[i], Positions( endpoints, [ i, j ] ), maps ) ) );
    end;
    return rec( simples := simples, resolutions := resolutions, relations := relations,
        sources := src, targets := tgt, arrow_lifts := first, projective_lifts := lifted, relation_lifts := second,
        ext1 := blocks( d -> d.omega1, ListN( src, tgt, { i, j } -> [ i, j ] ), first ),
        ext2 := blocks( d -> d.omega2, List( relations, r -> [ r[1]+1, r[2]+1 ] ), second ) );
end );

BindGlobal( "FC_YONEDA_PRODUCT", function ( C, data, a, b )
    local i, j, k, alpha, beta, d, e, lift, shifted, f, block;

    if a > Length( data.sources ) or b > Length( data.sources ) or data.targets[a] <> data.sources[b] then
        Error( "expected two composable arrow indices in path order" );
    fi;
    i := data.sources[a];
    j := data.targets[a];
    k := data.targets[b];
    alpha := data.ext1[j][i];
    beta := data.ext1[k][j];
    d := data.resolutions[k];
    e := data.resolutions[j];
    # Lift beta through P_j and restrict to the kernels, then apply alpha.
    lift := Lift( C, PreCompose( C, d.cover, beta.dual_basis[Position( beta.indices, b )] ), e.top );
    shifted := LiftAlongMonomorphism( C, e.omega1, PreCompose( C, d.omega2, lift ) );
    f := PreCompose( C, shifted, alpha.dual_basis[Position( alpha.indices, a )] );
    block := data.ext2[k][i];
    return rec( lift := lift, shifted := shifted, representative := f,
        indices := block.indices, coordinates := block.to_dual( f ) );
end );

InstallMethod( YonedaProductOfArrowClasses, [ IsPreSheafCategory, IsPosInt, IsPosInt ],
    { C, a, b } -> FC_YONEDA_PRODUCT( C, RelationExtComparison( C ), a, b ) );

InstallMethod( MeshExtComparison, [ IsAbelianCategory ],
    C -> MeshExtComparison( C, CertifiedAdditiveGenerators( C ) ) );

InstallMethod( MeshExtComparison, [ IsAbelianCategory, IsDenseList ],
  function ( C, L )
    local tables, B, D, Y, vertices, indices, P, S, arrows, labels, src, tgt,
          maps, residues, selected, resolution, resolutions, first, lifted,
          meshes, relations, lift_mesh, second, blocks, simples;

    tables := FP_LINEAR_AR_TABLES( C, Immutable( L ) );
    B := tables.algebra;
    meshes := ValuedMeshRelations( C, L );
    S := GabrielSpecies( B );
    arrows := SetOfMorphisms( S );
    D := PreSheaves( B );
    Y := YonedaEmbeddingOfSourceCategory( D );
    vertices := SetOfObjects( B );
    indices := [ 1 .. Length( vertices ) ];
    P := List( vertices, x -> ApplyFunctor( Y, x ) );
    residues := List( SetOfObjects( S ), v ->
        List( ResidueBasisLifts( v ), f -> ApplyFunctor( Y, f ) ) );
    labels := Concatenation( List( [ 1 .. Length( arrows ) ], a ->
        List( [ 1 .. Length( IrreducibleMorphismBasis( arrows[a] ) ) ], h -> [ a, h ] ) ) );
    src := List( labels, p -> IndicesOfSources( S )[p[1]] );
    tgt := List( labels, p -> IndicesOfTargets( S )[p[1]] );
    maps := List( labels, p -> ApplyFunctor( Y, IrreducibleMorphismBasis( arrows[p[1]] )[p[2]] ) );

    # The incoming irreducibles generate rad P_j. Take just one copy
    # of P_i per independent orbit to obtain its minimal projective cover.
    selected := Concatenation( List( [ 1 .. Length( arrows ) ], a ->
        List( CAP_INTERNAL_INDEPENDENT_ORBIT_INDICES( SourceActionMatrices( arrows[a] ) ),
            h -> Position( labels, [ a, h ] ) ) ) );
    resolution := function ( j )
        local incoming, q, p, u, e;
        incoming := maps{Filtered( selected, h -> tgt[h] = j )};
        if IsEmpty( incoming ) then
            q := ZeroMorphism( D, ZeroObject( D ), P[j] );
        else
            q := UniversalMorphismFromDirectSum( D, List( incoming, Source ), P[j], incoming );
        fi;
        p := CokernelProjection( D, q );
        u := KernelEmbedding( D, p );
        e := LiftAlongMonomorphism( D, u, q );
        return rec( top := p, omega1 := u, cover := e, omega2 := KernelEmbedding( D, e ) );
    end;
    resolutions := List( indices, resolution );
    simples := List( resolutions, d -> Range( d.top ) );
    first := List( [ 1 .. Length( maps ) ], h ->
        LiftAlongMonomorphism( D, resolutions[tgt[h]].omega1, maps[h] ) );
    lifted := List( [ 1 .. Length( maps ) ], h ->
        Lift( D, first[h], resolutions[tgt[h]].cover ) );

    # Use the actual kernel legs here. Their quadratic coordinates alone
    # need not compose to zero in the presence of higher radical terms.
    lift_mesh := function ( mesh )
        local i, j, term, v, f, incoming;
        i := mesh.source;
        j := mesh.target;
        v := resolutions[j].omega2;
        incoming := FP_LINEAR_VALUED_SEQUENCE( C, Immutable( L ), j ).indices;
        term := function ( pair, label )
            local h, m, prefix;
            h := Position( labels, label );
            m := src[h];
            prefix := MorphismConstructor( B, vertices[i],
                tables.coordinates.inverse_on_morphisms( i, pair[1], m ), vertices[m] );
            return PreCompose( D, ApplyFunctor( Y, prefix ), lifted[h] );
        end;
        f := LiftAlongMonomorphism( D, v, Sum( ListN( mesh.components, incoming, term ) ) );
        return List( residues[i], d -> PreCompose( D, d, f ) );
    end;
    second := Concatenation( List( meshes, lift_mesh ) );
    relations := Concatenation( List( [ 1 .. Length( meshes ) ], r ->
        List( [ 1 .. Length( residues[meshes[r].source] ) ], h -> [ r, h ] ) ) );
    blocks := function ( inclusion, endpoints, lifts )
        return List( indices, j -> List( indices, i -> FC_RELATION_EXT_BLOCK( D,
            inclusion( resolutions[j] ), simples[i], Positions( endpoints, [ i, j ] ), lifts ) ) );
    end;
    return rec( category := D, species := S, meshes := meshes, arrows := labels,
        residues := residues, simples := simples, resolutions := resolutions, relations := relations,
        sources := src, targets := tgt, arrow_lifts := first, projective_lifts := lifted,
        relation_lifts := second,
        ext1 := blocks( d -> d.omega1, ListN( src, tgt, { i, j } -> [ i, j ] ), first ),
        ext2 := blocks( d -> d.omega2, List( relations, p ->
            [ meshes[p[1]].source, meshes[p[1]].target ] ), second ) );
end );

InstallMethod( YonedaProductOfMeshClasses, [ IsRecord, IsPosInt, IsPosInt ],
  function ( T, a, b )
    local D, product, x, y, arrows, j, top, residue, k, n, gram, inverse,
          source, middle, target, contract;

    D := T.category;
    product := FC_YONEDA_PRODUCT( D, T, a, b );
    x := T.arrows[a];
    y := T.arrows[b];
    arrows := SetOfMorphisms( T.species );
    j := T.targets[a];
    top := T.resolutions[j].top;
    residue := T.residues[j];
    k := CommutativeSemiringOfLinearCategory( D );
    n := Length( residue );

    # Recover the division-valued functional beta(g) from the scalars
    # lambda(d beta(g)) for d in the middle residue basis. Every nonzero
    # functional lambda on a division algebra gives a perfect pairing.
    gram := List( residue, e -> List( residue, d ->
        CoefficientsOfMorphism( D, PreCompose( D, d, PreCompose( D, e, top ) ) )[1] ) );
    inverse := EntriesOfHomalgMatrixAsListList(
        RightDivide( HomalgIdentityMatrix( n, k ), HomalgMatrix( gram, n, n, k ) ) );
    source := SourceActionMatrices( arrows[x[1]] );
    middle := SourceActionMatrices( arrows[y[1]] );
    target := TargetActionMatrices( arrows[x[1]] );
    contract := function ( h )
        local r, terms, evaluate;
        r := T.relations[h];
        terms := Filtered( T.meshes[r[1]].terms, t ->
            t[2][1][1] = x[1] and t[2][2][1] = y[1] );
        evaluate := function ( t )
            local f, g, coeffs;
            f := t[2][1][2];
            g := t[2][2][2];
            coeffs := List( middle, M -> M[g][y[2]] ) * inverse;
            return t[1] * ( source[r[2]][f] * Sum( ListN( coeffs, target, { c, M } -> c * M ) ) )[x[2]];
        end;
        return Sum( terms, evaluate, Zero( k ) );
    end;
    product.mesh_coordinates := List( product.indices, contract );
    return product;
end );
