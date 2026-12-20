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
    return rec( category := C, simples := simples, resolutions := resolutions, relations := relations,
        sources := src, targets := tgt, arrow_lifts := first, projective_lifts := lifted, relation_lifts := second,
        ext1 := blocks( d -> d.omega1, ListN( src, tgt, { i, j } -> [ i, j ] ), first ),
        ext2 := blocks( d -> d.omega2, List( relations, r -> [ r[1]+1, r[2]+1 ] ), second ) );
end );

BindGlobal( "FC_YONEDA_PRODUCT", function ( C, data, a, b )
    local i, j, k, alpha, beta, d, e, comparison, block;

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
    # Keep the minimal resolution and its chosen relation coordinates.
    comparison := YonedaProductWithGivenProjectiveResolutionSteps( C,
        beta.dual_basis[Position( beta.indices, b )], alpha.dual_basis[Position( alpha.indices, a )],
        [ [ d.omega2, d.cover ] ], [ [ e.omega1, e.top ] ] );
    block := data.ext2[k][i];
    return rec( lift := comparison[1], shifted := comparison[2], representative := comparison[3],
        indices := block.indices, coordinates := block.to_dual( comparison[3] ) );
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
    selected := List( indices, j -> FP_LINEAR_INCOMING_COMPONENTS( C, Immutable( L ), j ).indices );
    resolution := function ( j )
        local incoming, q, p, u, e;
        incoming := List( selected[j], label -> maps[Position( labels, label )] );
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
        incoming := selected[j];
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

# For a composable pair a:i->j, b:j->l balance the dual classes
# beta:S_l->S_j[1], alpha:S_j->S_i[1] by (beta d) alpha = beta (d alpha).
# Induce both actions from the same lift on P_j, before taking products.
BindGlobal( "FC_DUAL_BALANCING_ROWS", function ( T, pairs, pair )
    local D, a, b, i, j, l, x, y, alpha, beta, d, row;

    if not IsBound( T.residues ) then
        return [];
    fi;
    D := T.category;
    a := pair[1];
    b := pair[2];
    i := T.sources[a];
    j := T.targets[a];
    l := T.targets[b];
    x := T.ext1[j][i];
    y := T.ext1[l][j];
    alpha := x.dual_basis[Position( x.indices, a )];
    beta := y.dual_basis[Position( y.indices, b )];
    d := T.resolutions[j];
    row := function ( f )
        local top, syzygy, left, right, v, h;
        top := ColiftAlongEpimorphism( D, d.top, PreCompose( D, f, d.top ) );
        syzygy := LiftAlongMonomorphism( D, d.omega1, PreCompose( D, d.omega1, f ) );
        left := y.to_dual( PreCompose( D, beta, top ) );
        right := x.to_dual( PreCompose( D, syzygy, alpha ) );
        v := ListWithIdenticalEntries( Length( pairs ), Zero( left[1] ) );
        v{List( y.indices, t -> Position( pairs, [ a, t ] ) )} := left;
        h := List( x.indices, t -> Position( pairs, [ t, b ] ) );
        v{h} := v{h} - right;
        return v;
    end;
    return List( T.residues[j], row );
end );

InstallMethod( QuadraticDualComparison, [ IsRecord ],
  function ( T )
    local D, k, V, indices, pairs, map, rows, balance, product, products, expand,
          coefficient, dual, yoneda, descend, orthogonal, kernel, quotient, comparison;

    D := T.category;
    k := CommutativeSemiringOfLinearCategory( D );
    V := CategoryOfRows( k );
    indices := [ 1 .. Length( T.sources ) ];
    pairs := Concatenation( List( indices, a ->
        List( Positions( T.sources, T.targets[a] ), b -> [ a, b ] ) ) );
    map := function ( rows, n )
        local m;
        m := Length( rows );
        if m = 0 or n = 0 then
            return ZeroMorphism( V, m / V, n / V );
        fi;
        return CategoryOfRowsMorphism( m / V, HomalgMatrix( rows, m, n, k ), n / V );
    end;
    rows := Concatenation( List( pairs, p -> FC_DUAL_BALANCING_ROWS( T, pairs, p ) ) );
    balance := CokernelProjection( V, map( rows, Length( pairs ) ) );
    product := function ( p )
        if IsBound( T.meshes ) then
            return YonedaProductOfMeshClasses( T, p[1], p[2] );
        fi;
        return FC_YONEDA_PRODUCT( D, T, p[1], p[2] );
    end;
    products := List( pairs, product );
    expand := function ( p, values )
        local v;
        v := ListWithIdenticalEntries( Length( T.relations ), Zero( k ) );
        v{p.indices} := values;
        return v;
    end;
    coefficient := { r, p } -> Sum( Positions( r[4], p - 1 ), h -> r[3][h], Zero( k ) );
    if IsBound( T.meshes ) then
        dual := List( products, p -> expand( p, p.mesh_coordinates ) );
    else
        dual := List( pairs, p -> List( T.relations, r -> coefficient( r, p ) ) );
    fi;
    yoneda := List( products, p -> expand( p, p.coordinates ) );
    descend := function ( matrix )
        local f;
        f := map( matrix, Length( T.relations ) );
        if not IsZeroForMorphisms( V, PreCompose( V, KernelEmbedding( V, balance ), f ) ) then
            Error( "the pairing does not respect the middle division algebra" );
        fi;
        return ColiftAlongEpimorphism( V, balance, f );
    end;
    dual := descend( dual );
    yoneda := descend( yoneda );
    orthogonal := KernelEmbedding( V, dual );
    kernel := KernelEmbedding( V, yoneda );
    if not IsCongruentForMorphisms( V, dual, yoneda ) then
        Error( "the quadratic pairing and the Yoneda product disagree" );
    fi;
    quotient := CokernelProjection( V, orthogonal );
    comparison := ColiftAlongEpimorphism( V, quotient, yoneda );
    return rec( pairs := pairs, products := products, balance := balance, pairing := dual, multiplication := yoneda,
        orthogonal := orthogonal, yoneda_kernel := kernel, quotient := quotient,
        comparison := comparison, is_isomorphism := IsIsomorphism( V, comparison ) );
end );

InstallMethod( DegreeThreeProjectionOfQuadraticDual, [ IsRecord ],
  function ( Q )
    local V, pairs, triples, kernel, rows, multiples, relations, m, n;

    V := CapCategory( Q.balance );
    pairs := Q.pairs;
    triples := Concatenation( List( pairs, p ->
        List( Filtered( pairs, q -> p[2] = q[1] ), q -> [ p[1], p[2], q[2] ] ) ) );
    n := Length( triples );
    if n = 0 then
        return IdentityMorphism( V, ZeroObject( V ) );
    fi;
    # Pull back the annihilator to ordinary arrow pairs. Extending this
    # kernel on both sides also imposes balancing at both internal vertices.
    kernel := KernelEmbedding( V, PreCompose( V, Q.balance, Q.pairing ) );
    if IsZeroForObjects( V, Source( kernel ) ) then
        return IdentityMorphism( V, n / V );
    fi;
    rows := EntriesOfHomalgMatrixAsListList( UnderlyingMatrix( kernel ) );
    multiples := function ( side, rest )
        local positions, extend;
        positions := List( triples, t -> Position( pairs, t{rest} ) );
        extend := function ( a )
            local support;
            support := PositionsProperty( triples, t -> t[side] = a );
            return List( rows, function ( r )
                local v;
                v := ListWithIdenticalEntries( n, Zero( r[1] ) );
                v{support} := r{positions{support}};
                return v;
            end );
        end;
        return Concatenation( List( Set( triples, t -> t[side] ), extend ) );
    end;
    relations := Concatenation( multiples( 1, [2,3] ), multiples( 3, [1,2] ) );
    m := Length( relations );
    return CokernelProjection( V, CategoryOfRowsMorphism( m / V,
        HomalgMatrix( relations, m, n, HomalgRing( UnderlyingMatrix( kernel ) ) ), n / V ) );
end );
