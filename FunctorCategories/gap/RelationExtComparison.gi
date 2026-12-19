# SPDX-License-Identifier: GPL-2.0-or-later

# Minimality makes all restrictions from the preceding projective zero.
# Each lift starts at P_i, so evaluation lands in k times its chosen top.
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

InstallMethod( YonedaProductOfArrowClasses, [ IsPreSheafCategory, IsPosInt, IsPosInt ],
  function ( C, a, b )
    local data, i, j, k, alpha, beta, d, e, lift, shifted, f, block;

    data := RelationExtComparison( C );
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
