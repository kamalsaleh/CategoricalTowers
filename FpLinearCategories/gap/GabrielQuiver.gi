# SPDX-License-Identifier: GPL-2.0-or-later

# In an admissible path basis the only length-zero paths are identities.
AddDerivationToCAP( BasisOfRadicalOfExternalHom,
    "Select positive-length paths in an admissible algebroid",
    [ [ BasisOfExternalHom, 1 ] ],
  function ( cat, x, y )
    local paths;

    paths := DecompositionIndicesOfBasesElements( cat )[ObjectIndex( x )][ObjectIndex( y )];
    return BasisOfExternalHom( cat, x, y ){PositionsProperty( paths, p -> not IsEmpty( p ) )};
end : CategoryFilter := cat -> IsFpAlgebroidFromDataTablesOverField( cat ) and
    HasIsAdmissibleAlgebroid( cat ) and IsAdmissibleAlgebroid( cat ) );

# Extend a basis in one Hom, retaining the original morphisms and their
# words. Only the auxiliary rows used for elimination are normalized.
BindGlobal( "FP_LINEAR_CATEGORY_EXTEND_PATH_BASIS",
  function ( basis, path )
    local x, b, a, pivot;

    x := CoefficientsOfMorphism( CapCategory( path.morphism ), path.morphism );
    for b in basis do
        a := x[b.pivot];
        if not IsZero( a ) then
            x := ListN( x, b.row, { c, d } -> c - a * d );
        fi;
    od;
    pivot := PositionProperty( x, c -> not IsZero( c ) );
    if pivot = fail then
        return basis;
    fi;
    a := x[pivot]^-1;
    return Concatenation( basis, [ rec( morphism := path.morphism, word := path.word,
                                       pivot := pivot, row := List( x, c -> a * c ) ) ] );
end );

# Return the subsequence of candidates extending the given independent list.
BindGlobal( "FP_LINEAR_CATEGORY_COMPLEMENT",
  function ( basis, candidates )
    local f, C, entries, extended;

    if IsEmpty( candidates ) then
        return [ ];
    fi;
    f := candidates[1];
    C := CapCategory( f );
    if IsEmpty( basis ) and CanCompute( C, "BasisOfSpanOfMorphisms" ) then
        return BasisOfSpanOfMorphisms( C, Source( f ), Range( f ), candidates );
    elif CanCompute( C, "BasisOfComplementOfSubspaceOfExternalHom" ) then
        return BasisOfComplementOfSubspaceOfExternalHom( C, Source( f ), Range( f ), basis, candidates );
    fi;

    # Keep path elimination for coefficient fields without CAP subspace operations.
    entries := List( Concatenation( basis, candidates ), f -> rec( morphism := f, word := [] ) );
    extended := Iterated( Concatenation( [ [] ], entries ), FP_LINEAR_CATEGORY_EXTEND_PATH_BASIS );
    return List( [ Length( basis ) + 1 .. Length( extended ) ], i -> extended[i].morphism );
end );

# In a split local algebra of dimension d, f = lambda * id + u with u^d = 0.
# The trace of left multiplication is d * lambda. If d vanishes in k,
# a p-power q >= d gives f^q = lambda^q * id instead.
BindGlobal( "FP_LINEAR_CATEGORY_RESIDUE",
  function ( A, f, basis, idpos, k )
    local d, p, q, power, a, degree, e;

    d := Length( basis );
    p := Characteristic( k );
    if p = 0 or d mod p <> 0 then
        return Sum( [ 1 .. d ], i -> CoefficientsList( PreCompose( A, f, basis[i] ) )[i] )
               * ( d * One( k ) )^-1;
    fi;

    power := f;
    q := 1;
    e := 0;
    while q < d do
        power := PreComposeList( A, ListWithIdenticalEntries( p, power ) );
        q := q * p;
        e := e + 1;
    od;
    a := CoefficientsList( power )[idpos];
    if a^q = a then
        return a;
    fi;
    if IsFFE( a ) then
        degree := DegreeFFE( a );
        return a^(p^((-e) mod degree));
    fi;
    Error( "the scalar requires inverse Frobenius over the coefficient field" );
end );

# Basis of the (i,j) component of a product of two ideals, given the
# indices of the nonempty entries in each column of the right factor.
BindGlobal( "FP_LINEAR_PRODUCT_COMPONENT",
  function ( A, left, right, incoming, i, j )
    local middle, products;

    middle := Filtered( incoming[j], h -> not IsEmpty( left[i][h] ) );
    products := Concatenation( List( middle, h -> Concatenation( List( left[i][h],
        f -> List( right[h][j], g -> PreCompose( A, f, g ) ) ) ) ) );
    return FP_LINEAR_CATEGORY_COMPLEMENT( [], products );
end );

# Multiply on the right by a spanning family of the radical, or by
# the arrows for a known admissible presentation. Include the zero layer.
BindGlobal( "FP_LINEAR_RADICAL_POWERS_FROM_BASIS",
  function ( A, radical, factors, check_closure )
    local indices, incoming, dimension, powers, prev, next;

    indices := [ 1 .. Length( radical ) ];
    incoming := List( indices, j -> Filtered( indices, h -> not IsEmpty( factors[h][j] ) ) );
    dimension := table -> Sum( table, row -> Sum( row, Length ) );
    powers := [ radical ];
    prev := radical;
    while dimension( prev ) > 0 do
        next := List( indices, i -> List( indices, j ->
            FP_LINEAR_PRODUCT_COMPONENT( A, prev, factors, incoming, i, j ) ) );
        # Only diagonal components can fail closure.
        if check_closure and Length( powers ) = 1 and ForAny( indices, i ->
            not IsEmpty( FP_LINEAR_CATEGORY_COMPLEMENT( radical[i][i], next[i][i] ) ) ) then
            return fail;
        fi;
        if dimension( next ) >= dimension( prev ) then
            return fail;
        fi;
        powers := Concatenation( powers, [ next ] );
        prev := next;
    od;
    return powers;
end );

# Verify the candidate ideal before returning any result. Closure of J under
# multiplication suffices since the other basis vectors are vertex identities.
# A nilpotent ideal with quotient k^n is necessarily the Jacobson radical.
InstallMethod( FP_LINEAR_CATEGORY_RADICAL_POWERS_OR_FAIL,
        [ IsFpAlgebroidFromDataTables ],
  function ( A )
    local k, indices, bases, dec, known, positions, radical, factors, component, arrows;

    k := CommutativeSemiringOfLinearCategory( A );
    if not IsFieldForHomalg( k ) then
        Error( "the coefficient ring must be a field" );
    fi;
    bases := BasesElements( A );
    indices := [ 1 .. Length( bases ) ];
    dec := DecompositionIndicesOfBasesElements( A );
    known := HasIsAdmissibleAlgebroid( A ) and IsAdmissibleAlgebroid( A );
    positions := List( indices, i -> Position( dec[i][i], [] ) );
    if fail in positions then
        return fail;
    fi;

    component := function ( i, j )
        local pos, basis, rest;

        if i <> j then
            return bases[i][j];
        fi;
        pos := positions[i];
        basis := bases[i][i];
        rest := basis{Difference( [ 1 .. Length( basis ) ], [ pos ] )};
        if known then
            return rest;
        fi;
        return List( rest, f -> f - FP_LINEAR_CATEGORY_RESIDUE( A, f, basis, pos, k ) * basis[pos] );
    end;
    radical := List( indices, i -> List( indices, j -> component( i, j ) ) );

    # In an admissible presentation every positive-length path ends in an
    # arrow. Hence J^n times the arrows already spans J^(n+1).
    if known then
        arrows := SetOfGeneratingMorphisms( A );
        factors := List( indices, i -> List( indices, j ->
            Filtered( arrows, f -> ObjectIndex( Source( f ) ) = i and ObjectIndex( Target( f ) ) = j ) ) );
    else
        factors := radical;
    fi;

    return FP_LINEAR_RADICAL_POWERS_FROM_BASIS( A, radical, factors, not known );
end );

InstallMethod( IsSplitBasicAlgebroid,
        [ IsFpAlgebroidFromDataTables ],
  function ( A )
    if HasIsBasicAlgebroid( A ) and not IsBasicAlgebroid( A ) then
        return false;
    fi;
    if not IsFieldForHomalg( CommutativeSemiringOfLinearCategory( A ) ) then
        Error( "the coefficient ring must be a field" );
    fi;
    return ( HasIsAdmissibleAlgebroid( A ) and IsAdmissibleAlgebroid( A ) )
           or FP_LINEAR_CATEGORY_RADICAL_POWERS_OR_FAIL( A ) <> fail;
end );

# Between distinct primitive representatives every map belongs to the
# radical, even if both idempotents act on the same original object.
InstallMethod( FP_LINEAR_PRIMITIVE_RADICAL,
        [ IsFpAlgebroidFromDataTables ],
  function ( A )
    local reps, indices, component;

    reps := FP_LINEAR_PRIMITIVE_CLASSES( A ).representatives;
    indices := [ 1 .. Length( reps ) ];
    component := function ( i, j )
        local e, f, basis;

        e := reps[i];
        f := reps[j];
        if i = j then
            return FP_LINEAR_SPLIT_CORNER_RADICAL_OR_FAIL( e );
        fi;
        basis := BasisOfExternalHom( A, Source( e ), Source( f ) );
        return FP_LINEAR_CATEGORY_COMPLEMENT( [], List( basis, g ->
            PreCompose( A, PreCompose( A, e, g ), f ) ) );
    end;
    return List( indices, i -> List( indices, j -> component( i, j ) ) );
end );

# One representative per intermediate isomorphism class suffices for
# products. Restore multiplicities only when returning the requested layer.
InstallMethod( FP_LINEAR_PRIMITIVE_RADICAL_POWERS,
        [ IsFpAlgebroidFromDataTables ],
  function ( A )
    local radical, powers;

    radical := FP_LINEAR_PRIMITIVE_RADICAL( A );
    powers := FP_LINEAR_RADICAL_POWERS_FROM_BASIS( A, radical, radical, false );
    if powers = fail then
        Error( "the radical on primitive summands is not nilpotent" );
    fi;
    return powers;
end );

# For each pair of copies s,t transport the basis of the corresponding
# block via X -> P_s -> P_t -> Y. Orthogonality makes the sum direct.
BindGlobal( "FP_LINEAR_LIFT_RADICAL_LAYER",
  function ( A, layer )
    local parts, block;

    parts := FP_LINEAR_PRIMITIVE_CLASSES( A ).parts;
    block := { s, t } -> List( layer[s.index][t.index],
        f -> PreCompose( A, PreCompose( A, s.projection, f ), t.inclusion ) );
    return Concatenation( List( parts, s -> Concatenation( List( parts, t -> block( s, t ) ) ) ) );
end );

# CAP computes the filtration in the full subcategory on all vertices.
# Retain the block layout and the supplied degree-one representatives.
InstallMethod( FP_LINEAR_GENERAL_RADICAL_POWERS,
        [ IsFpAlgebroidFromDataTables ],
  function ( A )
    local objects, blocks, powers, i;

    objects := SetOfObjects( A );
    blocks := function ( layer )
        local table, f;

        table := List( objects, x -> List( objects, y -> [] ) );
        for f in layer do
            Add( table[ObjectIndex( Source( f ) )][ObjectIndex( Range( f ) )], f );
        od;
        return table;
    end;
    powers := List( RadicalNilpotencyCertificate( A, objects ), blocks );
    if Length( powers ) > 1 then
        for i in [ 1 .. Length( objects ) ] do
            if not IsEmpty( FP_LINEAR_CATEGORY_COMPLEMENT( powers[1][i][i], powers[2][i][i] ) ) then
                Error( "the computed radical failed the closure check" );
            fi;
        od;
    fi;
    return powers;
end );

BindGlobal( "FP_LINEAR_USE_GENERAL_RADICAL",
  function ( A )
    # Avoid a division-algebra test when splitness is unknown. Keep a
    # consistent basis if splitness becomes known between calls.
    return HasFP_LINEAR_GENERAL_RADICAL_POWERS( A ) or
       not ( HasIsSplitAlgebroid( A ) and IsSplitAlgebroid( A ) );
end );

InstallMethod( RadicalOfLinearCategory,
        [ IsFpAlgebroidFromDataTables ],
  A -> PowerOfRadicalOfLinearCategory( A, 1 ) );

InstallMethod( PowerOfRadicalOfLinearCategoryOp,
        [ IsFpAlgebroidFromDataTables, IsInt ],
  function ( A, n )
    local powers;

    if n < 0 then
        Error( "the exponent must be nonnegative" );
    fi;
    if n = 0 then
        return Concatenation( List( BasesElements( A ), Concatenation ) );
    fi;
    if IsSplitBasicAlgebroid( A ) then
        powers := FP_LINEAR_CATEGORY_RADICAL_POWERS_OR_FAIL( A );
        return Concatenation( List( powers[Minimum( n, Length( powers ) )], Concatenation ) );
    fi;
    if FP_LINEAR_USE_GENERAL_RADICAL( A ) then
        powers := FP_LINEAR_GENERAL_RADICAL_POWERS( A );
        return Concatenation( List( powers[Minimum( n, Length( powers ) )], Concatenation ) );
    fi;
    if n = 1 then
        return FP_LINEAR_LIFT_RADICAL_LAYER( A, FP_LINEAR_PRIMITIVE_RADICAL( A ) );
    fi;
    powers := FP_LINEAR_PRIMITIVE_RADICAL_POWERS( A );
    if n >= Length( powers ) then
        return [];
    fi;
    return FP_LINEAR_LIFT_RADICAL_LAYER( A, powers[n] );
end );

# Keep the residue-normalized generators of split basic presentations.
# In particular, replacing x by x - 1 fixes the sign in the inverse functor.
BindGlobal( "FP_LINEAR_SPLIT_BASIC_REPRESENTATIVES",
  function ( cat, x, y )
    local powers, i, j;

    powers := FP_LINEAR_CATEGORY_RADICAL_POWERS_OR_FAIL( cat );
    if Length( powers ) = 1 then
        return [ ];
    fi;
    i := ObjectIndex( x );
    j := ObjectIndex( y );
    return FP_LINEAR_CATEGORY_COMPLEMENT( powers[2][i][j], powers[1][i][j] );
end );

AddDerivationToCAP( BasisOfIrreducibleMorphisms,
    "Choose representatives from the cached radical layers of a split basic presentation",
    [ [ BasisOfRadicalOfExternalHom, 1 ], [ BasisOfRadicalPowerOfExternalHom, 1 ] ],
  function ( cat, x, y )
    if not IsSplitBasicAlgebroid( cat ) then
        return FP_LINEAR_CATEGORY_COMPLEMENT( BasisOfRadicalPowerOfExternalHom( cat, x, y, 2 ),
            BasisOfRadicalOfExternalHom( cat, x, y ) );
    fi;
    return FP_LINEAR_SPLIT_BASIC_REPRESENTATIVES( cat, x, y );
end : CategoryFilter := IsFpAlgebroidFromDataTablesOverField );

InstallMethod( MinimalSetOfGeneratingMorphisms,
        [ IsFpAlgebroidFromDataTables ],
  function ( A )
    local objects, representatives;

    if not IsSplitBasicAlgebroid( A ) then
        Error( "minimal generators require a split basic algebroid" );
    fi;
    objects := SetOfObjects( A );
    # Retain path arithmetic over fields without a CAP radical algorithm.
    if CanCompute( A, "BasisOfIrreducibleMorphisms" ) then
        representatives := BasisOfIrreducibleMorphisms;
    else
        representatives := FP_LINEAR_SPLIT_BASIC_REPRESENTATIVES;
    fi;
    return Concatenation( List( objects, x ->
        Concatenation( List( objects, y -> representatives( A, x, y ) ) ) ) );
end );

BindGlobal( "FP_LINEAR_GABRIEL_EDGES",
  function ( A )
    local radical, indices, incoming, edges;

    radical := FP_LINEAR_PRIMITIVE_RADICAL( A );
    indices := [ 1 .. Length( radical ) ];
    incoming := List( indices, j -> Filtered( indices, h -> not IsEmpty( radical[h][j] ) ) );

    # Composition through one copy of each intermediate summand suffices.
    edges := function ( i, j )
        local square;

        if IsEmpty( radical[i][j] ) then
            return [];
        fi;
        square := FP_LINEAR_PRODUCT_COMPONENT( A, radical, radical, incoming, i, j );
        return ListWithIdenticalEntries( Length( radical[i][j] ) - Length( square ), [ i, j ] );
    end;
    return Concatenation( List( indices, i -> Concatenation( List( indices, j -> edges( i, j ) ) ) ) );
end );

BindGlobal( "FP_LINEAR_QUIVER_FROM_EDGES",
  function ( labels, arrows )
    local names;

    names := List( [ 1 .. Length( arrows ) ], function ( i )
        local name;

        name := Concatenation( "a", String( i ) );
        while name in labels do
            name := Concatenation( "a", name );
        od;
        return name;
    end );
    return FinQuiver( [ "Q", [ Length( labels ), labels ],
        [ Length( arrows ), List( arrows, pair -> pair[1] ), List( arrows, pair -> pair[2] ), names ] ] );
end );

InstallMethod( GabrielQuiver,
        [ IsFpAlgebroidFromDataTables ],
  function ( A )
    local labels, reps, arrows;

    if IsSplitBasicAlgebroid( A ) then
        labels := LabelsOfObjects( UnderlyingQuiver( A ) );
        arrows := List( MinimalSetOfGeneratingMorphisms( A ),
            f -> [ ObjectIndex( Source( f ) ), ObjectIndex( Target( f ) ) ] );
    else
        if not IsSplitAlgebroid( A ) then
            Error( "the Gabriel quiver requires a split algebroid" );
        fi;
        reps := FP_LINEAR_PRIMITIVE_CLASSES( A ).representatives;
        labels := List( [ 1 .. Length( reps ) ], i -> Concatenation( "X", String( i ) ) );
        arrows := FP_LINEAR_GABRIEL_EDGES( A );
    fi;
    return FP_LINEAR_QUIVER_FROM_EDGES( labels, arrows );
end );

# Rows of M are the new basis in old coordinates, so x_new = x_old M^-1.
BindGlobal( "FP_LINEAR_COORDINATES_IN_BASIS",
  function ( k, basis )
    local d, M, inverse;

    d := Length( basis );
    if d = 0 then
        return f -> [];
    fi;
    M := HomalgMatrix( List( basis, CoefficientsList ), d, d, k );
    inverse := EntriesOfHomalgMatrixAsListList( RightDivide( HomalgIdentityMatrix( d, k ), M ) );
    return function ( f )
        local x;

        x := CoefficientsList( f );
        return List( [ 1 .. d ], j -> Sum( [ 1 .. d ], i -> x[i] * inverse[i][j] ) );
    end;
end );

InstallMethod( MinimalPresentationOfAlgebroid,
        [ IsFpAlgebroidFromDataTables ],
  function ( A )
    local k, objs, q, arrows, indices, sources, targets, incoming, path_bases,
          paths, words, inverse, coordinates,
          post, pre, B, G;

    k := CommutativeSemiringOfLinearCategory( A );
    objs := SetOfObjects( A );
    arrows := MinimalSetOfGeneratingMorphisms( A );
    q := GabrielQuiver( A );
    indices := [ 1 .. Length( arrows ) ];
    sources := IndicesOfSources( q );
    targets := IndicesOfTargets( q );
    incoming := List( [ 1 .. Length( objs ) ], j -> Positions( targets, j ) );

    # Breadth-first traversal from each vertex. Extend only newly independent
    # paths, since every extension of a dependent path is already spanned.
    path_bases := List( [ 1 .. Length( objs ) ], function ( i )
        local row, frontier, extend, updated;

        row := List( [ 1 .. Length( objs ) ], function ( j )
            if i <> j then
                return [];
            fi;
            return FP_LINEAR_CATEGORY_EXTEND_PATH_BASIS( [],
                rec( morphism := IdentityMorphism( A, objs[i] ), word := [] ) );
        end );
        frontier := row;
        extend := h -> List( frontier[sources[h]], b ->
            rec( morphism := PreCompose( A, b.morphism, arrows[h] ),
                 word := Concatenation( b.word, [ h ] ) ) );
        while ForAny( frontier, l -> not IsEmpty( l ) ) do
            updated := List( [ 1 .. Length( objs ) ], j ->
                Iterated( Concatenation( [ row[j] ], Concatenation( List( incoming[j], extend ) ) ),
                          FP_LINEAR_CATEGORY_EXTEND_PATH_BASIS ) );
            frontier := ListN( row, updated, { old, new } -> new{[ Length( old ) + 1 .. Length( new ) ]} );
            row := updated;
        od;
        return row;
    end );
    paths := List( path_bases, row -> List( row, basis -> List( basis, b -> b.morphism ) ) );
    words := List( path_bases, row -> List( row, basis -> List( basis, b -> b.word ) ) );

    if List( paths, row -> List( row, Length ) ) <> HomomorphismStructureOnObjectsRanks( A ) then
        Error( "the chosen arrows do not generate the algebroid" );
    fi;

    inverse := List( paths, row -> List( row, basis -> FP_LINEAR_COORDINATES_IN_BASIS( k, basis ) ) );
    coordinates := f -> inverse[ObjectIndex( Source( f ) )][ObjectIndex( Target( f ) )]( f );
    post := List( paths, row -> List( indices, h ->
        List( row[sources[h]], f -> coordinates( PreCompose( A, f, arrows[h] ) ) ) ) );
    pre := List( [ 1 .. Length( objs ) ], j -> List( indices, h ->
        List( paths[targets[h]][j], f -> coordinates( PreCompose( A, arrows[h], f ) ) ) ) );
    B := AlgebroidFromDataTables( NTuple( 7, k, q, words, post, pre, true, fail ) );
    SetRealizationFunctorOfMinimalPresentation( B, CreateFunctor( B, objs, arrows, A ) );

    # Reuse the same change of basis as the composition tables.
    G := CapFunctor( "Inverse of the realization of the minimal presentation", A, B );
    AddObjectFunction( G, X -> SetOfObjects( B )[ObjectIndex( X )] );
    AddMorphismFunction( G, { s, f, t } -> MorphismConstructor( B, s, coordinates( f ), t ) );
    SetInverseOfRealizationFunctorOfMinimalPresentation( B, G );

    return B;
end );

# Compute the span of u*r*v meeting the input support. A row disjoint
# from the resulting connected component cannot affect any reduction.
# Nonempty arrow words determine both endpoints, so blocks never mix.
BindGlobal( "FP_LINEAR_RELATION_MULTIPLES",
  function ( words, relations, bound, truncate )
    local pending, seen, multiples, cursor, w, r, term, i, left, right, paths, keep, row;

    pending := Set( words );
    seen := ShallowCopy( pending );
    multiples := [];
    cursor := 1;
    while cursor <= Length( pending ) do
        w := pending[cursor];
        cursor := cursor + 1;
        for r in relations do
            for term in r[4] do
                if Length( term ) >= Length( w ) then
                    continue;
                fi;
                for i in [ 0 .. Length( w ) - Length( term ) ] do
                    if w{[ i + 1 .. i + Length( term ) ]} <> term then
                        continue;
                    fi;
                    left := w{[ 1 .. i ]};
                    right := w{[ i + Length( term ) + 1 .. Length( w ) ]};
                    paths := List( r[4], p -> Concatenation( left, p, right ) );
                    keep := PositionsProperty( paths, p -> Length( p ) <= bound );
                    if not truncate and Length( keep ) <> Length( paths ) then
                        continue;
                    fi;
                    row := [ r[3]{keep}, paths{keep} ];
                    # Visit each multiple at its first encountered term.
                    if not row in multiples then
                        Add( multiples, row );
                        Append( pending, Difference( row[2], seen ) );
                        UniteSet( seen, row[2] );
                    fi;
                od;
            od;
        od;
    od;
    return [ seen, multiples ];
end );

# Extend an echelon basis by the candidate rows, keeping the original
# relation tuples, including their coefficients and their path order.
BindGlobal( "FP_LINEAR_INDEPENDENT_RELATIONS",
  function ( k, span, candidates )
    local words, basis, extend, row, result, r;

    words := span[1];
    basis := [];
    extend := function ( coefficients, paths )
        local x, i, b, pivot, a;

        x := List( words, w -> Zero( k ) );
        for i in [ 1 .. Length( paths ) ] do
            pivot := PositionSorted( words, paths[i] );
            x[pivot] := x[pivot] + coefficients[i];
        od;
        for b in basis do
            a := x[b.pivot];
            if not IsZero( a ) then
                x := ListN( x, b.row, { c, d } -> c - a * d );
            fi;
        od;
        pivot := PositionProperty( x, c -> not IsZero( c ) );
        if pivot = fail then
            return false;
        fi;
        a := x[pivot]^-1;
        Add( basis, rec( pivot := pivot, row := List( x, c -> a * c ) ) );
        return true;
    end;
    for row in span[2] do
        extend( row[1], row[2] );
    od;
    result := [];
    for r in candidates do
        if extend( r[3], r[4] ) then
            Add( result, r );
        fi;
    od;
    return result;
end );

# Rows with different endpoints are independent. In the graded case
# different homogeneous degrees also belong to separate blocks.
InstallMethod( MinimalSetOfDefiningRelationsOfAlgebroid,
        [ IsFpAlgebroidFromDataTables and IsFpAlgebroidFromDataTablesOverField ],
  function ( A )
    local k, relations, weight, weights, degree, homogeneous, key, blocks, bound, select, selected, block, exact, paths;

    k := CommutativeSemiringOfLinearCategory( A );
    relations := Filtered( SetOfDefiningLinearRelationsOfLinearCategory( A ), r -> not IsEmpty( r[4] ) );
    if IsEmpty( relations ) then
        return [];
    fi;
    if ForAny( relations, r -> ForAny( r[4], w -> Length( w ) < 2 ) ) then
        Error( "expected relations in the square of the arrow ideal" );
    fi;
    weight := Length;
    if HasDegreesOfGeneratingMorphisms( A ) then
        weights := DegreesOfGeneratingMorphisms( A );
        if Length( weights ) <> Length( SetOfGeneratingMorphisms( A ) ) or not ForAll( weights, IsPosInt ) then
            Error( "expected one positive degree per generating morphism" );
        fi;
        weight := w -> Sum( w, i -> weights[i+1] );
    fi;
    degree := r -> Maximum( List( r[4], weight ) );
    StableSortBy( relations, degree );
    # Positive weights bound path length even for mixed-length homogeneous relations.
    bound := degree( Last( relations ) );
    homogeneous := ForAll( relations, r -> Length( Set( r[4], weight ) ) = 1 );
    if not homogeneous and HasDegreesOfGeneratingMorphisms( A ) then
        Error( "the defining relations must respect the supplied grading" );
    fi;
    if homogeneous then
        key := r -> [ r[1], r[2], degree( r ) ];
    else
        key := r -> [ r[1], r[2] ];
    fi;
    blocks := List( Set( relations, key ), b -> Filtered( relations, r -> key( r ) = b ) );
    select := function ( block )
        local words, span;

        words := Set( Concatenation( List( block, r -> r[4] ) ) );
        # Independence modulo the projection of JI+IJ to paths of length
        # at most bound implies independence in the ordinary quotient.
        span := FP_LINEAR_RELATION_MULTIPLES( words, relations, bound, true );
        return FP_LINEAR_INDEPENDENT_RELATIONS( k, span, block );
    end;
    selected := Concatenation( List( blocks, select ) );

    # In the graded case induction on degree proves generation.
    # Otherwise prove every original relation lies in the ordinary ideal,
    # retaining only whole multiples, never their truncated images.
    if not homogeneous and Length( selected ) < Length( relations ) then
        for block in blocks do
            if ForAll( block, r -> r in selected ) then
                continue;
            fi;
            paths := Set( Concatenation( List( block, r -> r[4] ) ) );
            exact := FP_LINEAR_RELATION_MULTIPLES( paths, selected,
                Maximum( 2 * bound, Length( SetOfObjects( A ) ) - 1 ), false );
            Append( exact[2], List( Filtered( block, r -> r in selected ), r -> [ r[3], r[4] ] ) );
            if not IsEmpty( FP_LINEAR_INDEPENDENT_RELATIONS( k, exact, block ) ) then
                Error( "could not certify generation of the ordinary path ideal by the selected lifts" );
            fi;
        od;
    fi;
    return selected;
end );

InstallMethod( GradedYonedaPresentation, [ IsTruncatedYonedaCategory, IsDenseList ],
  function ( Y, objects )
    local data, A, P, realize, lift, generators, degree, weights,
          path_degree, relations, degrees, d, inside, outside, linear;

    if IsEmpty( objects ) or not ForAll( objects, x ->
        IsCapCategoryObject( x ) and IsIdenticalObj( CapCategory( x ), Y ) ) then
        Error( "expected a nonempty list of objects of the given Yoneda category" );
    fi;
    if List( objects, x -> List( objects, y -> YonedaExtDimensions( x, y )[1] ) )
        <> IdentityMat( Length( objects ) ) then
        Error( "the degree-zero category must consist of pairwise orthogonal bricks with scalar endomorphisms" );
    fi;

    # The positive part is precisely the radical. The table construction
    # only replaces degree-zero basis vectors by identities, so choosing
    # a subsequence modulo the radical square preserves homogeneity.
    data := DataTablesOfLinearCategory( Y, objects );
    A := AlgebroidFromDataTables( data );
    P := MinimalPresentationOfAlgebroid( A );
    realize := RealizationFunctorOfMinimalPresentation( P );
    lift := f -> data[8].embedding_on_morphisms( objects[ObjectIndex( Source( f ) )],
        f, objects[ObjectIndex( Target( f ) )] );
    generators := List( SetOfGeneratingMorphisms( P ), a -> lift( ApplyFunctor( realize, a ) ) );
    degree := function ( f )
        local support;
        support := PositionsProperty( YonedaCoordinates( f ), row -> ForAny( row, c -> not IsZero( c ) ) );
        if Length( support ) <> 1 or support[1] = 1 then
            Error( "expected homogeneous generators of positive degree" );
        fi;
        return support[1] - 1;
    end;
    weights := List( generators, degree );
    SetDegreesOfGeneratingMorphisms( P, weights );
    # Basis paths are one-based, defining relations are zero-based.
    path_degree := w -> Sum( w, i -> weights[i] );
    SetDegreesOfBasesElements( P, List( DecompositionIndicesOfBasesElements( P ),
        row -> List( row, paths -> List( paths, path_degree ) ) ) );
    relations := MinimalSetOfDefiningRelationsOfAlgebroid( P );
    degrees := List( relations, r -> Sum( r[4][1], i -> weights[i+1] ) );
    d := YonedaTruncationDegree( Y );
    inside := PositionsProperty( degrees, n -> n <= d );
    outside := PositionsProperty( degrees, n -> n > d );
    linear := ForAll( weights, n -> n = 1 );
    return rec( presentation := P, bound := d, generators := generators,
        generator_degrees := weights, relations := relations{inside},
        relation_degrees := degrees{inside}, truncation_relations := relations{outside},
        truncation_degrees := degrees{outside}, generated_in_degree_one := linear,
        quadratic := linear and ForAll( degrees{inside}, n -> n = 2 ) );
end );
