# SPDX-License-Identifier: GPL-2.0-or-later

InstallMethod( LoewyLength,
        [ IsFpAlgebroidFromDataTables ],
  function ( A )
    # Each table of positive powers includes its first zero layer.
    if IsEmpty( PowerOfRadicalOfLinearCategory( A, 0 ) ) then
        return 0;
    fi;
    if IsSplitBasicAlgebroid( A ) then
        return Length( FP_LINEAR_CATEGORY_RADICAL_POWERS_OR_FAIL( A ) );
    fi;
    if FP_LINEAR_USE_GENERAL_RADICAL( A ) then
        return Length( FP_LINEAR_GENERAL_RADICAL_POWERS( A ) );
    fi;
    return Length( FP_LINEAR_PRIMITIVE_RADICAL_POWERS( A ) );
end );

# Choose lifts of bases of J^n/J^(n+1) independently in each Hom.
# Put the identity first so that the empty word always represents it.
InstallMethod( FP_LINEAR_RADICAL_FILTRATION,
        [ IsFpAlgebroidFromDataTables ],
  function ( A )
    local k, objects, indices, length, layers, component;

    k := CommutativeSemiringOfLinearCategory( A );
    objects := SetOfObjects( A );
    indices := [ 1 .. Length( objects ) ];
    length := LoewyLength( A );
    layers := List( [ 0 .. length ], n -> PowerOfRadicalOfLinearCategory( A, n ) );
    component := function ( i, j, row )
        local blocks, pivot, entries, basis, convert;

        blocks := List( row, block -> Filtered( block, f -> ObjectIndex( Range( f ) ) = j ) );
        pivot := fail;
        if i = j and not IsEmpty( blocks[1] ) then
            pivot := 1;
        fi;
        entries := Concatenation( List( [ 1 .. length ], function ( r )
            local candidates, lifts;

            candidates := blocks[r];
            if r = 1 and pivot = 1 then
                candidates := Concatenation( [ IdentityMorphism( A, objects[i] ) ], candidates );
            fi;
            lifts := FP_LINEAR_CATEGORY_COMPLEMENT( blocks[r+1], candidates );
            return List( lifts, f -> rec( lift := f, degree := r - 1 ) );
        end ) );
        basis := List( entries, b -> b.lift );
        convert := FP_LINEAR_COORDINATES_IN_BASIS( k, basis );
        return rec( basis := entries, pivot := pivot, convert := convert );
    end;
    return List( indices, function ( i )
        local row;

        row := List( layers, layer -> Filtered( layer, f -> ObjectIndex( Source( f ) ) = i ) );
        return List( indices, j -> component( i, j, row ) );
    end );
end );

# The same lifts give the quotient and the graded algebra. In the quotient
# use only degree zero. In the graded product discard all higher terms.
BindGlobal( "FP_LINEAR_FROM_RADICAL_FILTRATION",
  function ( A, graded )
    local k, homs, product, tables;

    k := CommutativeSemiringOfLinearCategory( A );
    homs := FP_LINEAR_RADICAL_FILTRATION( A );
    if not graded then
        homs := List( homs, row -> List( row, h -> rec(
            basis := Filtered( h.basis, b -> b.degree = 0 ), pivot := h.pivot, convert := h.convert ) ) );
    fi;
    product := function ( i, f, g, j )
        local h, degree, x;

        h := homs[i][j];
        degree := f.degree + g.degree;
        if not ForAny( h.basis, b -> b.degree = degree ) then
            return ListWithIdenticalEntries( Length( h.basis ), Zero( k ) );
        fi;
        x := h.convert( PreCompose( A, f.lift, g.lift ) );
        return List( [ 1 .. Length( h.basis ) ], function ( r )
            if h.basis[r].degree = degree then
                return x[r];
            fi;
            return Zero( k );
        end );
    end;
    tables := FP_LINEAR_TABLES_FROM_BASES( k, homs, product );
    return AlgebroidFromDataTables( tables );
end );

InstallMethod( SemisimpleQuotient,
        [ IsFpAlgebroidFromDataTables ],
  A -> FP_LINEAR_FROM_RADICAL_FILTRATION( A, false ) );

InstallMethod( ProjectionOntoSemisimpleQuotient,
        [ IsFpAlgebroidFromDataTables ],
  function ( A )
    local Q, F, homs, ranks;

    Q := SemisimpleQuotient( A );
    F := CapFunctor( "Projection onto the semisimple quotient", A, Q );
    homs := FP_LINEAR_RADICAL_FILTRATION( A );
    ranks := HomomorphismStructureOnObjectsRanks( Q );
    AddObjectFunction( F, X -> SetOfObjects( Q )[ObjectIndex( X )] );
    AddMorphismFunction( F, function ( s, f, t )
        local i, j, x;

        i := ObjectIndex( s );
        j := ObjectIndex( t );
        x := homs[i][j].convert( f );
        return MorphismConstructor( Q, s, x{[ 1 .. ranks[i][j] ]}, t );
    end );
    return F;
end );

InstallMethod( AssociatedGradedAlgebroid,
        [ IsFpAlgebroidFromDataTables ],
  function ( A )
    local G, homs;

    G := FP_LINEAR_FROM_RADICAL_FILTRATION( A, true );
    homs := FP_LINEAR_RADICAL_FILTRATION( A );
    SetDegreesOfBasesElements( G, List( homs, row -> List( row, h -> List( h.basis, b -> b.degree ) ) ) );
    return G;
end );
