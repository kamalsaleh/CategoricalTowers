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

# Retain the path-based computation over fields outside CAP's scalar algorithms.
BindGlobal( "FP_LINEAR_RADICAL_LAYER",
  function ( A, x, y, n )
    local block, candidates;

    block := r -> Filtered( PowerOfRadicalOfLinearCategory( A, r ),
        f -> IsEqualForObjects( A, Source( f ), x ) and IsEqualForObjects( A, Range( f ), y ) );
    candidates := block( n );
    if n = 0 and IsEqualForObjects( A, x, y ) and not IsEmpty( candidates ) then
        candidates := Concatenation( [ IdentityMorphism( A, x ) ], candidates );
    fi;
    return FP_LINEAR_CATEGORY_COMPLEMENT( block( n + 1 ), candidates );
end );

InstallMethod( FP_LINEAR_RADICAL_FILTRATION,
        [ IsFpAlgebroidFromDataTables ],
  function ( A )
    local k, objects, adapted, component;

    k := CommutativeSemiringOfLinearCategory( A );
    objects := SetOfObjects( A );
    adapted := CanCompute( A, "RadicalLayersOfExternalHom" ) and
        CAP_INTERNAL_RADICAL_FIELD( A ) <> fail;
    component := function ( x, y )
        local layers, entries, basis, pivot, convert;

        if adapted then
            layers := RadicalLayersOfExternalHom( A, x, y );
            basis := Concatenation( layers );
            convert := CAP_INTERNAL_RADICAL_BASIS_CONVERTER( A, basis );
        else
            layers := List( [ 0 .. LoewyLength( A ) - 1 ], n -> FP_LINEAR_RADICAL_LAYER( A, x, y, n ) );
            basis := Concatenation( layers );
            convert := FP_LINEAR_COORDINATES_IN_BASIS( k, basis );
        fi;
        entries := Concatenation( List( [ 1 .. Length( layers ) ], i ->
            List( layers[i], f -> rec( lift := f, degree := i - 1 ) ) ) );
        pivot := fail;
        if IsEqualForObjects( A, x, y ) and not IsEmpty( basis ) then
            pivot := PositionProperty( basis, f -> IsCongruentForMorphisms( A, f, IdentityMorphism( A, x ) ) );
        fi;
        return rec( basis := entries, pivot := pivot, convert := convert );
    end;
    return List( objects, x -> List( objects, y -> component( x, y ) ) );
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
