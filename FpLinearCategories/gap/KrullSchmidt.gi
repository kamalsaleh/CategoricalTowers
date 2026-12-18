# SPDX-License-Identifier: GPL-2.0-or-later

# A primary decomposition of a multiplication matrix gives an idempotent
# in the algebra itself via Bezout, even in the presence of a radical.
BindGlobal( "FP_LINEAR_PRIMARY_PROJECTOR",
  function ( F, m )
    local factors, a, b;

    factors := Collected( Factors( PolynomialRing( F ), MinimalPolynomial( F, m ) ) );
    if Length( factors ) = 1 then
        return fail;
    fi;
    a := factors[1][1]^factors[1][2];
    b := Product( factors{[ 2 .. Length( factors ) ]}, pair -> pair[1]^pair[2] );
    return Value( a * GcdRepresentation( a, b )[1], m );
end );

BindGlobal( "FP_LINEAR_FIND_PROJECTOR",
  function ( F, matrices )
    local m, p, test, d, pair, height, values, coefficients;

    d := Length( matrices );
    if d = 1 then
        return fail;
    fi;
    for m in matrices do
        if not IsZero( m ) and not IsOne( m ) and m*m = m then
            return m;
        fi;
    od;
    for m in matrices do
        p := FP_LINEAR_PRIMARY_PROJECTOR( F, m );
        if p <> fail then
            return p;
        fi;
    od;
    test := FP_LINEAR_IS_LOCAL_MATRIX_ALGEBRA( matrices, F );
    if test = true then
        return fail;
    fi;

    # Nonlocal finite-dimensional algebras contain a nontrivial idempotent.
    # Over Q an integer multiple suffices. Try sparse combinations first.
    for pair in IteratorOfCombinations( [ 1 .. d ], 2 ) do
        p := FP_LINEAR_PRIMARY_PROJECTOR( F, matrices[pair[1]] + matrices[pair[2]] );
        if p <> fail then
            return p;
        fi;
    od;
    if test = fail then
        Error( "no splitting element found and locality of the rational corner is undecided" );
    fi;
    height := 1;
    while true do
        if IsFinite( F ) then
            values := AsList( F );
        else
            values := [ -height .. height ];
        fi;
        for coefficients in IteratorOfCartesianProduct( ListWithIdenticalEntries( d, values ) ) do
            if IsFinite( F ) or Maximum( List( coefficients, AbsInt ) ) = height then
                p := FP_LINEAR_PRIMARY_PROJECTOR( F, Sum( [ 1 .. d ], i -> coefficients[i] * matrices[i] ) );
                if p <> fail then
                    return p;
                fi;
            fi;
        od;
        if IsFinite( F ) then
            Error( "no projector found in a nonlocal finite algebra" );
        fi;
        height := height + 1;
    od;
end );

InstallMethod( PrimitiveIdempotentsOfObject,
        [ IsCapCategory, IsCapCategoryObject ],
  function ( A, X )
    local k, F, coordinates, combine, basis, pending, result, e, rows, corner, matrices, p, f;

    k := CommutativeSemiringOfLinearCategory( A );
    if not IsHomalgInternalRingRep( k ) or not IsFieldForHomalg( k ) or
       not ( IsFinite( k!.ring ) or IsIdenticalObj( k!.ring, Rationals ) ) then
        Error( "primitive idempotents require an internal finite field or the rationals" );
    fi;
    F := k!.ring;
    coordinates := f -> CoefficientsOfMorphism( A, f );
    basis := BasisOfExternalHom( A, X, X );
    if IsEmpty( basis ) then
        return [];
    fi;
    combine := row -> LinearCombinationOfMorphisms( A, X, row, basis, X );
    pending := [ IdentityMorphism( A, X ) ];
    result := [];
    while not IsEmpty( pending ) do
        e := Remove( pending );
        corner := FP_LINEAR_CORNER_REPRESENTATION( A, e, basis, coordinates, combine );
        rows := corner.rows;
        matrices := corner.matrices;
        p := FP_LINEAR_FIND_PROJECTOR( F, matrices );
        if p = fail then
            Add( result, e );
        else
            f := combine( SolutionMat( rows, coordinates( e ) ) * p * rows );
            Add( pending, e - f );
            Add( pending, f );
        fi;
    od;
    return result;
end );

InstallMethod( KrullSchmidtDecomposition,
        [ IsCapCategory, IsCapCategoryObject ],
  function ( C, M )
    local es, splittings;

    es := PrimitiveIdempotentsOfObject( M );
    splittings := List( es, SplittingOfIdempotent );
    return rec( idempotents := es, summands := List( splittings, s -> s.summand ),
                embeddings := List( splittings, s -> s.inclusion ),
                projections := List( splittings, s -> s.projection ) );
end );

InstallMethod( IndecomposableSummands, [ IsCapCategory, IsCapCategoryObject ],
  function ( C, M )
    return KrullSchmidtDecomposition( M ).summands;
end );

InstallMethod( IsIndecomposable, [ IsCapCategory, IsCapCategoryObject ],
  function ( C, M )
    return Length( IndecomposableSummands( M ) ) = 1;
end );

InstallMethod( PrimitiveIdempotentsOfObject, [ IsCapCategoryObject ],
    M -> PrimitiveIdempotentsOfObject( CapCategory( M ), M ) );

InstallMethod( KrullSchmidtDecomposition, [ IsCapCategoryObject ],
    M -> KrullSchmidtDecomposition( CapCategory( M ), M ) );

InstallMethod( IndecomposableSummands, [ IsCapCategoryObject ],
    M -> IndecomposableSummands( CapCategory( M ), M ) );

InstallMethod( IsIndecomposable, [ IsCapCategoryObject ],
    M -> IsIndecomposable( CapCategory( M ), M ) );
