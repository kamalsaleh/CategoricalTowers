# SPDX-License-Identifier: GPL-2.0-or-later

InstallMethod( SemisimpleQuotientOfEndomorphismAlgebra, [ IsCapCategory, IsCapCategoryObject ],
  function ( C, X )
    local basis, matrices, A, J, pi;

    if not IsIdenticalObj( FP_LINEAR_ENDOMORPHISM_FIELD( C ), Rationals ) then
        Error( "the endomorphism quotient method requires rational coefficients" );
    fi;
    basis := BasisOfExternalHom( C, X, X );
    matrices := FP_LINEAR_RIGHT_MULTIPLICATION_MATRICES( C, basis );
    if IsEmpty( basis ) then
        # Represent the zero ring by the zero subalgebra of M_1(Q).
        A := Algebra( Rationals, [ [ [ 0 ] ] ] );
        J := A;
    else
        A := AlgebraWithOne( Rationals, matrices, "basis" );
        J := RadicalOfAlgebra( A );
    fi;
    pi := NaturalHomomorphismByIdeal( A, J );
    return rec( algebra := A, radical := J, projection := pi, quotient := ImagesSource( pi ),
                matrices := matrices, images := List( matrices, m -> Image( pi, m ) ) );
end );

InstallMethod( SemisimpleQuotientOfEndomorphismAlgebra, [ IsCapCategoryObject ],
    X -> SemisimpleQuotientOfEndomorphismAlgebra( CapCategory( X ), X ) );

BindGlobal( "FP_LINEAR_SIMPLE_COMPONENTS",
  function ( q )
    local component;

    if IsEmpty( q.images ) then
        return [];
    fi;
    component := function ( z )
        local B, K;

        B := Ideal( q.quotient, [ z ] );
        K := Centre( B );
        return rec( algebra := B, central_idempotent := z, center := K,
                    degree := RootInt( Dimension( B ) / Dimension( K ) ),
                    images := List( q.images, a -> z*a ) );
    end;
    return List( CentralIdempotentsOfAlgebra( q.quotient ), component );
end );

InstallMethod( SimpleComponentsOfEndomorphismAlgebra, [ IsCapCategory, IsCapCategoryObject ],
    { C, X } -> FP_LINEAR_SIMPLE_COMPONENTS( SemisimpleQuotientOfEndomorphismAlgebra( C, X ) ) );

InstallMethod( SimpleComponentsOfEndomorphismAlgebra, [ IsCapCategoryObject ],
    X -> SimpleComponentsOfEndomorphismAlgebra( CapCategory( X ), X ) );

# In a central simple algebra B of dimension n^2, a right ideal of
# dimension n affords a faithful action onto the full matrix algebra.
# Rows are multiplied on the right, in CAP precomposition order.
BindGlobal( "FP_LINEAR_SPLIT_BLOCK",
  function ( component )
    local n, images, basis, action, x, block, pair;

    n := component.degree;
    if Dimension( component.center ) <> 1 then
        return fail;
    fi;
    images := component.images;
    basis := BasisVectors( Basis( component.algebra ) );
    action := function ( x )
        local ideal, w, rows, matrices;

        if IsZero( x ) then
            return fail;
        fi;
        ideal := VectorSpace( Rationals, List( basis, b -> x*b ) );
        if Dimension( ideal ) <> n then
            return fail;
        fi;
        w := Basis( ideal );
        rows := BasisVectors( w );
        matrices := List( images, a -> List( rows, b -> Coefficients( w, b*a ) ) );
        if RankMat( List( matrices, Flat ) ) <> n^2 then
            return fail;
        fi;
        return matrices;
    end;
    for x in Concatenation( [ Sum( images ) ], images ) do
        block := action( x );
        if block <> fail then
            return block;
        fi;
    od;
    for pair in IteratorOfCombinations( [ 1 .. Length( images ) ], 2 ) do
        for x in [ images[pair[1]] + images[pair[2]], images[pair[1]] - images[pair[2]] ] do
            block := action( x );
            if block <> fail then
                return block;
            fi;
        od;
    od;
    return fail;
end );

InstallMethod( SplitMatrixBlocksOfEndomorphismAlgebra, [ IsCapCategory, IsCapCategoryObject ],
  function ( C, X )
    local blocks, component, block;

    blocks := [];
    for component in SimpleComponentsOfEndomorphismAlgebra( C, X ) do
        block := FP_LINEAR_SPLIT_BLOCK( component );
        if block = fail then
            return fail;
        fi;
        Add( blocks, block );
    od;
    return blocks;
end );

InstallMethod( SplitMatrixBlocksOfEndomorphismAlgebra, [ IsCapCategoryObject ],
    X -> SplitMatrixBlocksOfEndomorphismAlgebra( CapCategory( X ), X ) );

# A principal right ideal xB has a generator e = xy with xyx = x.
# For degree 2r the required right ideal has rational dimension 4r.
BindGlobal( "FP_LINEAR_QUATERNION_CORNER",
  function ( component )
    local B, bs, coords, r, x, products, rows, y, e, D;

    B := component.algebra;
    bs := BasisVectors( Basis( B ) );
    coords := a -> Coefficients( Basis( B ), a );
    r := component.degree / 2;
    for x in Concatenation( component.images, [ Sum( component.images ) ] ) do
        if IsZero( x ) then
            continue;
        fi;
        products := List( bs, b -> x*b );
        if RankMat( List( products, coords ) ) <> 4*r then
            continue;
        fi;
        rows := List( products, a -> coords( a*x ) );
        y := SolutionMat( rows, coords( x ) );
        e := Sum( ListN( y, products, { c, a } -> c*a ) );
        D := Algebra( Rationals, List( bs, b -> e*b*e ) );
        if Dimension( D ) = 4 and FP_LINEAR_IS_RATIONAL_QUATERNION_DIVISION_ALGEBRA( D, e ) then
            return rec( corner := D, unit := e );
        fi;
        # A split corner already excludes index two.
        return fail;
    od;
    return fail;
end );

InstallMethod( QuaternionMatrixUnitsOfSimpleComponent, [ IsRecord ],
  function ( component )
    local data, e, bs, coords, columns, rows, f, u, v, candidates, coefficients, units;

    if Dimension( component.center ) <> 1 or not IsEvenInt( component.degree ) then
        return fail;
    fi;
    data := FP_LINEAR_QUATERNION_CORNER( component );
    if data = fail then
        return fail;
    fi;
    e := data.unit;
    bs := BasisVectors( Basis( component.algebra ) );
    coords := a -> Coefficients( Basis( component.algebra ), a );
    columns := [ e ];
    rows := [ e ];
    f := component.central_idempotent - e;
    # A nonzero u in fBe admits a left inverse v in eBf since eBe
    # is division. Subtract uv to keep the new pair orthogonal.
    while not IsZero( f ) do
        u := First( List( bs, b -> f*b*e ), a -> not IsZero( a ) );
        candidates := List( bs, b -> e*b*f );
        coefficients := SolutionMat( List( candidates, a -> coords( a*u ) ), coords( e ) );
        v := Sum( ListN( coefficients, candidates, { c, a } -> c*a ) );
        Add( columns, u );
        Add( rows, v );
        f := f - u*v;
    od;
    units := List( columns, a -> List( rows, b -> a*b ) );
    return rec( corner := data.corner, matrix_units := units,
                schur_index := 2, multiplicity := Length( columns ),
                to_matrix := a -> List( rows, v -> List( columns, u -> v*a*u ) ),
                from_matrix := M -> Sum( ListN( columns, M,
                    { u, row } -> u * Sum( ListN( row, rows, { a, v } -> a*v ) ) ) ) );
end );

InstallMethod( RegularTraceFormOfSimpleComponent, [ IsRecord ],
  function ( component )
    local basis, traces;

    basis := Basis( component.algebra );
    # Compute the regular trace functional once on the basis.
    traces := List( basis, x -> Sum( [ 1 .. Length( basis ) ],
        i -> Coefficients( basis, x * basis[i] )[i] ) );
    return List( basis, x -> List( basis, y -> Coefficients( basis, x*y ) * traces ) );
end );

InstallMethod( SignatureOfRegularTraceForm, [ IsRecord ],
  function ( component )
    local gram, coeffs, positive;

    gram := RegularTraceFormOfSimpleComponent( component );
    # All roots are real by symmetry, so Descartes' rule is exact.
    # The regular trace pairing of a simple rational algebra is nonsingular.
    coeffs := Filtered( CoefficientsOfUnivariatePolynomial( CharacteristicPolynomial( Rationals, Rationals, gram ) ),
                        c -> c <> 0 );
    positive := Number( [ 2 .. Length( coeffs ) ], i -> coeffs[i-1] * coeffs[i] < 0 );
    return [ positive, Length( gram ) - positive ];
end );

# At each real place the signature difference is 2 for M_2(R)
# and -2 for H. Complex places contribute zero. The center's
# signature difference counts real places, so the deficit is 4 per H.
InstallGlobalFunction( FP_LINEAR_REAL_QUATERNION_RAMIFICATION,
  function ( component )
    local center, algebra;

    if component.degree <> 2 then
        return false;
    fi;
    center := SignatureOfRegularTraceForm( rec( algebra := component.center ) );
    if center[1] = center[2] then
        return false;
    fi;
    algebra := SignatureOfRegularTraceForm( component );
    return algebra[1] - algebra[2] < 2 * ( center[1] - center[2] );
end );

InstallMethod( SchurIndexOfSimpleComponent, [ IsRecord ],
  function ( component )
    local basis, matrices, index;
    if component.degree = 1 then
        return 1;
    elif IsIdenticalObj( LeftActingDomain( component.algebra ), Rationals ) and FP_LINEAR_HAVE_HECKE() then
        basis := Basis( component.algebra );
        matrices := List( basis, b -> List( basis, c -> Coefficients( basis, c*b ) ) );
        index := Int( FP_LINEAR_HECKE_REQUEST( "index", matrices ) );
        if index = fail or index < 1 or component.degree mod index <> 0 then
            Error( "invalid Schur index from Hecke" );
        fi;
        return index;
    elif component.degree = 2 and Dimension( component.center ) = 1 then
        if FP_LINEAR_IS_RATIONAL_QUATERNION_DIVISION_ALGEBRA(
                component.algebra, component.central_idempotent ) then
            return 2;
        fi;
        return 1;
    elif FP_LINEAR_REAL_QUATERNION_RAMIFICATION( component ) then
        return 2;
    elif Dimension( component.center ) = 1 then
        if IsEvenInt( component.degree ) and FP_LINEAR_QUATERNION_CORNER( component ) <> fail then
            return 2;
        elif FP_LINEAR_SPLIT_BLOCK( component ) <> fail then
            return 1;
        fi;
    fi;
    return fail;
end );

BindGlobal( "FP_LINEAR_COMPONENT_DIAGONAL",
  function ( component )
    local data, block, n, images, units;

    if component.degree = 1 or ( component.degree = 2 and SchurIndexOfSimpleComponent( component ) = 2 ) then
        return [ component.central_idempotent ];
    fi;
    data := QuaternionMatrixUnitsOfSimpleComponent( component );
    if data <> fail then
        return List( [ 1 .. data.multiplicity ], i -> data.matrix_units[i][i] );
    fi;
    block := FP_LINEAR_SPLIT_BLOCK( component );
    if block = fail then
        return fail;
    fi;
    n := component.degree;
    images := List( block, Flat );
    units := IdentityMat( n^2 );
    return List( [ 1 .. n ], i -> Sum( ListN( SolutionMat( images, units[( i - 1 ) * n + i] ),
        component.images, { c, a } -> c*a ) ) );
end );

InstallGlobalFunction( FP_LINEAR_WEDDERBURN_PROJECTORS_OR_FAIL,
  function ( C, X )
    local q, diagonal, component, ids, lifts, es;

    q := SemisimpleQuotientOfEndomorphismAlgebra( C, X );
    if IsEmpty( q.images ) then
        return [];
    fi;
    diagonal := [];
    for component in FP_LINEAR_SIMPLE_COMPONENTS( q ) do
        ids := FP_LINEAR_COMPONENT_DIAGONAL( component );
        if ids = fail then
            return fail;
        fi;
        Append( diagonal, ids );
    od;
    lifts := List( diagonal, e -> PreImagesRepresentative( q.projection, e ) );
    es := FP_LINEAR_LIFT_PROJECTORS( C, X, BasisOfExternalHom( C, X, X ), lifts );
    if IsCompleteFamilyOfPrimitiveOrthogonalIdempotentsOrFail( C, X, es ) <> true then
        return fail;
    fi;
    return es;
end );
