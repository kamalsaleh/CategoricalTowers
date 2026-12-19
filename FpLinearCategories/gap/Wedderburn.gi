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

InstallMethod( SimpleComponentsOfEndomorphismAlgebra, [ IsCapCategory, IsCapCategoryObject ],
  function ( C, X )
    local q, component;

    q := SemisimpleQuotientOfEndomorphismAlgebra( C, X );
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

InstallMethod( PrimitiveIdempotentsFromSplitQuotient, [ IsCapCategory, IsCapCategoryObject ],
  function ( C, X )
    local blocks, es;

    blocks := SplitMatrixBlocksOfEndomorphismAlgebra( C, X );
    if blocks = fail then
        return fail;
    fi;
    es := PrimitiveIdempotentsFromSplitQuotient( C, X, blocks );
    if es = fail or VerifyPrimitiveIdempotents( C, X, es ) <> true then
        return fail;
    fi;
    return es;
end );

InstallMethod( PrimitiveIdempotentsFromSplitQuotient, [ IsCapCategoryObject ],
    X -> PrimitiveIdempotentsFromSplitQuotient( CapCategory( X ), X ) );

InstallMethod( SchurIndexOfSimpleComponent, [ IsRecord ],
  function ( component )
    if component.degree = 1 then
        return 1;
    elif component.degree = 2 and Dimension( component.center ) = 1 then
        if FP_LINEAR_IS_RATIONAL_QUATERNION_DIVISION_ALGEBRA(
                component.algebra, component.central_idempotent ) then
            return 2;
        fi;
        return 1;
    fi;
    return fail;
end );
