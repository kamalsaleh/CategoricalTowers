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
