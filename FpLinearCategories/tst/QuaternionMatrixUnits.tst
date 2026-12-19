# SPDX-License-Identifier: GPL-2.0-or-later
gap> LoadPackage( "FpLinearCategories", false );;
gap> START_TEST( "QuaternionMatrixUnits.tst" );

# M_2(H_Q) in its action on two copies of H_Q. Present a nilpotent
# matrix unit before the first nontrivial diagonal idempotent.
gap> k := HomalgFieldOfRationals( );;
gap> ii := [ [0,1,0,0], [-1,0,0,0], [0,0,0,-1], [0,0,1,0] ];;
gap> jj := [ [0,0,1,0], [0,0,0,1], [-1,0,0,0], [0,-1,0,0] ];;
gap> ii^2 = -IdentityMat(4) and jj^2 = ii^2 and ii*jj = -jj*ii;
true
gap> base := [ IdentityMat(2), [ [0,1], [0,0] ], [ [0,0], [1,0] ], [ [0,0], [0,1] ] ];;
gap> ms := List( Cartesian( base, [ IdentityMat(4), ii, jj, ii*jj ] ), p -> KroneckerProduct( p[1], p[2] ) );;
gap> hom := rec( basis := ms, pivot := 1 );;
gap> tables := FP_LINEAR_TABLES_FROM_BASES( k, [ [ hom ] ],
>     { i, f, g, j } -> SolutionMat( List( ms, Flat ), Flat( f*g ) ) );;
gap> A := AlgebroidFromDataTables( tables );;
gap> B := SimpleComponentsOfEndomorphismAlgebra( A.X1 )[1];;
gap> d := QuaternionMatrixUnitsOfSimpleComponent( B );;
gap> [ B.degree, d.schur_index, d.multiplicity, Dimension( d.corner ) ];
[ 4, 2, 2, 4 ]
gap> units := d.matrix_units;;
gap> units[1][1] + units[2][2] = B.central_idempotent and ForAll( Tuples( [1,2], 4 ),
>     t -> units[t[1]][t[2]]*units[t[3]][t[4]] = IdentityMat( 2 )[t[2]][t[3]]*units[t[1]][t[4]] );
true
gap> ForAll( B.images, a -> d.from_matrix( d.to_matrix( a ) ) = a );
true
gap> ForAll( Cartesian( B.images, B.images ), p ->
>     d.to_matrix( p[1]*p[2] ) = d.to_matrix( p[1] ) * d.to_matrix( p[2] ) );
true
gap> SchurIndexOfSimpleComponent( B );
2

# The same rational dimension and center also occur for M_4(Q).
gap> C := CategoryOfRows( k );;
gap> S := SimpleComponentsOfEndomorphismAlgebra( 4 / C )[1];;
gap> [ S.degree, SchurIndexOfSimpleComponent( S ), QuaternionMatrixUnitsOfSimpleComponent( S ) ];
[ 4, 1, fail ]
gap> STOP_TEST( "QuaternionMatrixUnits.tst", 1 );
