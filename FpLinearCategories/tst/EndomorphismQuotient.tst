# SPDX-License-Identifier: GPL-2.0-or-later
gap> LoadPackage( "FpLinearCategories", false );;
gap> START_TEST( "EndomorphismQuotient.tst" );

# The projection identifies t and t^2 in Q[t]/(t^3-t^2).
gap> k := HomalgFieldOfRationals( );;
gap> m := [ [0,1,0], [0,0,1], [0,0,1] ];;
gap> A := AlgebroidFromDataTables( [ k, "q(u)[t:u->u]", [ [ [ [], [1], [1,1] ] ] ], [ [m] ], [ [m] ], true, fail ] );;
gap> q := SemisimpleQuotientOfEndomorphismAlgebra( A.u );;
gap> List( [ q.algebra, q.radical, q.quotient ], Dimension );
[ 3, 1, 2 ]
gap> q.matrices[2] <> q.matrices[3] and q.images[2] = q.images[3];
true
gap> ForAll( Cartesian( [1..3], [1..3] ), ij -> Image( q.projection,
>     q.matrices[ij[1]] * q.matrices[ij[2]] ) = q.images[ij[1]] * q.images[ij[2]] );
true
gap> C := CategoryOfRows( k );;
gap> q := SemisimpleQuotientOfEndomorphismAlgebra( C, 0 / C );;
gap> [ Dimension( q.quotient ), q.images ];
[ 0, [  ] ]
gap> STOP_TEST( "EndomorphismQuotient.tst", 1 );
