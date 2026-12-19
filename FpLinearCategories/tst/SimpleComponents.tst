# SPDX-License-Identifier: GPL-2.0-or-later
gap> LoadPackage( "FpLinearCategories", false );;
gap> START_TEST( "SimpleComponents.tst" );

# Upper triangular matrices have one central block before quotienting,
# but the two diagonal characters separate after killing the radical.
gap> k := HomalgFieldOfRationals( );;
gap> ms := [ IdentityMat( 2 ), [ [1,0], [0,0] ], [ [0,1], [0,0] ] ];;
gap> hom := rec( basis := ms, pivot := 1 );;
gap> tables := FP_LINEAR_TABLES_FROM_BASES( k, [ [ hom ] ],
>     { i, f, g, j } -> SolutionMat( List( ms, Flat ), Flat( f*g ) ) );;
gap> A := AlgebroidFromDataTables( tables );;
gap> parts := SimpleComponentsOfEndomorphismAlgebra( A.X1 );;
gap> ids := List( parts, b -> b.central_idempotent );;
gap> Length( ids ) = 2 and Sum( ids ) = One( ids[1] ) and IsZero( ids[1]*ids[2] );
true
gap> SortedList( List( parts, b -> List( b.images, IsZero ) ) );
[ [ false, true, true ], [ false, false, true ] ]

# A quadratic field has degree one over its center.
gap> m := [ [0,1], [-1,0] ];;
gap> B := AlgebroidFromDataTables( [ k, "q(u)[t:u->u]", [ [ [ [], [1] ] ] ], [ [m] ], [ [m] ], false, fail ] );;
gap> List( SimpleComponentsOfEndomorphismAlgebra( B, B.u ),
>     b -> [ Dimension( b.algebra ), Dimension( b.center ), b.degree ] );
[ [ 2, 2, 1 ] ]
gap> STOP_TEST( "SimpleComponents.tst", 1 );
