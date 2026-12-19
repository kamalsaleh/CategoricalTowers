# SPDX-License-Identifier: GPL-2.0-or-later
gap> LoadPackage( "FpLinearCategories", false );;
gap> START_TEST( "AutomaticSplitLifting.tst" );

# The sparse projector search misses this basis of M_3(Q).
# The sum of the nine basis elements generates a minimal right ideal.
gap> k := HomalgFieldOfRationals( );;
gap> ms := [ [[1, 0, 0], [0, 1, 0], [0, 0, 1]],
>     [[-14, -25, 49], [-36, 18, -36], [-8, 46, 20]],
>     [[-13, 36, 31], [-14, 37, -7], [11, -43, 20]],
>     [[20, -32, -31], [-45, -14, -28], [12, 44, 25]],
>     [[-19, -29, -27], [-32, 17, -23], [49, -32, 50]],
>     [[30, 38, 4], [-49, 41, -25], [17, -8, 27]],
>     [[-19, 50, 32], [41, -15, 26], [-21, -18, 2]],
>     [[-3, 20, -26], [11, 36, 39], [-7, -27, 46]],
>     [[18, -58, -32], [124, -121, 54], [-53, 38, -191]] ];;
gap> Sum( ms ) = DiagonalMat( [ 1, 0, 0 ] );
true
gap> coords := List( ms, Flat )^-1;;
gap> hom := rec( basis := ms, pivot := 1 );;
gap> tables := FP_LINEAR_TABLES_FROM_BASES( k, [ [ hom ] ],
>     { i, f, g, j } -> Flat( f*g ) * coords );;
gap> A := AlgebroidFromDataTables( tables );;
gap> IsPrimitiveIdempotentMorphismOrFail( IdentityMorphism( A.X1 ) );
false
gap> es := PrimitiveIdempotentsOfIdentityOrFail( A.X1 );;
gap> List( es, e -> RankMat( Sum( ListN( CoefficientsList( e ), ms, { c, m } -> c*m ) ) ) );
[ 1, 1, 1 ]
gap> IsCompleteFamilyOfPrimitiveOrthogonalIdempotentsOrFail( A.X1, es );
true
gap> IsBasicAlgebroid( A );
false
gap> IsLocalEndomorphismRingOrFail( A.X1 );
false
gap> IsPrimitiveIdempotentMorphismOrFail( NontrivialIdempotentOfObjectOrFail( A.X1 ) );
true

# Lift in the presence of a nonzero radical, without supplying blocks.
gap> m := [ [0,1,0], [0,0,1], [0,0,1] ];;
gap> B := AlgebroidFromDataTables( [ k, "q(u)[t:u->u]", [ [ [ [], [1], [1,1] ] ] ], [ [m] ], [ [m] ], true, fail ] );;
gap> es := FP_LINEAR_WEDDERBURN_PROJECTORS_OR_FAIL( B, B.u );;
gap> Length( es ) = 2 and IsCompleteFamilyOfPrimitiveOrthogonalIdempotentsOrFail( B.u, es );
true
gap> STOP_TEST( "AutomaticSplitLifting.tst", 1 );
