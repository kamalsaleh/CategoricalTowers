# SPDX-License-Identifier: GPL-2.0-or-later
gap> LoadPackage( "FpLinearCategories", false );;
gap> START_TEST( "SplitQuotient.tst" );

# Q[t]/(t^3-t^2) has two simple factors and radical (t-t^2).
# The linear lift t of the second diagonal unit is not idempotent.
gap> IsBoundGlobal( "PrimitiveIdempotentsFromSplitQuotient" );
false
gap> k := HomalgFieldOfRationals( );;
gap> m := [ [0,1,0], [0,0,1], [0,0,1] ];;
gap> A := AlgebroidFromDataTables( [ k, "q(u)[t:u->u]", [ [ [ [], [1], [1,1] ] ] ], [ [m] ], [ [m] ], true, fail ] );;
gap> at := t -> List( [ 1, t, t^2 ], c -> [ [ c ] ] );;
gap> es := FP_LINEAR_PROJECTORS_FROM_BLOCKS_OR_FAIL( A, A.u, [ at(0), at(1) ] );;
gap> List( es, CoefficientsList );
[ [ 1, 0, -1 ], [ 0, 0, 1 ] ]
gap> List( [ [ at(0) ], [ at(1), at(1) ], [ at(0), at(2) ] ],
>     blocks -> FP_LINEAR_PROJECTORS_FROM_BLOCKS_OR_FAIL( A, A.u, blocks ) );
[ fail, fail, fail ]

# A full matrix block and its nonmultiplicative transpose.
gap> C := CategoryOfRows( k );;
gap> B := List( BasisOfExternalHom( C, 2 / C, 2 / C ), f -> EntriesOfHomalgMatrixAsListList( UnderlyingMatrix( f ) ) );;
gap> Length( FP_LINEAR_PROJECTORS_FROM_BLOCKS_OR_FAIL( C, 2 / C, [ B ] ) );
2
gap> FP_LINEAR_PROJECTORS_FROM_BLOCKS_OR_FAIL( C, 2 / C, [ List( B, TransposedMat ) ] );
fail
gap> STOP_TEST( "SplitQuotient.tst", 1 );
