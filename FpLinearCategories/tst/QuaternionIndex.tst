# SPDX-License-Identifier: GPL-2.0-or-later
gap> LoadPackage( "FpLinearCategories", false );;
gap> START_TEST( "QuaternionIndex.tst" );

gap> k := HomalgFieldOfRationals( );;
gap> quaternion := function ( a, b )
>     local right, left;
>     right := [ [ [0,1,0,0], [a,0,0,0], [0,0,0,-1], [0,0,-a,0] ],
>                [ [0,0,1,0], [0,0,0,1], [b,0,0,0], [0,b,0,0] ] ];
>     left := [ [ [0,1,0,0], [a,0,0,0], [0,0,0,1], [0,0,a,0] ],
>               [ [0,0,1,0], [0,0,0,-1], [b,0,0,0], [0,-b,0,0] ] ];
>     return AlgebroidFromDataTables( [ k, "q(u)[i:u->u,j:u->u]",
>              [ [ [ [], [1], [2], [1,2] ] ] ], [ right ], [ left ] ] );
> end;;
gap> indices := obj -> SortedList( List( SimpleComponentsOfEndomorphismAlgebra( obj ), SchurIndexOfSimpleComponent ) );;

# Hamilton, ramification at an odd prime, and the split quaternion algebra.
gap> List( [ quaternion( -1, -1 ), quaternion( 2, 3 ), quaternion( 1, 1 ) ], A -> indices( A.u ) );
[ [ 2 ], [ 2 ], [ 1 ] ]

# The quaternion component in Q[Q8] has its own identity.
gap> R := GroupRing( Rationals, QuaternionGroup( 8 ) );;
gap> bs := BasisVectors( Basis( R ) );;
gap> hom := rec( basis := bs, pivot := Position( bs, One( R ) ) );;
gap> A := AlgebroidFromDataTables( FP_LINEAR_TABLES_FROM_BASES( k, [ [ hom ] ],
>     { i, f, g, j } -> Coefficients( Basis( R ), f*g ) ) );;
gap> indices( A.X1 );
[ 1, 1, 1, 1, 2 ]

# The old split-only interface must still reject the quaternion factor.
gap> PrimitiveIdempotentsFromSplitQuotient( A.X1 );
fail
gap> es := PrimitiveIdempotentsFromWedderburnDecomposition( A.X1 );;
gap> Length( es ) = 5 and IsCompleteFamilyOfPrimitiveOrthogonalIdempotentsOrFail( A.X1, es );
true
gap> STOP_TEST( "QuaternionIndex.tst", 1 );
