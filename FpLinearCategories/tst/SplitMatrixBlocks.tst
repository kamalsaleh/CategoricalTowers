# SPDX-License-Identifier: GPL-2.0-or-later
gap> LoadPackage( "FpLinearCategories", false );;
gap> START_TEST( "SplitMatrixBlocks.tst" );

gap> group_algebroid := function ( G )
>     local R, b, hom, tables;
>     R := GroupRing( Rationals, G );
>     b := BasisVectors( Basis( R ) );
>     hom := rec( basis := b, pivot := Position( b, One( R ) ) );
>     tables := FP_LINEAR_TABLES_FROM_BASES( HomalgFieldOfRationals( ), [ [ hom ] ],
>         { i, f, g, j } -> Coefficients( Basis( R ), f*g ) );
>     return AlgebroidFromDataTables( tables );
> end;;

# The degree-two component of Q[S3] splits over Q.
gap> A := group_algebroid( SymmetricGroup( 3 ) );;
gap> blocks := SplitMatrixBlocksOfEndomorphismAlgebra( A.X1 );;
gap> SortedList( List( blocks, B -> Length( B[1] ) ) );
[ 1, 1, 2 ]
gap> images := List( [ 1 .. 6 ], i -> Flat( List( blocks, B -> B[i] ) ) );;
gap> RankMat( images );
6
gap> matrices := SemisimpleQuotientOfEndomorphismAlgebra( A.X1 ).matrices;;
gap> ForAll( [1..6], i -> ForAll( [1..6], j ->
>     matrices[j][i] * images = Flat( List( blocks, B -> B[i] * B[j] ) ) ) );
true

# Q[Q8] has a quaternion division factor. Q[C5] has a nonrational center.
gap> List( [ QuaternionGroup( 8 ), CyclicGroup( 5 ) ],
>     G -> SplitMatrixBlocksOfEndomorphismAlgebra( group_algebroid( G ).X1 ) );
[ fail, fail ]

# Exercise the complete lifting path for the same algebra.
gap> es := FP_LINEAR_WEDDERBURN_PROJECTORS_OR_FAIL( A, A.X1 );;
gap> Length( es ) = 4 and IsCompleteFamilyOfPrimitiveOrthogonalIdempotentsOrFail( A.X1, es );
true
gap> C := CategoryOfRows( HomalgFieldOfRationals( ) );;
gap> FP_LINEAR_WEDDERBURN_PROJECTORS_OR_FAIL( C, 0 / C );
[  ]
gap> STOP_TEST( "SplitMatrixBlocks.tst", 1 );
