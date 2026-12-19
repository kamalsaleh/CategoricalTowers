# SPDX-License-Identifier: GPL-2.0-or-later
#@local C, A, D, X, Y
gap> LoadPackage( "FpLinearCategories", false );;
gap> START_TEST( "SplittingCapability.tst" );
gap> C := CategoryOfRows( HomalgFieldOfRationals( ) );;
gap> A := AlgebroidFromDataTables( DataTablesOfLinearCategory( C, [ 1 / C, 2 / C ] ) );;
gap> [ CanSplitIdempotents( C ), CanSplitIdempotents( IdempotentCompletion( A ) ) ];
[ true, true ]
gap> D := AdditiveClosure( A );;
gap> X := AsAdditiveClosureObject( A.X1 );;
gap> Y := AsAdditiveClosureObject( A.X2 );;

# The entry algorithm applies to two primitive entries. A matrix vertex
# alone gives no such certificate, even when it happens to split.
gap> [ CanSplitIdempotents( D, DirectSum( D, [ X, X ] ) ), CanSplitIdempotents( D, Y ) ];
[ true, false ]
gap> STOP_TEST( "SplittingCapability.tst", 1 );
