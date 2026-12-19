# SPDX-License-Identifier: GPL-2.0-or-later
#@local C, A, D, X, Y
gap> LoadPackage( "FpLinearCategories", false );;
gap> START_TEST( "SplittingCapability.tst" );
gap> IsBoundGlobal( "CanSplitIdempotents" );
false
gap> C := CategoryOfRows( HomalgFieldOfRationals( ) );;
gap> A := AlgebroidFromDataTables( DataTablesOfLinearCategory( C, [ 1 / C, 2 / C ] ) );;
gap> [ CanCompute( C, "IdempotentSplitting" ), CanCompute( IdempotentCompletion( A ), "IdempotentSplitting" ) ];
[ true, true ]
gap> D := AdditiveClosure( A );;
gap> X := AsAdditiveClosureObject( A.X1 );;
gap> Y := AsAdditiveClosureObject( A.X2 );;

# The same partial operation succeeds on two primitive entries and
# stalls on a rank-one projector of the matrix vertex.
gap> [ CanCompute( D, "IdempotentSplitting" ), CanCompute( D, "IdempotentSplittingOrFail" ) ];
[ false, true ]
gap> List( [ DirectSum( D, [ X, X ] ), Y ], obj ->
>     IdempotentSplittingOrFail( PrimitiveIdempotentsOfIdentity( obj )[1] ) <> fail );
[ true, false ]
gap> STOP_TEST( "SplittingCapability.tst", 1 );
