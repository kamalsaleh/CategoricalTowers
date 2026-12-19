gap> LoadPackage( "FpLinearCategories", false );;
gap> START_TEST( "ZeroIdempotent.tst" );
gap> IsBoundGlobal( "SplittingOfIdempotent" );
false
gap> C := CategoryOfRows( HomalgFieldOfRationals( ) );;
gap> A := AlgebroidFromDataTables( DataTablesOfLinearCategory( C, [ 1 / C ] ) );;
gap> D := AdditiveClosure( A );; U := AsAdditiveClosureObject( A.X1 );;
gap> e := ZeroMorphism( D, U, U );;
gap> split := IdempotentSplittingOrFail( D, e );;
gap> IsZeroForObjects( Source( split[1] ) ) and IsWellDefined( split[1] ) and IsWellDefined( split[2] );
true
gap> PreCompose( D, split[1], split[2] ) = IdentityMorphism( D, Source( split[1] ) );
true
gap> PreCompose( D, split[2], split[1] ) = e;
true
gap> STOP_TEST( "ZeroIdempotent.tst", 1 );
