gap> LoadPackage( "FpLinearCategories", false );;
gap> START_TEST( "ZeroIdempotent.tst" );
gap> C := CategoryOfRows( HomalgFieldOfRationals( ) );;
gap> A := AlgebroidFromDataTables( DataTablesOfLinearCategory( C, [ 1 / C ] ) );;
gap> D := AdditiveClosure( A );; U := AsAdditiveClosureObject( A.X1 );;
gap> e := ZeroMorphism( D, U, U );;
gap> split := SplittingOfIdempotent( D, e );;
gap> IsZeroForObjects( split.summand ) and IsWellDefined( split.inclusion ) and IsWellDefined( split.projection );
true
gap> PreCompose( D, split.inclusion, split.projection ) = IdentityMorphism( D, split.summand );
true
gap> PreCompose( D, split.projection, split.inclusion ) = e;
true
gap> STOP_TEST( "ZeroIdempotent.tst", 1 );
