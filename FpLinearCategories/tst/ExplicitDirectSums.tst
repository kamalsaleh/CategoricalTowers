gap> LoadPackage( "FpLinearCategories", false );;
gap> START_TEST( "ExplicitDirectSums.tst" );
gap> C := CategoryOfRows( HomalgFieldOfRationals( ) );;
gap> A := AlgebroidFromDataTables( DataTablesOfLinearCategory( C, [ 1 / C, 0 / C ] ) );;
gap> D := AdditiveClosure( A );; U := AsAdditiveClosureObject( A.X1 );; Z0 := AsAdditiveClosureObject( A.X2 );;
gap> W := DirectSum( D, [ U, U ] );;
gap> IsIndecomposable( D, W );
false
gap> List( [ ZeroObject( D ), Z0, U, DirectSum( D, [ Z0, U ] ) ], IsIndecomposable );
[ false, false, true, true ]
gap> M := DirectSum( D, [ U, Z0, U ] );;
gap> d := KrullSchmidtDecomposition( M );;
gap> d.summands = [ U, U ] and Sum( d.idempotents ) = IdentityMorphism( D, M );
true
gap> List( [ 1, 2 ], i -> PreCompose( D, d.embeddings[i], d.projections[i] ) = IdentityMorphism( D, U ) );
[ true, true ]
gap> IsZeroForMorphisms( D, PreCompose( D, d.embeddings[1], d.projections[2] ) );
true
gap> STOP_TEST( "ExplicitDirectSums.tst", 1 );
