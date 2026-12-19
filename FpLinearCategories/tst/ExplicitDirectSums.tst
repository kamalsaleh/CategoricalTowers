gap> LoadPackage( "FpLinearCategories", false );;
gap> START_TEST( "ExplicitDirectSums.tst" );
gap> IsBoundGlobal( "IsIndecomposable" );
false
gap> C := CategoryOfRows( HomalgFieldOfRationals( ) );;
gap> A := AlgebroidFromDataTables( DataTablesOfLinearCategory( C, [ 1 / C, 0 / C ] ) );;
gap> D := AdditiveClosure( A );; U := AsAdditiveClosureObject( A.X1 );; Z0 := AsAdditiveClosureObject( A.X2 );;
gap> [ IsKrullSchmidtCategory( D ), CanCompute( D, "KrullSchmidtDecompositionOfObject" ) ];
[ true, true ]
gap> KrullSchmidtDecompositionOfObject( D, Z0 );
[ [ ], [ ] ]
gap> W := DirectSum( D, [ U, U ] );;
gap> IsIndecomposableObject( D, W );
false
gap> List( [ ZeroObject( D ), Z0, U, DirectSum( D, [ Z0, U ] ) ], IsIndecomposableObject );
[ false, false, true, true ]
gap> M := DirectSum( D, [ U, Z0, U ] );;
gap> d := KrullSchmidtDecompositionOfObjectOrFail( M );;
gap> List( d[1], Source ) = [ U, U ] and Sum( ListN( d[2], d[1], { p, i } -> PreCompose( p, i ) ) ) = IdentityMorphism( D, M );
true
gap> List( [ 1, 2 ], i -> PreCompose( D, d[1][i], d[2][i] ) = IdentityMorphism( D, U ) );
[ true, true ]
gap> IsZeroForMorphisms( D, PreCompose( D, d[1][1], d[2][2] ) );
true
gap> STOP_TEST( "ExplicitDirectSums.tst", 1 );
