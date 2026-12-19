gap> LoadPackage( "FpCategories", false );;
gap> START_TEST( "PathWellDefinedness.tst" );
gap> C := PathCategory( FinQuiver( "q(u,v)[a:u->v]" ) );;
gap> path := indices -> MorphismConstructor( C, C.u, Pair( Length( indices ), indices ), C.v );;
gap> List( [ [], [ 0 ], [ 2 ], [ 1 ], [ 1, 1 ] ], indices -> IsWellDefined( path( indices ) ) );
[ false, false, false, true, false ]
gap> IsWellDefined( IdentityMorphism( C, C.u ) );
true
gap> STOP_TEST( "PathWellDefinedness.tst", 1 );
