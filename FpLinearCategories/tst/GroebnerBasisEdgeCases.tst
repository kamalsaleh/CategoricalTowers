gap> LoadPackage( "FpLinearCategories", false );
true
gap> START_TEST( "GroebnerBasisEdgeCases.tst" );
gap> k := HomalgFieldOfRationals( );; C := PathCategory( FinQuiver( "q(u,z,v,w)[a:u->z,b:z->v,c:u->v]" ) );;
gap> L := k[C];;

# An identity relation kills paths entering, leaving, or passing through its vertex.
gap> paths := [ L.a, L.b, PreCompose( L.a, L.b ), L.id_z ];;
gap> List( paths, f -> IsZeroForMorphisms( ReductionOfMorphism( L, f, [ L.id_z ] ) ) );
[ true, true, true, true ]
gap> ReductionOfMorphism( L, L.c, [ L.id_z ] ) = L.c;
true
gap> ReductionOfMorphism( L, PreCompose( L.a, L.b ), [ L.id_w ] ) = PreCompose( L.a, L.b );
true
gap> B := L / [ L.id_z ];;
gap> List( [ B.a, B.b, PreCompose( B.a, B.b ), B.id_z ], IsZeroForMorphisms );
[ true, true, true, true ]
gap> not IsZeroForMorphisms( B.c );
true

# Reduced bases must be monic even when interreduction leaves a relation unchanged.
gap> ReducedGroebnerBasis( L, [ 2 * L.a ] ) = [ L.a ];
true
gap> ReducedGroebnerBasisWithGivenGroebnerBasis( L, [ 2 * L.a ] ) = [ L.a ];
true

# Zero generators do not change the ideal or prevent reduction.
gap> z := L.a - L.a;;
gap> GroebnerBasis( L, [ z ] );
[  ]
gap> ReducedGroebnerBasis( L, [ z, 2 * L.a ] ) = [ L.a ];
true
gap> IsZeroForMorphisms( ReductionOfMorphism( L, L.a, [ z, L.a ] ) );
true
gap> ReductionOfMorphism( L, L.a, [ z ] ) = L.a;
true
gap> STOP_TEST( "GroebnerBasisEdgeCases.tst", 1 );
