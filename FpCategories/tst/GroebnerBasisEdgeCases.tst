gap> LoadPackage( "FpCategories", false );
true
gap> START_TEST( "GroebnerBasisEdgeCases.tst" );
gap> C := PathCategory( FinQuiver( "q(u,z,v)[a:u->z,b:z->v,c:u->v]" ) );;
gap> ab := PreCompose( C.a, C.b );;
gap> rels := [ [ C.a, C.a ], [ ab, C.c ] ];;

# Tautological rules must not mask a later applicable rule.
gap> ReductionOfMorphism( C, ab, rels ) = C.c;
true
gap> GroebnerBasis( C, [ [ C.a, C.a ] ] );
[  ]
gap> GroebnerBasis( C, [ [ C.id_u, C.id_u ] ] );
[  ]
gap> ReducedGroebnerBasis( C, rels ) = ReducedGroebnerBasis( C, [ [ ab, C.c ] ] );
true
gap> STOP_TEST( "GroebnerBasisEdgeCases.tst", 1 );
