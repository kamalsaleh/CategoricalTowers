# SPDX-License-Identifier: GPL-2.0-or-later
gap> LoadPackage( "FpLinearCategories", false );;
gap> START_TEST( "CategoricalRadicalPowers.tst" );

# The only factorization of the length-two path uses the middle vertex.
gap> k := HomalgFieldOfRationals( );;
gap> L := k[PathCategory( FinQuiver( "q(u,v,w)[a:u->v,b:v->w]" ) )];;
gap> A := AlgebroidFromDataTables( L );;
gap> f := PreCompose( A.a, A.b );;
gap> List( [ 0 .. 3 ], n -> IsInRadicalPower( f, n ) );
[ true, true, true, false ]
gap> IsInRadical( A.a ) and not IsInRadicalPower( A.a, 2 );
true
gap> BasisOfRadicalPowerOfExternalHom( Opposite( A.w ), Opposite( A.u ), 2 ) = [ Opposite( f ) ];
true

# Force the general derivation on a presentation with a zero composite.
gap> B := AlgebroidFromDataTables( L / [ PreCompose( L.a, L.b ) ] );;
gap> BasisOfRadicalPowerOfExternalHom( B.u, B.w, 2 );
[  ]

# A certified admissible table uses the existing arrow filtration.
gap> m := [ [0,1,0], [0,0,1], [0,0,0] ];;
gap> R := AlgebroidFromDataTables( [ k, "q(t)[z:t->t]", [ [ [ [], [1], [1,1] ] ] ], [ [m] ], [ [m] ], true ] );;
gap> BasisOfRadicalOfExternalHom( R.t, R.t ) = [ R.z, PreCompose( R.z, R.z ) ];
true
gap> BasisOfRadicalPowerOfExternalHom( R.t, R.t, 2 ) = [ PreCompose( R.z, R.z ) ];
true
gap> HasFP_LINEAR_CATEGORY_RADICAL_POWERS_OR_FAIL( R );
true
gap> IsEmpty( BasisOfRadicalPowerOfExternalHom( R.t, R.t, 100000 ) );
true
gap> STOP_TEST( "CategoricalRadicalPowers.tst", 1 );
