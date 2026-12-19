# SPDX-License-Identifier: GPL-2.0-or-later
gap> LoadPackage( "FpLinearCategories", false );;
gap> START_TEST( "PrimitiveCorners.tst" );
gap> IsBoundGlobal( "IsPrimitiveIdempotent" );
false

gap> k := HomalgFieldOfRationals( );;
gap> C := CategoryOfRows( k );;
gap> V := 3 / C;;
gap> es := PrimitiveIdempotentsOfIdentity( V );;
gap> VerifyPrimitiveIdempotents( C, V, es );
true

# Orthogonality and completeness alone do not prove primitivity.
gap> VerifyPrimitiveIdempotents( V, [ es[1] + es[2], es[3] ] );
false
gap> List( [ es[1], 2*es[1], IdentityMorphism( V ), ZeroMorphism( V, V ) ], IsPrimitiveIdempotentMorphism );
[ true, false, false, false ]
gap> List( [ [], [ es[1] ], [ IdentityMorphism( 1 / C ) ], [ fail ] ],
>     family -> VerifyPrimitiveIdempotents( V, family ) );
[ false, false, false, false ]
gap> VerifyPrimitiveIdempotents( 0 / C, [] );
true

# A primitive corner can have dimension two and nonzero radical.
gap> m := [ [0,1], [0,0] ];;
gap> A := AlgebroidFromDataTables( [ k, "q(u)[z:u->u]", [ [ [ [], [1] ] ] ], [ [m] ], [ [m] ], true, fail ] );;
gap> VerifyPrimitiveIdempotents( A.u, [ IdentityMorphism( A.u ) ] );
true

# In characteristic two three copies sum to the identity but overlap.
gap> D := CategoryOfRows( HomalgRingOfIntegers( 2 ) );;
gap> VerifyPrimitiveIdempotents( 1 / D, ListWithIdenticalEntries( 3, IdentityMorphism( 1 / D ) ) );
false
gap> STOP_TEST( "PrimitiveCorners.tst", 1 );
