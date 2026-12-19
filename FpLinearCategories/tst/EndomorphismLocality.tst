# SPDX-License-Identifier: GPL-2.0-or-later
gap> LoadPackage( "FpLinearCategories", false );;
gap> START_TEST( "EndomorphismLocality.tst" );
gap> IsBoundGlobal( "NontrivialIdempotentOfObject" );
false
gap> IsBoundGlobal( "IsLocalEndomorphismAlgebra" );
false

# An idempotent need not split in the one-object category.
gap> C := CategoryOfRows( HomalgFieldOfRationals( ) );;
gap> A := AlgebroidFromDataTables( DataTablesOfLinearCategory( C, [ 2 / C ] ) );;
gap> obj := A.X1;;
gap> IsLocalEndomorphismRing( obj );
false
gap> e := NontrivialIdempotentOfObjectOrFail( A, obj );;
gap> not IsZeroForMorphisms( e ) and e <> IdentityMorphism( obj ) and PreCompose( e, e ) = e;
true
gap> List( [ 0, 1, 2 ], n -> IsLocalEndomorphismRing( C, n / C ) );
[ false, true, false ]
gap> List( [ 0, 1 ], n -> NontrivialIdempotentOfObjectOrFail( n / C ) );
[ fail, fail ]
gap> STOP_TEST( "EndomorphismLocality.tst", 1 );
