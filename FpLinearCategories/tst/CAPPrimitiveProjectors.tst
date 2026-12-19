# SPDX-License-Identifier: GPL-2.0-or-later
gap> LoadPackage( "FpLinearCategories", false );;
gap> START_TEST( "CAPPrimitiveProjectors.tst" );
gap> check := function( k )
>     local C, A, x, es;
>     C := CategoryOfRows( k );
>     A := AlgebroidFromDataTables( DataTablesOfLinearCategory( C, [ 2 / C ] ) );
>     x := A.X1;
>     Assert( 0, CanCompute( A, "PrimitiveIdempotentsOfIdentity" ) );
>     Assert( 0, not CanCompute( A, "IdempotentSplitting" ) );
>     es := PrimitiveIdempotentsOfIdentity( A, x );
>     Assert( 0, Length( es ) = 2 and IsCompleteFamilyOfPrimitiveOrthogonalIdempotentsOrFail( x, es ) = true );
>     Assert( 0, not IsLocalEndomorphismRing( x ) and ForAll( es, IsPrimitiveIdempotentMorphism ) );
> end;;
gap> check( HomalgFieldOfRationals( ) );
gap> check( HomalgRingOfIntegers( 3 ) );
gap> STOP_TEST( "CAPPrimitiveProjectors.tst", 1 );
