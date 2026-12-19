# SPDX-License-Identifier: GPL-2.0-or-later
gap> LoadPackage( "FpLinearCategories", false );;
gap> START_TEST( "CAPKaroubi.tst" );
gap> C := CategoryOfRows( HomalgFieldOfRationals( ) );;
gap> A := AlgebroidFromDataTables( DataTablesOfLinearCategory( C, [ 2 / C ] ) );;
gap> K := IdempotentCompletion( A );;
gap> [ IsIdempotentCompleteCategory( K ), CanCompute( K, "IdempotentSplitting" ) ];
[ true, true ]
gap> F := EmbeddingFunctorIntoIdempotentCompletion( A );;
gap> e := ApplyFunctor( F, PrimitiveIdempotentsOfIdentity( A.X1 )[1] );;
gap> s := IdempotentSplitting( K, e );;
gap> IsOne( PreCompose( s[1], s[2] ) ) and PreCompose( s[2], s[1] ) = e;
true
gap> ImageObjectOfIdempotent( e ) = Source( s[1] );
true
gap> STOP_TEST( "CAPKaroubi.tst", 1 );
