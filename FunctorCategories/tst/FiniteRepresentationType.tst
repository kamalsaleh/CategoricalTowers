# SPDX-License-Identifier: GPL-2.0-or-later
gap> LoadPackage( "FunctorCategories", false );;
gap> START_TEST( "FiniteRepresentationType" );
gap> k := HomalgFieldOfRationals( );;
gap> A := AlgebroidFromDataTables( k[PathCategory( FinQuiver( "linear(p,q,r)[f:p->q,g:q->r]" ) )] );;
gap> C := PreSheaves( A : FinalizeCategory := false );;
gap> SetIsOfFiniteRepresentationType( C, true );
gap> AddCertifiedAdditiveGeneratorsOrFail( C, { cat, limit } -> fail );
gap> Finalize( C );;
gap> ForAll( [ "AdditiveGenerators", "BasisOfRadicalPowerOfExternalHom", "BasisOfIrreducibleMorphisms" ],
> n -> CanCompute( C, n ) );
true
gap> CertifiedAdditiveGeneratorsOrFail( C, infinity );
fail
gap> L := CertifiedAdditiveGenerators( C );;
gap> AdditiveGenerators( C ) = L;
true
gap> Length( L ) = 6 and ForAll( L, x -> IsIdenticalObj( CapCategory( x ), C ) );
true
gap> List( [ 1 .. 3 ], n -> Sum( L, x -> Sum( L, y ->
> Length( BasisOfRadicalPowerOfExternalHom( C, x, y, n ) ) ) ) );
[ 9, 3, 0 ]
gap> Sum( L, x -> Sum( L, y -> Length( BasisOfIrreducibleMorphisms( C, x, y ) ) ) );
6
gap> AdditiveGenerators( Opposite( C ) ) = List( L, Opposite );
true
gap> STOP_TEST( "FiniteRepresentationType", 1 );
