# SPDX-License-Identifier: GPL-2.0-or-later
gap> LoadPackage( "FunctorCategories", false );;
gap> START_TEST( "PresheafTranslation" );
gap> k := HomalgFieldOfRationals( );;
gap> A := AlgebroidFromDataTables( k[PathCategory( FinQuiver( "q(u,v)[a:u->v]" ) )] );;
gap> IsAdmissibleAlgebroid( A );
true
gap> C := PreSheaves( A );;
gap> Y := YonedaEmbedding( A );;
gap> U := ApplyFunctor( Y, A.u );; V := ApplyFunctor( Y, A.v );;
gap> W := CokernelObject( C, ApplyFunctor( Y, A.a ) );;
gap> iso := { x, y } -> ForAny( BasisOfExternalHom( x, y ), IsIsomorphism );;
gap> CanCompute( C, "AdditiveGenerators" );
false
gap> iso( AuslanderReitenTranslateOrFail( W ), U );
true
gap> iso( InverseAuslanderReitenTranslateOrFail( U ), W );
true
gap> [ AuslanderReitenTranslateOrFail( V ), InverseAuslanderReitenTranslateOrFail( V ) ];
[ fail, fail ]
gap> AuslanderReitenTranslateOrFail( Opposite( U ) ) = Opposite( InverseAuslanderReitenTranslateOrFail( U ) );
true
gap> STOP_TEST( "PresheafTranslation", 1 );
