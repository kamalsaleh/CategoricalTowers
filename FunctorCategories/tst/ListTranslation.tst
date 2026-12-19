# SPDX-License-Identifier: GPL-2.0-or-later
gap> LoadPackage( "FunctorCategories", false );;
gap> START_TEST( "ListTranslation" );

# A specialized translate need not compute an almost split sequence.
gap> k := HomalgFieldOfRationals( );;
gap> A := AlgebroidFromDataTables( k[PathCategory( FinQuiver( "q(u,v)[a:u->v]" ) )] );;
gap> IsAdmissibleAlgebroid( A );
true
gap> C := PreSheaves( A : FinalizeCategory := false );;
gap> calls := [ ];;
gap> values := [ ];;
gap> AddAuslanderReitenTranslateOrFail( C, function ( cat, x )
>     Add( calls, x );
>     if x = values[1] then return values[2]; fi;
>     return fail;
> end );;
gap> Finalize( C );;
gap> Y := YonedaEmbedding( A );;
gap> U := ApplyFunctor( Y, A.u );; V := ApplyFunctor( Y, A.v );;
gap> W := CokernelObject( C, ApplyFunctor( Y, A.a ) );;
gap> L := [ W, V, U ];;
gap> Append( values, [ W, U ] );
gap> IsIdenticalObj( AuslanderReitenTranslate( C, L, W ), U );
true
gap> AuslanderReitenTranslate( C, L, V );
fail
gap> calls = [ W, V ];
true
gap> STOP_TEST( "ListTranslation", 1 );
