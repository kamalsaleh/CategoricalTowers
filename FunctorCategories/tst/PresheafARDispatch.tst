# SPDX-License-Identifier: GPL-2.0-or-later
gap> LoadPackage( "FunctorCategories", false );;
gap> START_TEST( "PresheafARDispatch" );
gap> k := HomalgFieldOfRationals( );;
gap> A := AlgebroidFromDataTables( k[PathCategory( FinQuiver( "q(u,v)[a:u->v]" ) )] );;
gap> IsAdmissibleAlgebroid( A );;
gap> C := PreSheaves( A : FinalizeCategory := false );;
gap> calls := [ ];;
gap> AddIndecomposablesFromInjectivesOrFail( C, function ( cat, limit )
>     Add( calls, limit );
>     return IndecomposablesFromProjectivesOrFail( cat, limit );
> end );;
gap> Finalize( C );;
gap> IndecomposableObjectsByAuslanderReiten( C, 2 );
fail
gap> Length( IndecomposableObjectsByAuslanderReiten( C ) );
3
gap> calls = [ 2, infinity ];
true
gap> STOP_TEST( "PresheafARDispatch", 1 );
