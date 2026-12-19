# SPDX-License-Identifier: GPL-2.0-or-later
gap> LoadPackage( "FunctorCategories", false );;
gap> START_TEST( "AuslanderReitenClosure.tst" );

# Over the dual numbers the sole indecomposable injective is projective.
# Its radical supplies the missing simple, even without an almost split
# sequence ending in the initial object.
gap> k := HomalgFieldOfRationals( );;
gap> m := [ [ 0, 1 ], [ 0, 0 ] ];;
gap> A := AlgebroidFromDataTables( [ k, "q(u)[z:u->u]", [ [ [ [], [1] ] ] ], [ [m] ], [ [m] ], true, fail ] );;
gap> C := PreSheaves( A );;
gap> ranks := L -> SortedList( List( L, X -> RankOfObject( X( A.u ) ) ) );;
gap> I := IndecomposableInjectiveObjects( C );;
gap> ranks( I );
[ 2 ]
gap> AuslanderReitenTranslate( C, I[1] ) = fail;
true
gap> ranks( [ Source( RadicalInclusionOfPreSheaf( C, I[1] ) ) ] );
[ 1 ]
gap> IndecomposableObjectsByAuslanderReiten( C, 1 ) = fail;
true
gap> ranks( IndecomposableObjectsByAuslanderReiten( C, 2 ) );
[ 1, 2 ]
gap> STOP_TEST( "AuslanderReitenClosure.tst", 1 );
