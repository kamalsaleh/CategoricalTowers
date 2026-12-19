# SPDX-License-Identifier: GPL-2.0-or-later
gap> LoadPackage( "FunctorCategories", false );;
gap> START_TEST( "PresheafARDiscovery" );
gap> k := HomalgFieldOfRationals( );;
gap> m := [ [0,1], [0,0] ];;
gap> A := AlgebroidFromDataTables( [ k, "q(u)[z:u->u]", [ [ [ [], [1] ] ] ], [ [m] ], [ [m] ], true ] );;
gap> C := PreSheaves( A : FinalizeCategory := false );;
gap> calls := [ ];;
gap> rank := x -> RankOfObject( x( A.u ) );;

# Over the dual numbers the two right almost split maps are the
# radical inclusion of the projective and the cover of the simple.
gap> AddMinimalRightAlmostSplitMorphism( C, function ( cat, x )
>     Add( calls, rank( x ) );
>     if rank( x ) = 2 then
>         return RadicalInclusionOfPreSheaf( cat, x );
>     fi;
>     return EpimorphismFromProjectiveCoverObject( cat, x );
> end );;

# A dedicated minimal map must not trigger a separate translation.
gap> translations := [ ];;
gap> AddAuslanderReitenTranslateOrFail( C, function ( cat, x )
>     Add( translations, rank( x ) );
>     if rank( x ) = 2 then return fail; fi;
>     return x;
> end );;
gap> Finalize( C );;
gap> List( IndecomposableObjectsByAuslanderReiten( C, 2 ), rank );
[ 2, 1 ]
gap> calls;
[ 2, 1 ]
gap> translations;
[  ]
gap> STOP_TEST( "PresheafARDiscovery", 1 );
