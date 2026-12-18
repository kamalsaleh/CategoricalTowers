# SPDX-License-Identifier: GPL-2.0-or-later
gap> LoadPackage( "FunctorCategories", false );;
gap> START_TEST( "AuslanderReiten.tst" );

# The indecomposables over k[z]/(z^3) have lengths 1, 2 and 3.
# The length-two object has a nonzero radical endomorphism.
gap> check_truncated := function ( k )
>     local m, A, C, Y, z, P, L, X, seq, rels, Q;
>     m := [ [0,1,0], [0,0,1], [0,0,0] ];
>     A := AlgebroidFromDataTables( [ k, "q(u)[z:u->u]", [ [ [ [], [1], [1,1] ] ] ], [ [m] ], [ [m] ], true, fail ] );
>     C := PreSheaves( A );
>     Y := YonedaEmbedding( A );
>     P := ApplyFunctor( Y, A.u );
>     z := ApplyFunctor( Y, A.z );
>     L := [ CokernelObject( C, z ), CokernelObject( C, PreCompose( C, z, z ) ), P ];
>     Q := AuslanderReitenQuiver( C, L );
>     Assert( 0, IndicesOfSources( Q ) = [ 1, 2, 2, 3 ] and IndicesOfTargets( Q ) = [ 2, 1, 3, 2 ] );
>     Assert( 0, List( L, X -> Length( IrreducibleMorphismsEndingIn( C, L, X ) ) ) = [ 1, 2, 1 ] );
>     L := Permuted( L, (1,2) );
>     Assert( 0, Length( IrreducibleMorphismsStartingIn( C, L, L[1] ) ) = 2 );
> end;;
gap> check_truncated( HomalgFieldOfRationals( ) );
gap> check_truncated( HomalgRingOfIntegers( 2 ) );
gap> STOP_TEST( "AuslanderReiten.tst", 1 );
