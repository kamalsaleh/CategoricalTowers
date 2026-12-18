# SPDX-License-Identifier: GPL-2.0-or-later
gap> LoadPackage( "FpLinearCategories", false );;
gap> START_TEST( "RadicalFiltration.tst" );

# R = k[x]/(p^2) for the irreducible p = x^2+1 over Q and x^2+x+1 over GF(2).
# The two isomorphic vertices have four radical blocks of dimension two.
gap> check_extension := function ( k, last )
>     local m, R, A;
>     m := [ [0,1,0,0], [0,0,1,0], [0,0,0,1], last ];
>     R := AlgebroidFromDataTables( [ k, "q(u)[x:u->u]", [ [ [ [], [1], [1,1], [1,1,1] ] ] ], [ [m] ], [ [m] ] ] );
>     A := AlgebroidFromDataTables( DataTablesOfLinearCategory( R, [ R.u, R.u ] ) );
>     Assert( 0, not IsSplitAlgebroid( R ) );
>     Assert( 0, List( [0..3], n -> Length( PowerOfRadicalOfLinearCategory( A, n ) ) ) = [16,8,0,0] );
>     Assert( 0, not HasFP_LINEAR_PRIMITIVE_CLASSES( A ) );
>     Assert( 0, LoewyLength( A ) = 2 );
> end;;
gap> k := HomalgFieldOfRationals( );;
gap> check_extension( k, [ -1, 0, -2, 0 ] );
gap> check_extension( HomalgRingOfIntegers( 2 ), [ 1, 0, 1, 0 ] );
gap> STOP_TEST( "RadicalFiltration.tst", 1 );
