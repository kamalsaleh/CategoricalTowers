# SPDX-License-Identifier: GPL-2.0-or-later
#@local ds, adaptive, check
gap> LoadPackage( "FpLinearCategories", false );;
gap> START_TEST( "AdaptiveFitting.tst" );

gap> ds := DerivationsOfOperation( CAP_INTERNAL_DERIVATION_GRAPH, "FittingIdempotent" );;
gap> adaptive := DerivationFunction( First( ds, d -> PositionSublist( Description( d ), "Test short power relations" ) <> fail ) );;
gap> check := function( k )
>     local C, x, wrap, f, e, p, a;
>     C := CategoryOfRows( k );
>     x := 8 / C;
>     wrap := m -> MorphismConstructor( C, x, HomalgMatrix( m, 8, 8, k ), x );
>     # The short relation for 2e finishes without a two-sided solve.
>     e := wrap( DiagonalMat( [ 1, 1, 0, 0, 0, 0, 0, 0 ] ) );
>     Assert( 0, FP_LINEAR_FITTING_PROBE( C, 2*e, 4 )[2] = 0 );
>     Assert( 0, adaptive( C, 2*e ) = e );
>     # A six-step nilpotent block survives the probe.
>     a := DiagonalMat( [ 1, 2, 0, 0, 0, 0, 0, 0 ] );
>     a := a + Concatenation( NullMat( 2, 8 ), IdentityMat( 8 ){[ 4 .. 8 ]}, NullMat( 1, 8 ) );
>     f := wrap( a );
>     p := FP_LINEAR_FITTING_PROBE( C, f, 4 );
>     Assert( 0, p[2] = 4 and p[3] = 64 and p[1] = PreCompose( PreCompose( f, f ), PreCompose( f, f ) ) );
>     Assert( 0, adaptive( C, f ) = e );
>     Assert( 0, adaptive( C, e ) = e );
> end;;
gap> check( HomalgFieldOfRationals( ) );
gap> check( HomalgRingOfIntegers( 17 ) );
gap> STOP_TEST( "AdaptiveFitting.tst", 1 );
