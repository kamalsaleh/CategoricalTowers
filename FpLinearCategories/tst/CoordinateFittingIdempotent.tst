# SPDX-License-Identifier: GPL-2.0-or-later
#@local check
gap> LoadPackage( "FpLinearCategories", false );;
gap> START_TEST( "CoordinateFittingIdempotent.tst" );

# Give the quotient coordinates but no solver for two-sided equations.
gap> check := function( k )
>     local C, Q, x, f, e, matrix, wrap;
>     C := CategoryOfRows( k );
>     Q := QuotientCategory( rec( underlying_category := C, name := "coordinate model",
>         congruence_func := IsZeroForMorphisms, nr_arguments_of_congruence_func := 1 )
>         : FinalizeCategory := false );
>     SetIsHomFiniteLinearCategory( Q, true );
>     AddCoefficientsOfMorphism( Q, { cat, g } -> CoefficientsOfMorphism( UnderlyingCell( g ) ) );
>     Finalize( Q );
>     Assert( 0, not CanCompute( Q, "SolveLinearSystemInAbCategory" ) );
>     Assert( 0, CanCompute( Q, "FittingIdempotent" ) );
>     x := 4 / C;
>     matrix := [ [ 3, 1, 0, 0 ], [ 0, 0, 1, 0 ], [ 0, 0, 0, 1 ], [ 0, 0, 0, 0 ] ];
>     wrap := m -> MorphismConstructor( C, x, HomalgMatrix( m, 4, 4, k ), x ) / Q;
>     f := wrap( matrix );
>     e := FittingIdempotent( Q, f );
>     Assert( 0, IsIdempotent( e ) and 27*e = PreCompose( f, PreCompose( f, f ) ) );
>     matrix[1][1] := 0;
>     Assert( 0, IsZeroForMorphisms( FittingIdempotent( wrap( matrix ) ) ) );
>     Assert( 0, IsOne( FittingIdempotent( IdentityMorphism( x / Q ) + wrap( matrix ) ) ) );
>     Assert( 0, IsZeroForMorphisms( FittingIdempotent( IdentityMorphism( ( 0 / C ) / Q ) ) ) );
> end;;
gap> check( HomalgFieldOfRationals( ) );
gap> check( HomalgRingOfIntegers( 2 ) );
gap> STOP_TEST( "CoordinateFittingIdempotent.tst", 1 );
