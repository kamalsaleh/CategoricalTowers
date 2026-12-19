# SPDX-License-Identifier: GPL-2.0-or-later
gap> LoadPackage( "FpLinearCategories", false );;
gap> START_TEST( "QuotientFittingSplitting.tst" );

# Hide coordinates at the intermediate level, retaining the two capabilities.
gap> C := CategoryOfRows( HomalgFieldOfRationals( ) );;
gap> B := QuotientCategory( rec( underlying_category := C, name := "opaque rows",
>     congruence_func := IsZeroForMorphisms, nr_arguments_of_congruence_func := 1 )
>     : FinalizeCategory := false );;
gap> AddFittingIdempotent( B, { cat, f } -> FittingIdempotent( C, UnderlyingCell( f ) ) / B );
gap> AddIdempotentSplitting( B, { cat, e } -> List( IdempotentSplitting( C, UnderlyingCell( e ) ), m -> m / B ) );
gap> Finalize( B );;
gap> Q := QuotientCategory( rec( underlying_category := B, name := "second quotient",
>     congruence_func := IsZeroForMorphisms, nr_arguments_of_congruence_func := 1 ) );;
gap> [ CanCompute( B, "CoefficientsOfMorphism" ), CanCompute( Q, "IdempotentSplitting" ) ];
[ false, true ]
gap> l := [ 1 / C, 1 / C ];;
gap> w := PreCompose( ProjectionInFactorOfDirectSum( C, l, 1 ), InjectionOfCofactorOfDirectSum( C, l, 1 ) ) / B / Q;;
gap> check := s -> s <> fail and IsOne( PreCompose( s[1], s[2] ) ) and IsCongruentForMorphisms( Q, PreCompose( s[2], s[1] ), w );;
gap> check( IdempotentSplitting( w ) ) and check( IdempotentSplittingOrFail( w ) );
true
gap> STOP_TEST( "QuotientFittingSplitting.tst", 1 );
