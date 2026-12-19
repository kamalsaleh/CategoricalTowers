# SPDX-License-Identifier: GPL-2.0-or-later
#@local C, Q, R, X, Y, d, z
gap> LoadPackage( "FpLinearCategories", false );;
gap> START_TEST( "CAPQuotient.tst" );

# No Hom coordinates are supplied in either quotient.
gap> C := CategoryOfRows( HomalgFieldOfRationals( ) );;
gap> Q := QuotientCategory( rec( underlying_category := C, name := "zero ideal",
>     congruence_func := IsZeroForMorphisms, nr_arguments_of_congruence_func := 1 ) );;
gap> X := ( 3 / C ) / Q;;
gap> IsKrullSchmidtCategory( Q );
true
gap> d := KrullSchmidtDecompositionOfObject( X );;
gap> List( d, Length );
[ 3, 3 ]
gap> Length( IndecomposableSummandsOfObject( X ) );
3
gap> R := QuotientCategory( rec( underlying_category := Q, name := "whole ideal",
>     congruence_func := f -> true, nr_arguments_of_congruence_func := 1 ) );;
gap> KrullSchmidtDecompositionOfObject( X / R );
[ [ ], [ ] ]
gap> STOP_TEST( "CAPQuotient.tst", 1 );
