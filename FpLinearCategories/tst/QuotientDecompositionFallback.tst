# SPDX-License-Identifier: GPL-2.0-or-later
#@local C, Q, R, X, Y, d, z
gap> LoadPackage( "FpLinearCategories", false );;
gap> START_TEST( "QuotientDecompositionFallback.tst" );

# No Hom coordinates are supplied in either quotient.
gap> C := CategoryOfRows( HomalgFieldOfRationals( ) );;
gap> Q := QuotientCategory( rec( underlying_category := C, name := "zero ideal",
>     congruence_func := IsZeroForMorphisms, nr_arguments_of_congruence_func := 1 ) );;
gap> X := ( 3 / C ) / Q;;
gap> Length( PrimitiveIdempotentsOfIdentity( X ) );
3
gap> d := KrullSchmidtDecompositionOfObjectOrFail( Q, X );;
gap> Length( d[1] ) = 3 and ForAll( List( d[1], Source ), IsIndecomposableObject )
>     and IsCongruentForMorphisms( Q, Sum( ListN( d[2], d[1], { p, i } -> PreCompose( p, i ) ) ), IdentityMorphism( X ) );
true
gap> IndecomposableSummandsOfObject( ZeroObject( C ) / Q );
[ ]

# A further quotient kills everything, including all three projectors.
gap> R := QuotientCategory( rec( underlying_category := Q, name := "whole ideal",
>     congruence_func := f -> true, nr_arguments_of_congruence_func := 1 ) );;
gap> Y := X / R;;
gap> z := KrullSchmidtDecompositionOfObjectOrFail( Y );;
gap> z;
[ [ ], [ ] ]
gap> [ PrimitiveIdempotentsOfIdentity( R, Y ), IsIndecomposableObject( Y ) ];
[ [ ], false ]
gap> STOP_TEST( "QuotientDecompositionFallback.tst", 1 );
