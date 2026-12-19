# SPDX-License-Identifier: GPL-2.0-or-later
#@local C, Q, R, X, Y, d, z
gap> LoadPackage( "FpLinearCategories", false );;
gap> START_TEST( "QuotientDecompositionFallback.tst" );

# No Hom coordinates are supplied in either quotient.
gap> C := CategoryOfRows( HomalgFieldOfRationals( ) );;
gap> Q := QuotientCategory( rec( underlying_category := C, name := "zero ideal",
>     congruence_func := IsZeroForMorphisms, nr_arguments_of_congruence_func := 1 ) );;
gap> X := ( 3 / C ) / Q;;
gap> Length( PrimitiveIdempotentsOfObject( X ) );
3
gap> d := KrullSchmidtDecomposition( Q, X );;
gap> Length( d.summands ) = 3 and ForAll( d.summands, IsIndecomposable )
>     and IsCongruentForMorphisms( Q, Sum( d.idempotents ), IdentityMorphism( X ) );
true
gap> IndecomposableSummands( ZeroObject( C ) / Q );
[ ]

# A further quotient kills everything, including all three projectors.
gap> R := QuotientCategory( rec( underlying_category := Q, name := "whole ideal",
>     congruence_func := f -> true, nr_arguments_of_congruence_func := 1 ) );;
gap> Y := X / R;;
gap> z := KrullSchmidtDecomposition( Y );;
gap> [ z.summands, z.idempotents, z.embeddings, z.projections ];
[ [ ], [ ], [ ], [ ] ]
gap> [ PrimitiveIdempotentsOfObject( R, Y ), IsIndecomposable( Y ) ];
[ [ ], false ]
gap> STOP_TEST( "QuotientDecompositionFallback.tst", 1 );
