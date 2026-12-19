# SPDX-License-Identifier: GPL-2.0-or-later
#@local C, Q, T, X, d, Y, e
gap> LoadPackage( "FpLinearCategories", false );;
gap> START_TEST( "QuotientCache.tst" );
gap> C := CategoryOfRows( HomalgFieldOfRationals( ) );;
gap> Q := QuotientCategory( rec( underlying_category := C, name := "zero ideal",
>     congruence_func := IsZeroForMorphisms, nr_arguments_of_congruence_func := 1 )
>     : FinalizeCategory := false );;
gap> AddBasisOfExternalHom( Q, { cat, X, Y } -> List(
>     BasisOfExternalHom( UnderlyingCell( X ), UnderlyingCell( Y ) ),
>     f -> MorphismConstructor( cat, X, f, Y ) ) );;
gap> AddCoefficientsOfMorphism( Q, { cat, f } -> CoefficientsOfMorphism( UnderlyingCell( f ) ) );;
gap> Finalize( Q );;
gap> T := 2 / C;; X := T / Q;;
gap> KrullSchmidtDecomposition( T );;
gap> d := KrullSchmidtDecomposition( X );;
gap> [ HasKrullSchmidtDecompositionFromAmbientCategory( X ), Length( d.summands ) ];
[ true, 2 ]
gap> IsIdenticalObj( PrimitiveIdempotentsOfObject( X ), d.idempotents );
true
gap> Y := ( 3 / C ) / Q;;
gap> e := KrullSchmidtDecompositionFromAmbientCategory( Y );;
gap> IsIdenticalObj( KrullSchmidtDecomposition( Y ), e );
true
gap> STOP_TEST( "QuotientCache.tst", 1 );
