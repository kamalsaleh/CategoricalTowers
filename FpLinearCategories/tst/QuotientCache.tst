# SPDX-License-Identifier: GPL-2.0-or-later
#@local C, Q, T, X, d, Y, e
gap> LoadPackage( "FpLinearCategories", false );;
gap> START_TEST( "QuotientCache.tst" );
gap> IsBoundGlobal( "KrullSchmidtDecompositionFromAmbientCategory" );
false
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
gap> KrullSchmidtDecompositionOfObjectOrFail( T );;
gap> d := KrullSchmidtDecompositionOfObjectOrFail( X );;
gap> [ FP_LINEAR_HAS_CACHED_DECOMPOSITION( UnderlyingCell( X ) ), Length( d[1] ) ];
[ true, 2 ]
gap> PrimitiveIdempotentsOfIdentity( X ) = ListN( d[2], d[1], { p, i } -> PreCompose( p, i ) );
true
gap> Y := ( 3 / C ) / Q;;
gap> e := KrullSchmidtDecompositionOfObjectOrFail( Y : UseAmbientDecomposition := true );;
gap> IsIdenticalObj( KrullSchmidtDecompositionOfObjectOrFail( Y ), e );
true
gap> STOP_TEST( "QuotientCache.tst", 1 );
