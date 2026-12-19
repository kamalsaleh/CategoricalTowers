# SPDX-License-Identifier: GPL-2.0-or-later
#@local C, Q, T, X, d, Y, e, H
gap> LoadPackage( "FpLinearCategories", false );;
gap> START_TEST( "QuotientStrategy.tst" );
gap> IsBoundGlobal( "PrimitiveIdempotentsOfObject" );
false
gap> C := CategoryOfRows( HomalgFieldOfRationals( ) );;
gap> Q := QuotientCategory( rec( underlying_category := C, name := "zero ideal",
>     congruence_func := IsZeroForMorphisms, nr_arguments_of_congruence_func := 1 )
>     : FinalizeCategory := false );;
gap> AddBasisOfExternalHom( Q, { cat, X, Y } -> List(
>     BasisOfExternalHom( UnderlyingCell( X ), UnderlyingCell( Y ) ),
>     f -> MorphismConstructor( cat, X, f, Y ) ) );;
gap> AddCoefficientsOfMorphism( Q, { cat, f } -> CoefficientsOfMorphism( UnderlyingCell( f ) ) );;
gap> H := RangeCategoryOfHomomorphismStructure( C );;
gap> SetRangeCategoryOfHomomorphismStructure( Q, H );;
gap> AddHomomorphismStructureOnObjects( Q, { cat, X, Y } ->
>     HomomorphismStructureOnObjects( UnderlyingCell( X ), UnderlyingCell( Y ) ) );;
gap> Finalize( Q );;

# Equal endomorphism dimensions favour splitting upstairs.
gap> T := 2 / C;; X := T / Q;;
gap> [ HasKrullSchmidtDecompositionOfObjectOrFail( T ), HasPrimitiveIdempotentsOfIdentity( X ) ];
[ false, false ]
gap> d := KrullSchmidtDecompositionOfObjectOrFail( X );;
gap> [ FP_LINEAR_HAS_CACHED_DECOMPOSITION( UnderlyingCell( X ) ), Length( d[1] ) ];
[ true, 2 ]
gap> IsCongruentForMorphisms( Q, Sum( ListN( d[2], d[1], { p, i } -> PreCompose( p, i ) ) ), IdentityMorphism( X ) );
true

# Computing primitive idempotents alone must not require splittings.
gap> Y := ( 3 / C ) / Q;;
gap> e := PrimitiveIdempotentsOfIdentity( Y );;
gap> [ Length( e ), HasKrullSchmidtDecompositionOfObjectOrFail( UnderlyingCell( Y ) ) ];
[ 3, false ]
gap> FP_LINEAR_PREFER_AMBIENT_DECOMPOSITION( Q, Y );
false
gap> FP_LINEAR_PREFER_AMBIENT_DECOMPOSITION( Q, ( 4 / C ) / Q : UseQuotientDimensionHeuristic := false );
false
gap> List( [ 3, 4, 5 ], q -> FP_LINEAR_PREFER_AMBIENT_DIMENSIONS( 5, q ) );
[ false, false, true ]
gap> STOP_TEST( "QuotientStrategy.tst", 1 );
