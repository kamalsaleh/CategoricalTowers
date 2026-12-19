# SPDX-License-Identifier: GPL-2.0-or-later
#@local C, Q, T, X, d, Y, e, H, s
gap> LoadPackage( "FpLinearCategories", false );;
gap> START_TEST( "CAPQuotientSplitting.tst" );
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
gap> T := 2 / C;; X := T / Q;;
gap> CanCompute( Q, "IdempotentSplitting" );
true
gap> e := PrimitiveIdempotentsOfIdentity( X )[1];;
gap> s := IdempotentSplitting( Q, e );;
gap> IsOne( PreCompose( s[1], s[2] ) ) and IsCongruentForMorphisms( PreCompose( s[2], s[1] ), e );
true
gap> d := KrullSchmidtDecompositionOfObject( X );;
gap> [ List( d, Length ), FP_LINEAR_HAS_CACHED_DECOMPOSITION( UnderlyingCell( X ) ) ];
[ [ 2, 2 ], false ]
gap> Y := ( 3 / C ) / Q;;

# The quotient must use the exact cached maps even with the heuristic off.
gap> d := KrullSchmidtDecompositionOfObject( UnderlyingCell( Y ) );;
gap> e := KrullSchmidtDecompositionOfObject( Y : UseQuotientDimensionHeuristic := false );;
gap> ForAll( [ 1, 2 ], j -> ForAll( [ 1 .. 3 ], i -> IsIdenticalObj( UnderlyingCell( e[j][i] ), d[j][i] ) ) );
true
gap> Y := ( 4 / C ) / Q;;
gap> d := KrullSchmidtDecompositionOfObjectOrFail( UnderlyingCell( Y ) );;
gap> e := KrullSchmidtDecompositionOfObjectOrFail( Y : UseQuotientDimensionHeuristic := false );;
gap> ForAll( [ 1, 2 ], j -> ForAll( [ 1 .. 4 ], i -> IsIdenticalObj( UnderlyingCell( e[j][i] ), d[j][i] ) ) );
true
gap> STOP_TEST( "CAPQuotientSplitting.tst", 1 );
