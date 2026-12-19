# SPDX-License-Identifier: GPL-2.0-or-later
#@local C, Q, T, X, d, A, u, H
gap> LoadPackage( "FpLinearCategories", false );;
gap> START_TEST( "QuotientEntrySplitting.tst" );
gap> C := CategoryOfRows( HomalgFieldOfRationals( ) );;
gap> A := AlgebroidFromDataTables( DataTablesOfLinearCategory( C, [ 1 / C ] ) );;
gap> C := AdditiveClosure( A );;
gap> u := AsAdditiveClosureObject( A.X1 );;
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

gap> T := DirectSum( C, [ u, u ] );; X := T / Q;;
gap> [ CanCompute( C, "ImageEmbedding" ), CanCompute( C, "KernelEmbedding" ), CanCompute( C, "IdempotentSplitting" ) ];
[ false, false, true ]
gap> d := KrullSchmidtDecompositionOfObjectOrFail( X );;
gap> [ FP_LINEAR_HAS_CACHED_DECOMPOSITION( UnderlyingCell( X ) ), Length( d[1] ) ];
[ true, 2 ]
gap> IsCongruentForMorphisms( Q, Sum( ListN( d[2], d[1], { p, i } -> PreCompose( p, i ) ) ), IdentityMorphism( X ) );
true
gap> STOP_TEST( "QuotientEntrySplitting.tst", 1 );
