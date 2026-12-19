# SPDX-License-Identifier: GPL-2.0-or-later
gap> LoadPackage( "QuotientCategories", false );;
gap> START_TEST( "QuotientAdditiveGenerators" );
gap> C := CreateCapCategory( "Test additive quotient" );;
gap> SetIsAdditiveCategory( C, true );;
gap> AddIdentityMorphism( C, { cat, x } -> CreateCapCategoryMorphismWithAttributes( cat, x, x ) );;
gap> AddZeroMorphism( C, { cat, x, y } -> CreateCapCategoryMorphismWithAttributes( cat, x, y ) );;
gap> AddIsCongruentForMorphisms( C, { cat, f, g } -> IsIdenticalObj( f, g ) );;
gap> a := CreateCapCategoryObjectWithAttributes( C );; b := CreateCapCategoryObjectWithAttributes( C );;
gap> AddAdditiveGenerators( C, cat -> [ a, b ] );;
gap> Finalize( C );;
gap> Q := QuotientCategory( rec( underlying_category := C, nr_arguments_of_congruence_func := 2,
> congruence_func := { f, g } -> IsIdenticalObj( Source( f ), a ) or IsIdenticalObj( f, g ) ) );;
gap> G := AdditiveGenerators( Q );;
gap> Length( G ) = 1 and IsIdenticalObj( UnderlyingCell( G[1] ), b ) and IsIdenticalObj( CapCategory( G[1] ), Q );
true
gap> Length( AdditiveGenerators( C ) );
2
gap> STOP_TEST( "QuotientAdditiveGenerators", 1 );
