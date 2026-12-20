# SPDX-License-Identifier: GPL-2.0-or-later
gap> LoadPackage( "QuotientCategories", false );;
gap> START_TEST( "RadicalCategories" );

# A one-object category over GAP's rationals, without an algebroid presentation.
gap> DeclareAttribute( "TestDualNumberCoordinates", IsCapCategoryMorphism );;
gap> C := CreateCapCategory( "Dual numbers" );;
gap> SetIsHomFiniteLinearCategory( C, true );;
gap> SetCommutativeSemiringOfLinearCategory( C, Rationals );;
gap> a := CreateCapCategoryObjectWithAttributes( C );;
gap> coords := TestDualNumberCoordinates;;
gap> mor := row -> CreateCapCategoryMorphismWithAttributes( C, a, a, coords, row );;
gap> AddIsEqualForObjects( C, ReturnTrue );;
gap> AddSetOfObjectsOfCategory( C, cat -> [ a ] );;
gap> AddIsEqualForMorphisms( C, { cat, f, g } -> coords( f ) = coords( g ) );;
gap> AddIsCongruentForMorphisms( C, { cat, f, g } -> coords( f ) = coords( g ) );;
gap> AddIdentityMorphism( C, { cat, x } -> mor( [ 1, 0 ] ) );;
gap> AddZeroMorphism( C, { cat, x, y } -> mor( [ 0, 0 ] ) );;
gap> AddAdditionForMorphisms( C, { cat, f, g } -> mor( coords( f ) + coords( g ) ) );;
gap> AddAdditiveInverseForMorphisms( C, { cat, f } -> mor( -coords( f ) ) );;
gap> AddMultiplyWithElementOfCommutativeSemiringForMorphisms( C, { cat, r, f } -> mor( r * coords( f ) ) );;
gap> AddBasisOfExternalHom( C, { cat, x, y } -> [ mor( [ 1, 0 ] ), mor( [ 0, 1 ] ) ] );;
gap> AddCoefficientsOfMorphism( C, { cat, f } -> coords( f ) );;
gap> AddPreCompose( C, function( cat, f, g )
>     local x, y;
>     x := coords( f );
>     y := coords( g );
>     return mor( [ x[1] * y[1], x[1] * y[2] + x[2] * y[1] ] );
> end );;
gap> Finalize( C );;
gap> Q := SemisimpleQuotient( C );;
gap> CoefficientsOfMorphism( mor( [ 4, 3 ] ) / Q );
[ 4 ]
gap> IsCongruentForMorphisms( mor( [ 4, 3 ] ) / Q, mor( [ 4, 0 ] ) / Q );
true
gap> G := AssociatedGradedCategory( C );;
gap> b := ObjectConstructor( G, a );; l := BasisOfExternalHom( b, b );;
gap> DegreesOfGradedHomBasis( b, b );
[ 0, 1 ]
gap> IsZeroForMorphisms( PreCompose( l[2], l[2] ) );
true
gap> STOP_TEST( "RadicalCategories", 1 );
