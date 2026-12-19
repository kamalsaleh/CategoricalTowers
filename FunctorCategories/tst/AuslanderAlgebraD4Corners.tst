# SPDX-License-Identifier: GPL-2.0-or-later
gap> LoadPackage( "FunctorCategories", false );;
gap> START_TEST( "AuslanderAlgebraD4Corners.tst" );
gap> k := HomalgFieldOfRationals( );;
gap> A := AlgebroidFromDataTables( k[PathCategory(
>     FinQuiver( "q(u,v,w,z)[a:u->v,b:w->v,c:z->v]" ) )] );;
gap> Assert( 0, IsAdmissibleAlgebroid( A ) );
gap> C := PreSheaves( A );;
gap> L := IndecomposableObjectsByAuslanderReiten( C, 12 );;
gap> M := DirectSum( C, L );;

gap> tables := DataTablesOfLinearCategory( C, [ M ] );;
gap> E12 := AlgebroidFromDataTables( tables );;
gap> es := PrimitiveIdempotentsOfIdentityOrFail( E12.X1 );;
gap> [ Dimension( E12 ), Length( es ), IsCompleteFamilyOfPrimitiveOrthogonalIdempotentsOrFail( E12.X1, es ) ];
[ 56, 12, true ]

# A decomposable vertex suffices to bypass the split-basic radical test.
gap> B := BasicAlgebroid( E12 );;
gap> HasFP_LINEAR_CATEGORY_RADICAL_POWERS_OR_FAIL( E12 );
false
gap> V := SetOfObjects( B );;
gap> [ Length( V ), Dimension( B ), NumberOfMorphisms( GabrielQuiver( B ) ) ];
[ 12, 56, 15 ]
gap> J := EmbeddingFunctorOfBasicAlgebroidIntoIdempotentCompletion( E12 );;
gap> image := f -> UnderlyingMorphism( ApplyFunctor( J, f ) );;
gap> maps := Concatenation( List( V, x -> Concatenation(
>     List( V, y -> BasisOfExternalHom( B, x, y ) ) ) ) );;
gap> RankMat( List( maps, f -> CoefficientsList( image( f ) ) ) );
56
gap> ForAll( maps, f -> ForAll( maps, g ->
>     not IsEqualForObjects( B, Range( f ), Source( g ) ) or
>     image( PreCompose( B, f, g ) ) = PreCompose( E12, image( f ), image( g ) ) ) );
true
gap> STOP_TEST( "AuslanderAlgebraD4Corners.tst", 1 );
