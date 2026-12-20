# SPDX-License-Identifier: GPL-2.0-or-later
gap> START_TEST( "RadicalLayerCoordinates" );
gap> LoadPackage( "FpLinearCategories", false );;
gap> k := HomalgFieldOfRationals( );;
gap> m := [ [0,1,0], [0,0,1], [0,0,0] ];;
gap> R := AlgebroidFromDataTables( [ k, "q(t)[z:t->t]", [ [ [ [], [1], [1,1] ] ] ], [ [m] ], [ [m] ], true ] : FinalizeCategory := false );;
gap> AddBasisOfIrreducibleMorphisms( R, { cat, x, y } -> [ 2 * cat.z + PreCompose( cat.z, cat.z ) ] );;
gap> Finalize( R );;
gap> z2 := PreCompose( R.z, R.z );;
gap> List( [0..3], n -> BasisOfRadicalLayerOfExternalHom( R.t, R.t, n ) ) =
>     [ [ IdentityMorphism( R.t ) ], [ 2 * R.z + z2 ], [ z2 ], [] ];
true
gap> CoefficientsOfMorphismModuloNextRadicalPower( R.z, 1 );
[ 1/2 ]
gap> CoefficientsOfMorphismModuloNextRadicalPower( 3 * z2, 2 );
[ 3 ]
gap> CoefficientsOfMorphismModuloNextRadicalPower( IdentityMorphism( R.t ) + R.z, 0 );
[ 1 ]
gap> G := AssociatedGradedAlgebroid( R );;
gap> b := BasesElements( G )[1][1];;
gap> PreCompose( b[2], b[2] ) = 4 * b[3];
true

# Two isomorphic vertices over GF(2) have nonzero off-diagonal layers.
gap> S := AlgebroidFromDataTables( [ HomalgRingOfIntegers( 2 ), "q(t)[z:t->t]", [ [ [ [], [1], [1,1] ] ] ], [ [m] ], [ [m] ], true ] );;
gap> B := AlgebroidFromDataTables( DataTablesOfLinearCategory( S, [ S.t, S.t ] ) );;
gap> bs := BasisOfExternalHom( B.X1, B.X2 );;
gap> List( [0..3], n -> Length( BasisOfRadicalLayerOfExternalHom( B.X1, B.X2, n ) ) );
[ 1, 1, 1, 0 ]
gap> List( [0..2], n -> CoefficientsOfMorphismModuloNextRadicalPower( bs[n+1], n ) ) = [ [ Z(2) ], [ Z(2) ], [ Z(2) ] ];
true
gap> CoefficientsOfMorphismModuloNextRadicalPower( Opposite( bs[3] ), 2 ) = [ Z(2) ];
true
gap> CoefficientsOfMorphismModuloNextRadicalPower( bs[2], 2 );
Error, expected a morphism in the given radical power
gap> STOP_TEST( "RadicalLayerCoordinates", 1 );
