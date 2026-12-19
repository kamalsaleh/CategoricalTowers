# SPDX-License-Identifier: GPL-2.0-or-later
gap> LoadPackage( "FpLinearCategories", false );;
gap> START_TEST( "IrreducibleMorphisms" );
gap> k := HomalgFieldOfRationals( );;
gap> L := k[PathCategory( FinQuiver( "q(u,v,w)[a:u->w,b:u->w,c:u->v,d:v->w]" ) )];;
gap> A := AlgebroidFromDataTables( L );;
gap> es := BasisOfIrreducibleMorphisms( A.u, A.w );;
gap> Length( es );
2
gap> h := PreCompose( A.c, A.d );;
gap> f := 2 * es[1] - es[2] + h;;
gap> CoefficientsOfMorphismModuloRadicalSquare( f );
[ 2, -1 ]
gap> CoefficientsOfMorphismModuloRadicalSquare( Opposite( f ) );
[ 2, -1 ]
gap> CoefficientsOfMorphismModuloRadicalSquare( h );
[ 0, 0 ]

# A different lift and normalization must be honored by the presentation.
gap> m := [ [0,1,0], [0,0,1], [0,0,0] ];;
gap> R := AlgebroidFromDataTables( [ k, "q(t)[z:t->t]", [ [ [ [], [1], [1,1] ] ] ], [ [m] ], [ [m] ], true ] : FinalizeCategory := false );;
gap> AddBasisOfIrreducibleMorphisms( R, { cat, x, y } -> [ 2 * cat.z + PreCompose( cat.z, cat.z ) ] );;
gap> Finalize( R );;
gap> MinimalSetOfGeneratingMorphisms( R ) = [ 2 * R.z + PreCompose( R.z, R.z ) ];
true
gap> CoefficientsOfMorphismModuloRadicalSquare( R.z );
[ 1/2 ]
gap> R2 := AlgebroidFromDataTables( [ HomalgRingOfIntegers( 2 ), "q(t)[z:t->t]", [ [ [ [], [1], [1,1] ] ] ], [ [m] ], [ [m] ], true ] );;
gap> B := AlgebroidFromDataTables( DataTablesOfLinearCategory( R2, [ R2.t, R2.t ] ) );;
gap> bs := BasisOfExternalHom( B.X1, B.X2 );;
gap> CoefficientsOfMorphismModuloRadicalSquare( bs[2] + bs[3] ) = [ Z(2) ];
true
gap> CoefficientsOfMorphismModuloRadicalSquare( bs[1] );
Error, expected a radical morphism
gap> C := AdditiveClosure( R );;
gap> x := AdditiveGenerators( C )[1];;
gap> y := DirectSum( C, [ x, x ] );;
gap> reps := BasisOfIrreducibleMorphisms( y, y );;
gap> Length( reps );
4
gap> List( reps, CoefficientsOfMorphismModuloRadicalSquare ) = IdentityMat( 4 );
true
gap> STOP_TEST( "IrreducibleMorphisms", 1 );
