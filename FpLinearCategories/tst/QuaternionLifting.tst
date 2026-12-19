# SPDX-License-Identifier: GPL-2.0-or-later
gap> LoadPackage( "FpLinearCategories", false );;
gap> START_TEST( "QuaternionLifting.tst" );

# H_Q x Q[epsilon]/(epsilon^2). The two projected lifts t and t^2
# of (0,1) differ by a nonzero radical element.
gap> k := HomalgFieldOfRationals( );;
gap> ii := [ [0,1,0,0], [-1,0,0,0], [0,0,0,-1], [0,0,1,0] ];;
gap> jj := [ [0,0,1,0], [0,0,0,1], [-1,0,0,0], [0,-1,0,0] ];;
gap> t := DirectSumMat( NullMat( 4, 4 ), [ [1,1], [0,1] ] );;
gap> ms := Concatenation( [ IdentityMat(6), t, t^2 ],
>     List( [ ii, jj, ii*jj ], a -> DirectSumMat( a, NullMat( 2, 2 ) ) ) );;
gap> hom := rec( basis := ms, pivot := 1 );;
gap> tables := FP_LINEAR_TABLES_FROM_BASES( k, [ [ hom ] ],
>     { i, f, g, j } -> SolutionMat( List( ms, Flat ), Flat( f*g ) ) );;
gap> A := AlgebroidFromDataTables( tables );;
gap> Dimension( SemisimpleQuotientOfEndomorphismAlgebra( A.X1 ).radical );
1
gap> IsBoundGlobal( "PrimitiveIdempotentsFromWedderburnDecomposition" );
false
gap> es := FP_LINEAR_WEDDERBURN_PROJECTORS_OR_FAIL( A, A.X1 );;
gap> Set( List( es, CoefficientsList ) ) = Set( [ [1,-2,1,0,0,0], [0,2,-1,0,0,0] ] );
true
gap> IsCompleteFamilyOfPrimitiveOrthogonalIdempotentsOrFail( A.X1, es );
true
gap> STOP_TEST( "QuaternionLifting.tst", 1 );
