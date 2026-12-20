# SPDX-License-Identifier: GPL-2.0-or-later
gap> LoadPackage( "FpLinearCategories", false );;
gap> START_TEST( "QuaternionSpecies" );

# H[e]/(e^2) has one loop with the regular H-H bimodule.
gap> k := HomalgFieldOfRationals( );;
gap> ii := [ [0,1,0,0], [-1,0,0,0], [0,0,0,-1], [0,0,1,0] ];;
gap> jj := [ [0,0,1,0], [0,0,0,1], [-1,0,0,0], [0,-1,0,0] ];;
gap> ms := List( Cartesian( [ IdentityMat(2), [ [0,1], [0,0] ] ], [ IdentityMat(4), ii, jj, ii*jj ] ),
>     p -> KroneckerProduct( p[1], p[2] ) );;
gap> tables := FP_LINEAR_TABLES_FROM_BASES( k, [ [ rec( basis := ms, pivot := 1 ) ] ],
>     { i, f, g, j } -> SolutionMat( List( ms, Flat ), Flat( f*g ) ) );;
gap> A := AlgebroidFromDataTables( tables );;
gap> S := GabrielSpecies( A );; v := SetOfObjects( S )[1];; a := SetOfMorphisms( S )[1];;
gap> D := ResidueDivisionAlgebra( v );; B := ResidueDivisionAlgebraBasis( v );;
gap> [ Dimension( D ), IsCommutative( D ), Length( IrreducibleMorphismBasis( a ) ), ArrowValuations( S ) ];
[ 4, false, 4, [ [ 1, 1 ] ] ]
gap> s := SourceActionMatrices( a );; t := TargetActionMatrices( a );;
gap> ForAll( s, x -> ForAll( t, y -> x*y = y*x ) );
true
gap> s[2]*s[3] <> s[3]*s[2] and t[2]*t[3] <> t[3]*t[2];
true
gap> ForAll( [1..4], i -> ForAll( [1..4], j ->
>     s[j]*s[i] = Coefficients( B, B[i]*B[j] ) * s and t[i]*t[j] = Coefficients( B, B[i]*B[j] ) * t ) );
true
gap> STOP_TEST( "QuaternionSpecies", 1 );
