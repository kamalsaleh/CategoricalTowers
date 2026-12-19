# SPDX-License-Identifier: GPL-2.0-or-later
#! @BeginChunk QuaternionMorita
#! Represent the Hamilton quaternions on their four-dimensional rational
#! regular module and form two by two block matrices.
#! @Example
LoadPackage( "FpLinearCategories", false );;
k := HomalgFieldOfRationals( );;
ii := [ [0,1,0,0], [-1,0,0,0], [0,0,0,-1], [0,0,1,0] ];;
jj := [ [0,0,1,0], [0,0,0,1], [-1,0,0,0], [0,-1,0,0] ];;
base := [ IdentityMat(2), [ [0,1], [0,0] ], [ [0,0], [1,0] ], [ [0,0], [0,1] ] ];;
ms := List( Cartesian( base, [ IdentityMat(4), ii, jj, ii*jj ] ), p -> KroneckerProduct( p[1], p[2] ) );;
hom := rec( basis := ms, pivot := 1 );;
tables := FP_LINEAR_TABLES_FROM_BASES( k, [ [ hom ] ],
    { i, f, g, j } -> SolutionMat( List( ms, Flat ), Flat( f*g ) ) );;
A := AlgebroidFromDataTables( tables );;
B := BasicAlgebroid( A );;
[ Dimension( A ), Dimension( B ), IsBasicAlgebroid( B ), IsSplitAlgebroid( B ) ];
#! [ 16, 4, true, false ]
#! @EndExample
#! The regular projective becomes two copies of the basic projective.
#! Matrix entries belong to the quaternion corner. Recover a morphism
#! by composing with the chosen projections and inclusions.
#! @Example
D := FunctorToAdditiveClosureOfBasicAlgebroid( A );;
ObjectList( ApplyFunctor( D, A.X1 ) ) = [ B.X1, B.X1 ];
#! true
arrows := BasisOfExternalHom( A, A.X1, A.X1 );;
recover := m -> MorphismFromBasicProjectiveMatrix( A, A.X1, m, A.X1 );;
ForAll( arrows, a -> recover( ApplyFunctor( D, a ) ) = a );
#! true
#! @EndExample
#! @EndChunk
