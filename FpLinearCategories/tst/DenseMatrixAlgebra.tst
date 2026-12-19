# SPDX-License-Identifier: GPL-2.0-or-later
gap> LoadPackage( "FpLinearCategories", false );;
gap> START_TEST( "DenseMatrixAlgebra.tst" );

# A change of basis of M_3(Q). All eight nonidentity basis elements and
# all pairwise sums have irreducible characteristic polynomial.
gap> k := HomalgFieldOfRationals( );;
gap> ms := [ [ [ 1, 0, 0 ], [ 0, 1, 0 ], [ 0, 0, 1 ] ],
>   [ [ 10, -3, 1 ], [ 9, 4, -2 ], [ 8, 9, -8 ] ],
>   [ [ 4, -6, 10 ], [ 5, 5, 6 ], [ 4, 2, -1 ] ],
>   [ [ 3, -8, 1 ], [ -5, -9, -9 ], [ -9, -7, -10 ] ],
>   [ [ 3, 0, -2 ], [ 2, 1, -7 ], [ -3, -3, 4 ] ],
>   [ [ 5, -10, -3 ], [ 0, 10, 3 ], [ 5, -5, -10 ] ],
>   [ [ -9, -6, 4 ], [ 1, -9, 5 ], [ 1, -4, 7 ] ],
>   [ [ 5, 4, -9 ], [ 5, -4, -7 ], [ -3, 2, -1 ] ],
>   [ [ 8, 9, 10 ], [ 9, 5, -7 ], [ 6, -1, -3 ] ] ];;
gap> RankMat( List( ms, Flat ) );
9
gap> coords := List( ms, Flat )^-1;;
gap> hom := rec( basis := ms, pivot := 1 );;
gap> tables := FP_LINEAR_TABLES_FROM_BASES( k, [ [ hom ] ], { i, f, g, j } -> Flat( f * g ) * coords );;
gap> A := AlgebroidFromDataTables( tables );;

# The difference ms[4] - ms[9] has characteristic polynomial
# (t + 30)(t^2 - 4t - 62). Its primary projector proves nonlocality.
gap> IsBasicAlgebroid( A );
false

# Check the complete family in the original matrix coordinates.
# Orthogonal rank-one projectors summing to I are necessarily primitive.
gap> es := PrimitiveIdempotentsOfIdentityOrFail( A.X1 );;
gap> images := List( es, e -> Sum( ListN( CoefficientsList( e ), ms, { c, m } -> c * m ) ) );;
gap> List( images, RankMat );
[ 1, 1, 1 ]
gap> Sum( images ) = IdentityMat( 3 );
true
gap> ForAll( images, e -> e * e = e and ForAll( images, f -> e = f or IsZero( e * f ) ) );
true

# In Q^9 the first projector also yields a three-dimensional ideal.
# The action has a kernel, so decomposition must continue recursively.
gap> basis := Concatenation( [ ListWithIdenticalEntries( 9, 1 ), [ 1, 1, 1, 0, 0, 0, 0, 0, 0 ] ], 2 * IdentityMat( 9 ){[ 2, 3, 5, 6, 7, 8, 9 ]} );;
gap> inv := basis^-1;;
gap> product := { i, f, g, j } -> ListN( f, g, { x, y } -> x * y ) * inv;;
gap> hom := rec( basis := basis, pivot := 1 );;
gap> R := AlgebroidFromDataTables( FP_LINEAR_TABLES_FROM_BASES( k, [ [ hom ] ], product ) );;
gap> Length( PrimitiveIdempotentsOfIdentityOrFail( R.X1 ) );
9
gap> STOP_TEST( "DenseMatrixAlgebra.tst", 1 );
