# SPDX-License-Identifier: GPL-2.0-or-later
gap> LoadPackage( "FpLinearCategories", false );;
gap> START_TEST( "SparseProjectors.tst" );

# No basis element, pairwise sum or difference splits this copy of M_3(Q).
gap> k := HomalgFieldOfRationals( );;
gap> ms := [ [[1, 0, 0], [0, 1, 0], [0, 0, 1]],
> [[-1, -4, 0], [4, -6, -5], [2, -5, -1]],
> [[-3, -5, 2], [0, -6, 3], [-5, -3, 4]],
> [[4, 3, -6], [3, 3, 0], [-6, -3, -6]],
> [[2, 4, -4], [-5, 3, 3], [4, -3, -1]],
> [[-2, 2, 1], [-1, 5, 1], [-2, 3, -5]],
> [[5, -1, 3], [1, 3, 6], [1, -5, -5]],
> [[-4, 1, 0], [2, -2, -4], [0, 2, -2]],
> [[-4, -3, 4], [-3, -6, 1], [3, -4, -2]] ];;
gap> coords := List( ms, Flat )^-1;;
gap> pairs := Combinations( ms, 2 );;
gap> candidates := Concatenation( ms{[2..9]}, List( pairs, Sum ),
> List( pairs, p -> p[1] - p[2] ) );;
gap> Assert( 0, Length( candidates ) = 80 and ForAll( candidates,
> m -> IsIrreducibleRingElement( CharacteristicPolynomial( Rationals, Rationals, m ) ) ) );
gap> hom := rec( basis := ms, pivot := 1 );;
gap> tables := FP_LINEAR_TABLES_FROM_BASES( k, [ [ hom ] ],
> { i, f, g, j } -> Flat( f * g ) * coords );;
gap> A := AlgebroidFromDataTables( tables );;
gap> IsBasicAlgebroid( A );
false
gap> IsLocalEndomorphismRingOrFail( A.X1 );
false
gap> es := PrimitiveIdempotentsOfIdentityOrFail( A.X1 );;
gap> images := List( es, e -> Sum( ListN( CoefficientsList( e ), ms, { c, m } -> c*m ) ) );;
gap> List( images, RankMat );
[ 1, 1, 1 ]
gap> Sum( images ) = IdentityMat( 3 ) and ForAll( images, e ->
>     e*e = e and ForAll( images, f -> e = f or IsZero( e*f ) ) );
true
gap> IsCompleteFamilyOfPrimitiveOrthogonalIdempotentsOrFail( A.X1, es );
true
gap> lifted := FP_LINEAR_PROJECTORS_FROM_BLOCKS_OR_FAIL( A, A.X1, [ ms ] );;
gap> IsCompleteFamilyOfPrimitiveOrthogonalIdempotentsOrFail( A.X1, lifted );
true
gap> STOP_TEST( "SparseProjectors.tst", 1 );
