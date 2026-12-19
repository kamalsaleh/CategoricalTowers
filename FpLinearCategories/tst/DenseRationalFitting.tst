# SPDX-License-Identifier: GPL-2.0-or-later
#@local C, x, wrap, a, n, u, v, f, e, p
gap> LoadPackage( "FpLinearCategories", false );;
gap> START_TEST( "DenseRationalFitting.tst" );

# Conjugate diag(0,...,7) by a transvection I+N with N^2=0.
gap> C := CategoryOfRows( HomalgFieldOfRationals( ) );; x := 8 / C;;
gap> wrap := m -> MorphismConstructor( C, x, HomalgMatrix( m, 8, 8, CommutativeSemiringOfLinearCategory( C ) ), x );;
gap> n := List( [ 1 .. 8 ], i -> ListWithIdenticalEntries( 8, (-1)^i ) );;
gap> u := IdentityMat( 8 ) + n;; v := IdentityMat( 8 ) - n;;
gap> a := DiagonalMat( [ 0 .. 7 ] );;
gap> f := wrap( u * a * v );;
gap> e := wrap( u * DiagonalMat( [ 0, 1, 1, 1, 1, 1, 1, 1 ] ) * v );;
gap> p := FP_LINEAR_FITTING_PROBE( C, f, 4 );;
gap> p[2] = 0 and p[1] = e and IsIdempotent( p[1] );
true
gap> FP_LINEAR_ADAPTIVE_FITTING( C, f, 4 ) = e;
true

# The same spectrum in a sparse basis still admits the solver fallback.
gap> FP_LINEAR_FITTING_PROBE( C, wrap( a ), 4 )[2];
4

# A diagonal plus one off-diagonal entry exceeds sqrt(d) in support
# but is still sparse. The last tested power can be reused.
gap> a := DiagonalMat( [ 1 .. 8 ] );; a[1][2] := 1;;
gap> FP_LINEAR_FITTING_PROBE( C, wrap( a ), 4 )[2];
4
gap> STOP_TEST( "DenseRationalFitting.tst", 1 );
