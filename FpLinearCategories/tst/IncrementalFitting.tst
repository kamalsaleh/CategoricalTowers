# SPDX-License-Identifier: GPL-2.0-or-later
#@local state, step, a, b, c
gap> LoadPackage( "FpLinearCategories", false );;
gap> START_TEST( "IncrementalFitting.tst" );

# Unsorted pivots and non-unit leading entries. The dependent row
# must neither change the echelon basis nor corrupt cached coordinates.
gap> state := [ [], [], [] ];;
gap> step := row -> FP_LINEAR_EXTEND_POWER_BASIS( state, row );;
gap> a := Immutable( [ 0, 2, 1 ] );; b := Immutable( [ 3, 5, 2 ] );;
gap> [ step( a ), step( b ), step( 3*a - 2*b ), step( b ) ];
[ fail, fail, [ 3, -2 ], [ 0, 1 ] ]
gap> [ state[1], a, b ];
[ [ 2, 1 ], [ 0, 2, 1 ], [ 3, 5, 2 ] ]
gap> c := Z(5);; state := [ [], [], [] ];;
gap> step( a*c ) = fail and step( b*c ) = fail and step( (3*a - 2*b)*c ) = [ 3, -2 ]*One(c);
true
gap> STOP_TEST( "IncrementalFitting.tst", 1 );
