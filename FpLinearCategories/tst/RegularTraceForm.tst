# SPDX-License-Identifier: GPL-2.0-or-later
gap> START_TEST( "RegularTraceForm" );
gap> LoadPackage( "FpLinearCategories", false );;
gap> # Quaternion (-1,b) over Q(t), t^2=d. The regular matrices below
gap> # realize i^2=-1, j^2=b, ij=-ji, and include the central generator t.
gap> algebra := function( d, useGenerator )
>     local t, b, u, i, j, A;
>     t := [ [ 0, 1 ], [ d, 0 ] ];
>     u := IdentityMat( 2 );
>     if useGenerator then
>         b := t;
>     else
>         b := u;
>     fi;
>     i := KroneckerProduct( DiagonalMat( [ 1, -1 ] ),
>         KroneckerProduct( [ [ 0, 1 ], [ -1, 0 ] ], u ) );
>     j := KroneckerProduct( [ [ 0, 1 ], [ 0, 0 ] ], IdentityMat( 4 ) )
>        + KroneckerProduct( [ [ 0, 0 ], [ 1, 0 ] ], KroneckerProduct( u, b ) );
>     A := AlgebraWithOne( Rationals, [ i, j, KroneckerProduct( IdentityMat( 4 ), t ) ] );
>     return rec( algebra := A, center := Centre( A ), degree := 2 );
> end;;
gap> cases := [ algebra( 2, true ), algebra( 2, false ), algebra( -1, false ) ];;
gap> List( cases, SignatureOfRegularTraceForm );
[ [ 4, 4 ], [ 6, 2 ], [ 4, 4 ] ]
gap> # The same signature (4,4) can mean one real ramification or no real places.
gap> List( cases, SchurIndexOfSimpleComponent );
[ 2, fail, fail ]
gap> STOP_TEST( "RegularTraceForm" );
