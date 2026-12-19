# SPDX-License-Identifier: GPL-2.0-or-later
gap> LoadPackage( "FpLinearCategories", false );;
gap> START_TEST( "CategoricalRadical.tst" );

# Distinct isomorphic vertices have a proper off-diagonal radical.
gap> check := function( k )
>     local m, R, A, x, y, basis, op;
>     m := [ [0,1,0], [0,0,1], [0,0,0] ];
>     R := AlgebroidFromDataTables( [ k, "q(u)[x:u->u]", [ [ [ [], [1], [1,1] ] ] ], [ [m] ], [ [m] ], true ] );
>     A := AlgebroidFromDataTables( DataTablesOfLinearCategory( R, [ R.u, R.u ] ) );
>     x := A.X1;
>     y := A.X2;
>     basis := BasisOfExternalHom( A, x, y );
>     Assert( 0, List( basis, IsInRadical ) = [ false, true, true ] );
>     Assert( 0, List( [ 0 .. 3 ], i -> Length( BasisOfRadicalPowerOfExternalHom( x, y, i ) ) ) = [ 3, 2, 1, 0 ] );
>     Assert( 0, not IsInRadicalPower( basis[2], 2 ) and IsInRadicalPower( basis[3], 2 ) );
>     op := BasisOfRadicalPowerOfExternalHom( Opposite( y ), Opposite( x ), 2 );
>     Assert( 0, Length( op ) = 1 and IsInRadicalPower( Opposite( op[1] ), 2 ) );
> end;;
gap> check( HomalgFieldOfRationals( ) );
gap> check( HomalgRingOfIntegers( 2 ) );

# The general table algorithm must respect a supplied radical basis.
gap> k := HomalgFieldOfRationals( );;
gap> m := [ [0,1], [0,0] ];;
gap> A := AlgebroidFromDataTables( [ k, "q(u)[x:u->u]", [ [ [ [], [1] ] ] ], [ [m] ], [ [m] ], true ] : FinalizeCategory := false );;
gap> AddBasisOfRadicalOfExternalHom( A, { cat, a, b } -> [ 2 * BasisOfExternalHom( cat, a, b )[2] ] );
gap> Finalize( A );;
gap> FP_LINEAR_GENERAL_RADICAL_POWERS( A )[1][1][1] = [ 2 * A.x ];
true
gap> STOP_TEST( "CategoricalRadical.tst", 1 );
