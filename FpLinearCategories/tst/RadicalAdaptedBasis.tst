# SPDX-License-Identifier: GPL-2.0-or-later
gap> START_TEST( "RadicalAdaptedBasis" );
gap> LoadPackage( "FpLinearCategories", false );;
gap> k := HomalgFieldOfRationals( );;
gap> m := [ [0,1,0], [0,0,1], [0,0,0] ];;
gap> R := AlgebroidFromDataTables( [ k, "q(t)[z:t->t]", [ [ [ [], [1], [1,1] ] ] ], [ [m] ], [ [m] ], true ] : FinalizeCategory := false );;
gap> AddBasisOfIrreducibleMorphisms( R, { cat, x, y } -> [ 2 * cat.z + PreCompose( cat.z, cat.z ) ] );;
gap> Finalize( R );;
gap> z2 := PreCompose( R.z, R.z );;
gap> CoefficientsOfMorphismInRadicalAdaptedBasis( R.z );
[ 0, 1/2, -1/2 ]
gap> List( [ IdentityMorphism( R.t ) + z2, R.z + z2, z2 ], RadicalDegreeOfMorphism );
[ 0, 1, 2 ]
gap> List( RadicalAdaptedBasisOfExternalHom( R.t, R.t ), CoefficientsOfMorphismInRadicalAdaptedBasis ) = IdentityMat( 3 );
true

# Empty intermediate layers must not truncate the filtration.
gap> check := function( field )
>     local A, D, u, v, w, x, y, corner, basis;
>     A := AlgebroidFromDataTables( field[PathCategory( FinQuiver( "q(u,v,w)[a:u->v,b:v->w]" ) )] );
>     D := AdditiveClosure( A );
>     u := AsAdditiveClosureObject( A.u );
>     v := AsAdditiveClosureObject( A.v );
>     w := AsAdditiveClosureObject( A.w );
>     Assert( 0, List( RadicalLayersOfExternalHom( u, w ), Length ) = [ 0, 0, 1 ] );
>     Assert( 0, RadicalDegreeOfMorphism( BasisOfExternalHom( u, w )[1] ) = 2 );
>     if Characteristic( field ) = 0 then
>         x := DirectSum( D, [ u, v ] );
>         y := DirectSum( D, [ v, w ] );
>     else
>         x := u;
>         y := w;
>     fi;
>     corner := CAP_INTERNAL_RADICAL_CORNER( D, x, y );
>     basis := BasisOfRadicalOfExternalHom( D, x, y );
>     Assert( 0, not IsEmpty( basis ) and RankMat( List( corner, CoefficientsOfMorphism ) ) = Length( basis ) );
>     Assert( 0, ForAll( corner, IsInRadical ) );
> end;;
gap> check( k );
gap> check( HomalgRingOfIntegers( 2 ) );
gap> STOP_TEST( "RadicalAdaptedBasis", 1 );
