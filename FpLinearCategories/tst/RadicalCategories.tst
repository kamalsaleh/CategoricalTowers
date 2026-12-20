# SPDX-License-Identifier: GPL-2.0-or-later
gap> LoadPackage( "FpLinearCategories", false );;
gap> START_TEST( "RadicalCategories" );
gap> check := function( k )
>     local A, C, u, v, w, f, g, n, P, Q, image, h, G, a, b, c, i, p;
>     A := AlgebroidFromDataTables( k[PathCategory( FinQuiver( "q(u,v,w)[a:u->v,b:v->w]" ) )] );
>     C := AdditiveClosure( A );
>     u := AsAdditiveClosureObject( A.u );
>     v := AsAdditiveClosureObject( A.v );
>     w := AsAdditiveClosureObject( A.w );
>     f := BasisOfExternalHom( u, v )[1];
>     g := BasisOfExternalHom( v, w )[1];
>     for n in [ 1 .. 3 ] do
>         P := ProjectionOntoRadicalPowerQuotient( C, n );
>         Q := RadicalPowerQuotient( C, n );
>         image := x -> ApplyFunctor( P, x );
>         h := image( PreCompose( f, g ) );
>         Assert( 0, IsIdenticalObj( Q, RangeOfFunctor( P ) ) );
>         Assert( 0, IsCongruentForMorphisms( h, PreCompose( image( f ), image( g ) ) ) );
>         Assert( 0, IsZeroForMorphisms( h ) = (n <= 2) and IsZeroForMorphisms( image( f ) ) = (n = 1) );
>         Assert( 0, IsEmpty( CoefficientsOfMorphism( h ) ) = (n <= 2) );
>         Assert( 0, IsCongruentForMorphisms( image( IdentityMorphism( u ) ), IdentityMorphism( image( u ) ) ) );
>     od;
>     Assert( 0, IsIdenticalObj( RadicalPowerQuotient( C, 1 ), SemisimpleQuotient( C ) ) );
>     Assert( 0, IsIdenticalObj( ProjectionOntoRadicalPowerQuotient( C, 1 ), ProjectionOntoSemisimpleQuotient( C ) ) );
>     G := AssociatedGradedCategory( C );
>     a := ObjectConstructor( G, u );
>     b := ObjectConstructor( G, v );
>     c := ObjectConstructor( G, w );
>     Assert( 0, DegreesOfGradedHomBasis( a, c ) = [ 2 ] );
>     h := PreCompose( BasisOfExternalHom( a, b )[1], BasisOfExternalHom( b, c )[1] );
>     Assert( 0, h = BasisOfExternalHom( a, c )[1] and RadicalDegreeOfMorphism( h ) = 2 );
>     Assert( 0, IsWellDefined( h ) and IsZeroForMorphisms( ZeroMorphism( c, a ) ) );
>     i := InjectionOfCofactorOfDirectSum( G, [ a, b ], 1 );
>     p := ProjectionInFactorOfDirectSum( G, [ a, b ], 1 );
>     Assert( 0, PreCompose( i, p ) = IdentityMorphism( a ) );
> end;;
gap> k := HomalgFieldOfRationals( );;
gap> check( k );
gap> check( HomalgRingOfIntegers( 2 ) );

# Compare all products for x^2 = y^3, xy = yx = 0, y^4 = 0.
gap> z := [0,0,0,0,0];; x := [0,1,0,0,0];; y := [0,0,1,0,0];;
gap> yy := [0,0,0,1,0];; yyy := [0,0,0,0,1];;
gap> m := [ [x,yyy,z,z,z], [y,z,yy,yyy,z] ];;
gap> A := AlgebroidFromDataTables( [ k, "q(u)[x:u->u,y:u->u]", [ [ [ [], [1], [2], [2,2], [2,2,2] ] ] ], [m], [m], true ] );;
gap> G := AssociatedGradedCategory( A );; B := AssociatedGradedAlgebroid( A );;
gap> a := SetOfObjects( G )[1];; b := SetOfObjects( B )[1];;
gap> DegreesOfGradedHomBasis( a, a );
[ 0, 1, 1, 2, 3 ]
gap> l := BasisOfExternalHom( a, a );; r := BasisOfExternalHom( b, b );;
gap> products := L -> List( L, f -> List( L, g -> CoefficientsOfMorphism( PreCompose( f, g ) ) ) );;
gap> products( l ) = products( r );
true
gap> IsZeroForMorphisms( PreCompose( l[2], l[2] ) ) and not IsZeroForMorphisms( PreCompose( A.x, A.x ) );
true
gap> PreCompose( l[1] + l[2] + l[3], l[2] + 2*l[3] ) = l[2] + 2*l[3] + 2*l[4];
true
gap> IsFpAlgebroidFromDataTables( RadicalPowerQuotient( A, 1 ) );
true
gap> RadicalPowerQuotient( A, 0 );
Error, the radical exponent must be positive
gap> STOP_TEST( "RadicalCategories", 1 );
