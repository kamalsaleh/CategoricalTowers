# SPDX-License-Identifier: GPL-2.0-or-later
gap> LoadPackage( "FpLinearCategories", false );;
gap> START_TEST( "RadicalFiltration.tst" );

# Check the quotient map on all identities and all composable basis pairs.
gap> check_projection := function ( A )
>     local F, Q, obj, s, t, u, f, g, image;
>     F := ProjectionOntoSemisimpleQuotient( A );
>     Q := SemisimpleQuotient( A );
>     image := x -> ApplyFunctor( F, x );
>     Assert( 0, IsIdenticalObj( RangeOfFunctor( F ), Q ) );
>     Assert( 0, IsEmpty( RadicalOfLinearCategory( Q ) ) );
>     Assert( 0, ForAll( RadicalOfLinearCategory( A ), f -> IsZeroForMorphisms( Q, image( f ) ) ) );
>     Assert( 0, Dimension( Q ) + Length( RadicalOfLinearCategory( A ) ) = Dimension( A ) );
>     obj := SetOfObjects( A );
>     for s in obj do
>         Assert( 0, image( IdentityMorphism( A, s ) ) = IdentityMorphism( Q, image( s ) ) );
>         for t in obj do
>             for f in BasisOfExternalHom( A, s, t ) do
>                 for u in obj do
>                     for g in BasisOfExternalHom( A, t, u ) do
>                         Assert( 0, image( PreCompose( A, f, g ) ) = PreCompose( Q, image( f ), image( g ) ) );
>                     od;
>                 od;
>             od;
>         od;
>     od;
> end;;

# R = k[x]/(p^2) for the irreducible p = x^2+1 over Q and x^2+x+1 over GF(2).
# The two isomorphic vertices have four radical blocks of dimension two.
gap> check_extension := function ( k, last )
>     local m, R, A, G, Q;
>     m := [ [0,1,0,0], [0,0,1,0], [0,0,0,1], last ];
>     R := AlgebroidFromDataTables( [ k, "q(u)[x:u->u]", [ [ [ [], [1], [1,1], [1,1,1] ] ] ], [ [m] ], [ [m] ] ] );
>     A := AlgebroidFromDataTables( DataTablesOfLinearCategory( R, [ R.u, R.u ] ) );
>     Assert( 0, not IsSplitAlgebroid( R ) );
>     Assert( 0, List( [0..3], n -> Length( PowerOfRadicalOfLinearCategory( A, n ) ) ) = [16,8,0,0] );
>     Assert( 0, not HasFP_LINEAR_PRIMITIVE_CLASSES( A ) );
>     Q := SemisimpleQuotient( A );
>     G := AssociatedGradedAlgebroid( A );
>     Assert( 0, List( [ A, Q, G ], LoewyLength ) = [ 2, 1, 2 ] );
>     Assert( 0, List( [ A, Q, G ], Dimension ) = [ 16, 8, 16 ] );
>     Assert( 0, DegreesOfBasesElements( G ) = List( [1,2], i -> List( [1,2], j -> [0,0,1,1] ) ) );
>     check_projection( A );
> end;;
gap> k := HomalgFieldOfRationals( );;
gap> check_extension( k, [ -1, 0, -2, 0 ] );
gap> check_extension( HomalgRingOfIntegers( 2 ), [ 1, 0, 1, 0 ] );

# x^2 = y^3, xy = yx = 0, y^4 = 0. The degree-two class of x^2 vanishes.
gap> z := [0,0,0,0,0];; x := [0,1,0,0,0];; y := [0,0,1,0,0];;
gap> yy := [0,0,0,1,0];; yyy := [0,0,0,0,1];;
gap> m := [ [x,yyy,z,z,z], [y,z,yy,yyy,z] ];;
gap> A := AlgebroidFromDataTables( [ k, "q(u)[x:u->u,y:u->u]", [ [ [ [], [1], [2], [2,2], [2,2,2] ] ] ], [m], [m], true ] );;
gap> check_projection( A );
gap> G := AssociatedGradedAlgebroid( A );;
gap> [ LoewyLength( A ), LoewyLength( G ), DegreesOfBasesElements( G )[1][1] ];
[ 4, 4, [ 0, 1, 1, 2, 3 ] ]
gap> b := BasesElements( G )[1][1];;
gap> [ IsZeroForMorphisms( PreCompose( A.x, A.x ) ), IsZeroForMorphisms( PreCompose( b[2], b[2] ) ) ];
[ false, true ]
gap> PreComposeList( G, [ b[3], b[3], b[3] ] ) = b[5];
true

# Empty, zero and semisimple algebroids, including a zero Hom-space.
gap> C := CategoryOfRows( k );;
gap> v := ObjectConstructor( C, 0 );;
gap> for L in [ [], [ v ], [ v, ObjectConstructor( C, 2 ) ] ] do
>     A := AlgebroidFromDataTables( DataTablesOfLinearCategory( C, L ) );
>     check_projection( A );
>     G := AssociatedGradedAlgebroid( A );
>     Assert( 0, Length( SetOfObjects( G ) ) = Length( L ) );
>     Assert( 0, LoewyLength( G ) = LoewyLength( A ) );
>     Assert( 0, ( LoewyLength( A ) = 0 ) = ( Dimension( A ) = 0 ) );
> od;
gap> STOP_TEST( "RadicalFiltration.tst", 1 );
