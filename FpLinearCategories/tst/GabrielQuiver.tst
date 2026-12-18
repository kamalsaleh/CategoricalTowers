# SPDX-License-Identifier: GPL-2.0-or-later
gap> LoadPackage( "FpLinearCategories", false );
true
gap> START_TEST( "GabrielQuiver.tst" );

# Check all hom dimensions, ranks, identities and composable basis pairs.
gap> check_presentation := function ( A )
>     local B, F, G, check_inverse, objs, s, t, u, basis, images, d, f, g;
>     B := MinimalPresentationOfAlgebroid( A );
>     F := RealizationFunctorOfMinimalPresentation( B );
>     G := InverseOfRealizationFunctorOfMinimalPresentation( B );
>     check_inverse := function ( C, U, V )
>         local x, y, h;
>         for x in SetOfObjects( C ) do
>             Assert( 0, ApplyFunctor( V, ApplyFunctor( U, x ) ) = x );
>             for y in SetOfObjects( C ) do
>                 for h in Concatenation( BasisOfExternalHom( C, x, y ), [ ZeroMorphism( C, x, y ) ] ) do
>                     Assert( 0, ApplyFunctor( V, ApplyFunctor( U, h ) ) = h );
>                 od;
>             od;
>         od;
>     end;
>     check_inverse( A, G, F );
>     check_inverse( B, F, G );
>     objs := SetOfObjects( B );
>     Assert( 0, IsAdmissibleAlgebroid( B ) );
>     Assert( 0, Length( objs ) = Length( SetOfObjects( A ) ) );
>     Assert( 0, List( SetOfGeneratingMorphisms( B ), a -> ApplyFunctor( F, a ) )
>                = MinimalSetOfGeneratingMorphisms( A ) );
>     for s in objs do
>         Assert( 0, IsEqualToIdentityMorphism( ApplyFunctor( F, IdentityMorphism( B, s ) ) ) );
>         for t in objs do
>             basis := BasisOfExternalHom( B, s, t );
>             d := Length( BasisOfExternalHom( A, ApplyFunctor( F, s ), ApplyFunctor( F, t ) ) );
>             Assert( 0, Length( basis ) = d );
>             if d > 0 then
>                 images := List( basis, f -> CoefficientsList( ApplyFunctor( F, f ) ) );
>                 Assert( 0, RowRankOfMatrix( HomalgMatrix( images, d, d, CommutativeSemiringOfLinearCategory( A ) ) ) = d );
>             fi;
>             for f in basis do
>                 for u in objs do
>                     for g in BasisOfExternalHom( B, t, u ) do
>                         Assert( 0, ApplyFunctor( F, PreCompose( B, f, g ) )
>                                    = PreCompose( A, ApplyFunctor( F, f ), ApplyFunctor( F, g ) ) );
>                     od;
>                 od;
>             od;
>         od;
>     od;
> end;;

# The supplied generator x is a unit. The radical is spanned by x - 1.
# Characteristic two also exercises the case where the regular trace vanishes.
gap> for k in [ HomalgFieldOfRationals( ), HomalgRingOfIntegers( 2 ) ] do
>     m := [ [ 0, 1 ], [ -1, 2 ] ];
>     A := AlgebroidFromDataTables( [ k, "q(u)[x:u->u]", [ [ [ [], [1] ] ] ], [ [ m ] ], [ [ m ] ], false, fail ] );
>     Assert( 0, Length( PowerOfArrowIdeal( A, 2 ) ) = 1 );
>     Assert( 0, RadicalOfLinearCategory( A ) = [ A.x - IdentityMorphism( A, A.u ) ] );
>     Assert( 0, PowerOfRadicalOfLinearCategory( A, 2 ) = [] );
>     Assert( 0, NumberOfMorphisms( GabrielQuiver( A ) ) = 1 );
>     check_presentation( A );
> od;

# In GF(4) the scalar of x is not fixed by squaring.
gap> k := HomalgRingOfIntegers( 2, 2 );;
gap> m := [ [ Zero( k ), One( k ) ], [ Z(4)^2, Zero( k ) ] ];;
gap> A := AlgebroidFromDataTables( [ k, "q(u)[x:u->u]", [ [ [ [], [1] ] ] ], [ [ m ] ], [ [ m ] ] ] );;
gap> CoefficientsList( RadicalOfLinearCategory( A )[1] ) = [ Z(4), One( k ) ];
true
gap> check_presentation( A );

# A change of basis is required also in the second radical layer.
gap> k := HomalgFieldOfRationals( );;
gap> m := [ [ 0, 1, 0 ], [ 0, 0, 1 ], [ 1, -3, 3 ] ];;
gap> A := AlgebroidFromDataTables( [ k, "q(u)[x:u->u]", [ [ [ [], [1], [1,1] ] ] ], [ [ m ] ], [ [ m ] ] ] );;
gap> List( [ 0 .. 4 ], i -> Length( PowerOfRadicalOfLinearCategory( A, i ) ) );
[ 3, 2, 1, 0, 0 ]
gap> List( PowerOfRadicalOfLinearCategory( A, 2 ), CoefficientsList );
[ [ 1, -2, 1 ] ]
gap> check_presentation( A );
gap> B := MinimalPresentationOfAlgebroid( A );;
gap> G := InverseOfRealizationFunctorOfMinimalPresentation( B );;
gap> CoefficientsList( ApplyFunctor( G, A.x ) );
[ 1, 1, 0 ]
gap> CoefficientsList( ApplyFunctor( G, PreCompose( A.x, A.x ) ) );
[ 1, 2, 1 ]
gap> SetOfDefiningLinearRelationsOfLinearCategory( B );
[ [ 0, 0, [ 1 ], [ [ 0, 0, 0 ] ] ] ]
gap> List( [ 0 .. 3 ], i -> Length( PowerOfRadicalOfLinearCategory( B, i ) ) );
[ 3, 2, 1, 0 ]

# The arrow e is redundant, but a and b are independent parallel arrows.
gap> L := k[PathCategory( FinQuiver( "q(u,v,w,z)[a:u->v,b:u->v,c:v->w,d:w->z,e:u->w]" ) )];;
gap> A := AlgebroidFromDataTables( L / [ L.e - PreCompose( L, L.a, L.c ) ] );;
gap> Length( SetOfGeneratingMorphisms( A ) );
5
gap> List( [ 0 .. 4 ], i -> Length( PowerOfRadicalOfLinearCategory( A, i ) ) );
[ 13, 9, 5, 2, 0 ]
gap> q := GabrielQuiver( A );;
gap> [ IndicesOfSources( q ), IndicesOfTargets( q ) ];
[ [ 1, 1, 2, 3 ], [ 2, 2, 3, 4 ] ]
gap> check_presentation( A );
gap> SetOfDefiningLinearRelationsOfLinearCategory( MinimalPresentationOfAlgebroid( A ) );
[  ]

# Two different paths represent the same nonzero morphism.
gap> L := k[PathCategory( FinQuiver( "q(u,v,w,z)[a:u->v,b:u->w,c:v->z,d:w->z]" ) )];;
gap> A := AlgebroidFromDataTables( L / [ PreCompose( L, L.a, L.c ) - PreCompose( L, L.b, L.d ) ] );;
gap> check_presentation( A );
gap> B := MinimalPresentationOfAlgebroid( A );;
gap> Length( SetOfDefiningLinearRelationsOfLinearCategory( B ) );
1
gap> List( [ 0 .. 3 ], i -> Length( PowerOfRadicalOfLinearCategory( B, i ) ) );
[ 9, 5, 1, 0 ]

# Isolated vertices and the empty quiver.
gap> A := AlgebroidFromDataTables( [ k, "q(u)[]", [ [ [ [] ] ] ], [ [] ], [ [] ] ] );;
gap> RadicalOfLinearCategory( A );
[  ]
gap> check_presentation( A );
gap> q := FinQuiver( [ "Q", [ 0, [] ], [ 0, [], [], [] ] ] );;
gap> check_presentation( AlgebroidFromDataTables( [ k, q, [], [], [] ] ) );

# All nine positive-length paths were supplied as arrows, including composites.
gap> L := k[PathCategory( FinQuiver( "q(u,v,w,z)[a:u->v,b:u->v,c:v->w,d:w->z]" ) )];;
gap> A := AlgebroidFromDataTables( DataTablesOfLinearCategory( L, [ L.u, L.v, L.w, L.z ] ) );;
gap> Length( SetOfGeneratingMorphisms( A ) );
9
gap> List( [ 0 .. 4 ], i -> Length( PowerOfRadicalOfLinearCategory( A, i ) ) );
[ 13, 9, 5, 2, 0 ]
gap> q := GabrielQuiver( A );;
gap> [ IndicesOfSources( q ), IndicesOfTargets( q ) ];
[ [ 1, 1, 2, 3 ], [ 2, 2, 3, 4 ] ]
gap> check_presentation( A );
gap> SetOfDefiningLinearRelationsOfLinearCategory( MinimalPresentationOfAlgebroid( A ) );
[  ]

# Isolated vertices and the empty quiver.
gap> A := AlgebroidFromDataTables( DataTablesOfLinearCategory( L, [ L.u ] ) );;
gap> RadicalOfLinearCategory( A );
[  ]
gap> check_presentation( A );
gap> check_presentation( AlgebroidFromDataTables( DataTablesOfLinearCategory( L, [] ) ) );
gap> STOP_TEST( "GabrielQuiver.tst", 1 );
