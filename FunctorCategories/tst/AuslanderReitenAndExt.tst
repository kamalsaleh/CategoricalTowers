# SPDX-License-Identifier: GPL-2.0-or-later
gap> LoadPackage( "FunctorCategories", false );;
gap> START_TEST( "AuslanderReitenAndExt.tst" );
gap> ReadPackage( "FunctorCategories", "examples/AuslanderReitenAndExt.g" );;
gap> Length( L ) = 5 and NumberOfMorphisms( Q ) = 4;
true
gap> List( [0..3], n -> Sum( List( ext( n ), Sum ) ) );
[ 3, 2, 1, 0 ]
gap> ext( 2 )[3][1];
1
gap> nonsplit := pair -> IsMonomorphism( pair[1] ) and IsEpimorphism( pair[2] )
>     and not IsSplitEpimorphism( pair[2] ) and IsZeroForMorphisms( PreCompose( pair[1], pair[2] ) )
>     and dimvec( Range( pair[1] ) ) = dimvec( Source( pair[1] ) ) + dimvec( Range( pair[2] ) );;
gap> ForAll( [ alpha, beta, ar ], nonsplit );
true
gap> IsProjective( Source( differential ) ) and IsProjective( Range( differential ) );
true
gap> ForAll( L, M -> IsProjective( M ) or
>     dimvec( AuslanderReitenTranslate( C, M ) ) = dimvec( AuslanderReitenTranslate( C, L, M ) ) );
true
gap> AlmostSplitSequenceEndingIn( C, S[1] ) = fail and AuslanderReitenTranslate( C, S[1] ) = fail;
true

# Check AR duality independently on every pair. Quotient Hom(N,tau M)
# by the span of the maps factoring through indecomposable injectives.
gap> costable_dimension := function ( N, T )
>     local d, through, maps;
>     d := Length( BasisOfExternalHom( C, N, T ) );
>     through := I -> List( Cartesian( BasisOfExternalHom( C, N, I ),
>         BasisOfExternalHom( C, I, T ) ), pair -> PreCompose( C, pair[1], pair[2] ) );
>     maps := Concatenation( List( IndecomposableInjectiveObjects( C ), through ) );
>     if d = 0 or IsEmpty( maps ) then
>         return d;
>     fi;
>     return d - RankMat( List( maps, f -> CoefficientsOfMorphism( C, f ) ) );
> end;;
gap> ForAll( Filtered( L, M -> not IsProjective( M ) ), M -> ForAll( L, N ->
>     costable_dimension( N, AuslanderReitenTranslate( C, M ) ) =
>     DimensionOfExtByProjectiveCovers( C, M, N, 1 ) ) );
true

# Compare both dimension shifts with the cover calculation in every degree.
gap> exact := function( maps )
>     local i;
>     if not IsMonomorphism( maps[1] ) or not IsEpimorphism( Last( maps ) ) then
>         return false;
>     fi;
>     for i in [ 2 .. Length( maps ) ] do
>         if not IsZeroForMorphisms( PreCompose( maps[i-1], maps[i] ) ) or
>            not IsEpimorphism( KernelLift( maps[i], maps[i-1] ) ) then
>             return false;
>         fi;
>     od;
>     return true;
> end;;
gap> compare := function( C, X, Y, n )
>     local d;
>     d := DimensionOfExtByProjectiveCovers( C, X, Y, n );
>     return DimensionOfExt( C, X, Y, n ) = d and
>         Length( BasisOfExtByProjectives( C, X, Y, n ) ) = d and
>         Length( BasisOfExtByInjectives( C, X, Y, n ) ) = d and
>         Length( BasisOfExt( C, X, Y, n ) ) = d;
> end;;
gap> ForAll( Cartesian( S, S, [0..3] ), p -> compare( C, p[1], p[2], p[3] ) );
true
gap> Length( xi ) = 3 and exact( xi ) and Source( xi[1] ) = S[1] and Range( xi[3] ) = S[3];
true
gap> exact( BasisOfExt( Opposite( S[1] ), Opposite( S[3] ), 2 )[1] );
true

# The length-two module over k[z]/(z^4) has two independent self-extensions.
# Only the socle line gives the almost split sequence.
gap> m := [ [0,1,0,0], [0,0,1,0], [0,0,0,1], [0,0,0,0] ];;
gap> A := AlgebroidFromDataTables( [ k, "q(u)[z:u->u]", [ [ [ [], [1], [1,1], [1,1,1] ] ] ], [ [m] ], [ [m] ], true, fail ] );;
gap> C := PreSheaves( A );;
gap> L := IndecomposableObjectsByAuslanderReiten( C, 4 );;
gap> rank := M -> RankOfObject( M( A.u ) );;
gap> SortedList( List( L, rank ) );
[ 1, 2, 3, 4 ]
gap> M := First( L, X -> rank( X ) = 2 );;
gap> List( [0..3], n -> DimensionOfExtByProjectiveCovers( C, M, M, n ) );
[ 2, 2, 2, 2 ]
gap> ForAll( [0..3], n -> compare( C, M, M, n ) );
true
gap> ForAll( BasisOfExt( C, M, M, 3 ), maps -> Length( maps ) = 4 and exact( maps ) );
true
gap> b := BasisOfExtOneByProjectiveCover( C, M, M );;
gap> Length( b ) = 2 and ForAll( b, nonsplit );
true
gap> ar := AlmostSplitSequenceEndingIn( C, M );;
gap> SortedList( List( IndecomposableSummandsOfObject( Source( ar[2] ) ), rank ) );
[ 1, 3 ]
gap> ForAll( L, X -> ForAll( BasisOfExternalHom( C, X, M ),
>     f -> IsIsomorphism( f ) or IsLiftable( C, f, ar[2] ) ) );
true

# Bound the search on a representation-infinite Kronecker quiver.
gap> A := AlgebroidFromDataTables( k[PathCategory( FinQuiver( "q(u,v)[a:u->v,b:u->v]" ) )] );;
gap> IsAdmissibleAlgebroid( A );
true
gap> C := PreSheaves( A );;
gap> IndecomposableObjectsByAuslanderReiten( C, 2 ) = fail;
true
gap> STOP_TEST( "AuslanderReitenAndExt.tst", 1 );
