# SPDX-License-Identifier: GPL-2.0-or-later
gap> LoadPackage( "FpLinearCategories", false );;
gap> START_TEST( "KrullSchmidt.tst" );
gap> IsBoundGlobal( "KrullSchmidtDecomposition" );
false

# Check both orders of composition and all cross terms.
gap> check_splitting := function ( M )
>     local C, d, i, j, f, projectors;
>     C := CapCategory( M );
>     d := KrullSchmidtDecompositionOfObjectOrFail( M );
>     projectors := ListN( d[2], d[1], { p, i } -> PreCompose( p, i ) );
>     Assert( 0, IsCompleteFamilyOfPrimitiveOrthogonalIdempotentsOrFail( M, projectors ) );
>     Assert( 0, ForAll( List( d[1], Source ), IsIndecomposableObject ) );
>     Assert( 0, IsCongruentForMorphisms( C, Sum( projectors ), IdentityMorphism( C, M ) ) );
>     for i in [ 1 .. Length( d[1] ) ] do
>         for j in [ 1 .. Length( d[1] ) ] do
>             f := PreCompose( C, d[1][i], d[2][j] );
>             if i = j then
>                 Assert( 0, IsCongruentForMorphisms( C, f, IdentityMorphism( C, Source( d[1][i] ) ) ) );
>             else
>                 Assert( 0, IsZeroForMorphisms( C, f ) );
>             fi;
>         od;
>     od;
> end;;
gap> for k in [ HomalgFieldOfRationals( ), HomalgRingOfIntegers( 2 ) ] do
>     C := CategoryOfRows( k );
>     Assert( 0, not IsIndecomposableObject( 0 / C ) and IsIndecomposableObject( C, 1 / C ) );
>     Assert( 0, IndecomposableSummandsOfObject( 0 / C ) = [] );
>     Assert( 0, not IsIndecomposableObject( 3 / C ) );
>     Assert( 0, List( IndecomposableSummandsOfObject( C, 3 / C ), RankOfObject ) = [ 1, 1, 1 ] );
>     check_splitting( 3 / C );
>     A := AlgebroidFromDataTables( DataTablesOfLinearCategory( C, [ 2 / C ] ) );
>     es := PrimitiveIdempotentsOfIdentity( A, A.X1 );
>     Assert( 0, Length( es ) = 2 and Sum( es ) = IdentityMorphism( A, A.X1 ) );
>     Assert( 0, ForAll( es, e -> PreCompose( e, e ) = e ) );
> od;

# Q[t]/(t^2-1) has no nontrivial idempotent among the basis elements.
gap> k := HomalgFieldOfRationals( );;
gap> m := [ [ 0, 1 ], [ 1, 0 ] ];;
gap> A := AlgebroidFromDataTables( [ k, "q(u)[t:u->u]", [ [ [ [], [1] ] ] ], [ [ m ] ], [ [ m ] ] ] );;
gap> Set( PrimitiveIdempotentsOfIdentity( A.u ), CoefficientsOfMorphism );
[ [ 1/2, -1/2 ], [ 1/2, 1/2 ] ]
gap> STOP_TEST( "KrullSchmidt.tst", 1 );
