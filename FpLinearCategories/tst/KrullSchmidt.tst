# SPDX-License-Identifier: GPL-2.0-or-later
gap> LoadPackage( "FpLinearCategories", false );;
gap> START_TEST( "KrullSchmidt.tst" );

# Check both orders of composition and all cross terms.
gap> check_splitting := function ( M )
>     local C, d, i, j, f;
>     C := CapCategory( M );
>     d := KrullSchmidtDecomposition( M );
>     Assert( 0, ForAll( d.summands, IsIndecomposable ) );
>     Assert( 0, IsCongruentForMorphisms( C, Sum( d.idempotents ), IdentityMorphism( C, M ) ) );
>     for i in [ 1 .. Length( d.summands ) ] do
>         Assert( 0, IsCongruentForMorphisms( C, d.idempotents[i],
>             PreCompose( C, d.projections[i], d.embeddings[i] ) ) );
>         for j in [ 1 .. Length( d.summands ) ] do
>             f := PreCompose( C, d.embeddings[i], d.projections[j] );
>             if i = j then
>                 Assert( 0, IsCongruentForMorphisms( C, f, IdentityMorphism( C, d.summands[i] ) ) );
>             else
>                 Assert( 0, IsZeroForMorphisms( C, f ) );
>             fi;
>         od;
>     od;
> end;;
gap> for k in [ HomalgFieldOfRationals( ), HomalgRingOfIntegers( 2 ) ] do
>     C := CategoryOfRows( k );
>     Assert( 0, not IsIndecomposable( 0 / C ) and IsIndecomposable( C, 1 / C ) );
>     Assert( 0, IndecomposableSummands( 0 / C ) = [] );
>     Assert( 0, not IsIndecomposable( 3 / C ) );
>     Assert( 0, List( IndecomposableSummands( C, 3 / C ), RankOfObject ) = [ 1, 1, 1 ] );
>     check_splitting( 3 / C );
>     A := AlgebroidFromDataTables( DataTablesOfLinearCategory( C, [ 2 / C ] ) );
>     es := PrimitiveIdempotentsOfObject( A, A.X1 );
>     Assert( 0, Length( es ) = 2 and Sum( es ) = IdentityMorphism( A, A.X1 ) );
>     Assert( 0, ForAll( es, e -> PreCompose( e, e ) = e ) );
> od;

# Q[t]/(t^2-1) has no nontrivial idempotent among the basis elements.
gap> k := HomalgFieldOfRationals( );;
gap> m := [ [ 0, 1 ], [ 1, 0 ] ];;
gap> A := AlgebroidFromDataTables( [ k, "q(u)[t:u->u]", [ [ [ [], [1] ] ] ], [ [ m ] ], [ [ m ] ] ] );;
gap> Set( PrimitiveIdempotentsOfObject( A.u ), CoefficientsOfMorphism );
[ [ 1/2, -1/2 ], [ 1/2, 1/2 ] ]
gap> STOP_TEST( "KrullSchmidt.tst", 1 );
