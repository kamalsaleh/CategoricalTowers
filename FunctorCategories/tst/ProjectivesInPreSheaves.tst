# SPDX-License-Identifier: GPL-2.0-or-later
gap> LoadPackage( "FunctorCategories", false );;
gap> START_TEST( "ProjectivesInPreSheaves.tst" );
gap> check_projectives := function ( k )
>     local C, A, D, K, PA, F, Y, J, U, V, e, P, M, i, p, f, S, T, objects, images, d;
>     C := CategoryOfRows( k );
>     A := AlgebroidFromDataTables( DataTablesOfLinearCategory( C, [ 2 / C ] ) );
>     D := AdditiveClosure( A );
>     K := IdempotentCompletion( D );
>     PA := PreSheaves( A );
>     F := EmbeddingFunctorOfProjectivesIntoPreSheaves( A );
>     Assert( 0, IsIdenticalObj( SourceOfFunctor( F ), K ) and IsIdenticalObj( RangeOfFunctor( F ), PA ) );
>     Y := YonedaEmbedding( A );
>     J := EmbeddingFunctorIntoIdempotentCompletion( D );
>     U := AsAdditiveClosureObject( A.X1 );
>     V := ApplyFunctor( J, U );
>     Assert( 0, ApplyFunctor( F, V ) = ApplyFunctor( Y, A.X1 ) );
>     for f in SetOfGeneratingMorphisms( A ) do
>         Assert( 0, IsCongruentForMorphisms( PA, ApplyFunctor( F,
>             ApplyFunctor( J, AsAdditiveClosureMorphism( f ) ) ), ApplyFunctor( Y, f ) ) );
>     od;
>     e := AsAdditiveClosureMorphism( PrimitiveIdempotentsOfIdentity( A.X1 )[1] );
>     P := ObjectConstructor( K, [ U, e ] );
>     M := ApplyFunctor( F, P );
>     Assert( 0, HasIsProjective( M ) and IsProjective( M ) and RankOfObject( M( A.X1 ) ) = 2 );
>     i := ApplyFunctor( F, MorphismConstructor( K, P, e, V ) );
>     p := ApplyFunctor( F, MorphismConstructor( K, V, e, P ) );
>     Assert( 0, IsOne( PreCompose( PA, i, p ) ) );
>     Assert( 0, PreCompose( PA, p, i ) = ApplyFunctor( F, ApplyFunctor( J, e ) ) );
>     objects := [ ZeroObject( K ), P, V, DirectSum( K, [ P, P ] ) ];
>     for S in objects do
>         Assert( 0, IsWellDefined( ApplyFunctor( F, S ) ) and IsOne( ApplyFunctor( F, IdentityMorphism( S ) ) ) );
>         for T in objects do
>             images := List( BasisOfExternalHom( K, S, T ), f -> ApplyFunctor( F, f ) );
>             d := Length( BasisOfExternalHom( PA, ApplyFunctor( F, S ), ApplyFunctor( F, T ) ) );
>             Assert( 0, Length( images ) = d and ForAll( images, IsWellDefined ) );
>             Assert( 0, d = 0 or RankMat( List( images, f -> CoefficientsOfMorphism( PA, f ) ) ) = d );
>             Assert( 0, IsZeroForMorphisms( PA, ApplyFunctor( F, ZeroMorphism( K, S, T ) ) ) );
>         od;
>     od;
> end;;
gap> check_projectives( HomalgFieldOfRationals( ) );
gap> check_projectives( HomalgRingOfIntegers( 2 ) );

# A directed arrow distinguishes the two Hom directions.
gap> k := HomalgFieldOfRationals( );;
gap> A := AlgebroidFromDataTables( k[PathCategory( FinQuiver( "q(u,v)[a:u->v]" ) )] );;
gap> F := EmbeddingFunctorOfProjectivesIntoPreSheaves( A );;
gap> J := EmbeddingFunctorIntoIdempotentCompletion( AdditiveClosure( A ) );;
gap> a := SetOfGeneratingMorphisms( A )[1];;
gap> h := ApplyFunctor( F, ApplyFunctor( J, AsAdditiveClosureMorphism( a ) ) );;
gap> IsCongruentForMorphisms( PreSheaves( A ), h, ApplyFunctor( YonedaEmbedding( A ), a ) );
true
gap> [ Length( BasisOfExternalHom( Source( h ), Range( h ) ) ),
>      Length( BasisOfExternalHom( Range( h ), Source( h ) ) ) ];
[ 1, 0 ]
gap> STOP_TEST( "ProjectivesInPreSheaves.tst", 1 );
