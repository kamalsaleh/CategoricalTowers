# SPDX-License-Identifier: GPL-2.0-or-later
#@local k, A, D, u, v, ideal, Q, T, d, ids, entry, f, w, s
gap> LoadPackage( "FpLinearCategories", false );;
gap> START_TEST( "QuotientDecomposition.tst" );

# In the additive closure of u -> v, maps factoring through sums of v
# are exactly the matrices whose u-to-u block vanishes.
gap> k := HomalgFieldOfRationals( );;
gap> A := AlgebroidFromDataTables( k[PathCategory( FinQuiver( "q(u,v)[a:u->v]" ) )] );;
gap> D := AdditiveClosure( A );;
gap> u := AsAdditiveClosureObject( A.u );;
gap> v := AsAdditiveClosureObject( A.v );;
gap> ideal := f -> ForAll( MorphismMatrix( f ), row -> ForAll( row, g ->
>     Source( g ) <> A.u or Range( g ) <> A.u or IsZeroForMorphisms( A, g ) ) );;
gap> Q := QuotientCategory( rec( underlying_category := D, name := "kill v",
>     congruence_func := ideal, nr_arguments_of_congruence_func := 1 ) );;
gap> T := DirectSum( D, [ v, u, v, u ] ) / Q;;
gap> [ IsAdditiveCategory( Q ), IsZeroForObjects( v / Q ), IsZeroForObjects( u / Q ) ];
[ true, true, false ]
gap> d := KrullSchmidtDecompositionFromAmbientCategory( T );;
gap> Length( d.summands ) = 2 and ForAll( d.summands, x -> IsEqualForObjects( Q, x, u / Q ) );
true
gap> ids := [ 1, 2 ];;
gap> entry := { i, j } -> PreCompose( Q, d.embeddings[i], d.projections[j] );;
gap> ForAll( ids, i -> ForAll( ids, j ->
>     ( i = j and IsCongruentForMorphisms( Q, entry( i, j ), IdentityMorphism( d.summands[i] ) ) )
>     or ( i <> j and IsZeroForMorphisms( Q, entry( i, j ) ) ) ) );
true
gap> IsCongruentForMorphisms( Q, Sum( d.idempotents ), IdentityMorphism( T ) )
>     and ForAll( ids, i -> IsCongruentForMorphisms( Q, d.idempotents[i],
>         PreCompose( Q, d.projections[i], d.embeddings[i] ) ) );
true
gap> KrullSchmidtDecompositionFromAmbientCategory( Q, v / Q ).summands;
[ ]

# The representative acts by two on a killed summand.
gap> f := DirectSumFunctorial( D, [ IdentityMorphism( u ), 2 * IdentityMorphism( v ), ZeroMorphism( D, u, u ) ] );;
gap> T := Source( f ) / Q;;
gap> w := MorphismConstructor( Q, T, f, T );;
gap> [ IsIdempotent( f ), IsIdempotent( w ) ];
[ false, true ]
gap> s := IdempotentSplitting( Q, w );;
gap> IsOne( PreCompose( s[1], s[2] ) ) and IsCongruentForMorphisms( Q, PreCompose( s[2], s[1] ), w );
true
gap> STOP_TEST( "QuotientDecomposition.tst", 1 );
