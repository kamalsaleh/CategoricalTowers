# SPDX-License-Identifier: GPL-2.0-or-later
gap> LoadPackage( "FpLinearCategories", false );;
gap> START_TEST( "IdempotentCompletion.tst" );

# M_2(k) has one vertex. Its two primitive projectors split formally.
gap> check_karoubi := function ( k )
>     local C, A, K, emb, U, X, es, P, Q, b, d, B, H, L, V, parts;
>     C := CategoryOfRows( k );
>     A := AlgebroidFromDataTables( DataTablesOfLinearCategory( C, [ 2 / C ] ) );
>     X := A.X1;
>     K := IdempotentCompletion( A );
>     emb := EmbeddingFunctorIntoIdempotentCompletion( A );
>     Assert( 0, IsIdenticalObj( RangeOfFunctor( emb ), K ) );
>     U := ApplyFunctor( emb, X );
>     es := PrimitiveIdempotentsOfIdentity( X );
>     P := ObjectConstructor( K, [ X, es[1] ] );
>     Q := ObjectConstructor( K, [ X, es[2] ] );
>     Assert( 0, IsWellDefined( P ) and IsWellDefined( Q ) and P <> Q );
>     Assert( 0, ObjectDatum( K, P ) = [ X, es[1] ] );
>     Assert( 0, MorphismDatum( K, IdentityMorphism( P ) ) = es[1] );
>     Assert( 0, not IsWellDefined( MorphismConstructor( K, P, IdentityMorphism( X ), P ) ) );
>     Assert( 0, IsZeroForObjects( ZeroObject( K ) ) );
>     Assert( 0, IsEmpty( BasisOfExternalHom( K, P, ZeroObject( K ) ) ) );
>     Assert( 0, IsEmpty( CoefficientsOfMorphism( K, ZeroMorphism( K, P, ZeroObject( K ) ) ) ) );
>     b := BasisOfExternalHom( K, P, Q );
>     Assert( 0, Length( b ) = 1 and IsWellDefined( b[1] ) and IsIsomorphism( b[1] ) );
>     Assert( 0, CoefficientsOfMorphism( K, b[1] ) = [ One( k ) ] );
>     Assert( 0, List( BasisOfExternalHom( K, U, U ), UnderlyingMorphism ) = BasisOfExternalHom( A, X, X ) );
>     d := IdempotentSplittingOrFail( ApplyFunctor( emb, es[1] ) );
>     Assert( 0, Source( d[1] ) = P and IsWellDefined( d[2] ) and IsWellDefined( d[1] ) );
>     Assert( 0, PreCompose( d[1], d[2] ) = IdentityMorphism( P ) );
>     Assert( 0, PreCompose( d[2], d[1] ) = ApplyFunctor( emb, es[1] ) );
>     parts := List( PrimitiveIdempotentsOfIdentity( U ), IdempotentSplitting );
>     Assert( 0, Sum( List( parts, s -> PreCompose( s[2], s[1] ) ) ) = IdentityMorphism( U ) );
>     Assert( 0, Length( parts ) = 2 and ForAll( parts, s -> IsLocalEndomorphismRing( Source( s[1] ) ) ) );
>     B := AlgebroidFromDataTables( DataTablesOfLinearCategory( K, [ P ] ) );
>     Assert( 0, Dimension( B ) = 1 );
>     H := ExtendFunctorToIdempotentCompletions( IdentityFunctor( A ) );
>     Assert( 0, ApplyFunctor( H, P ) = P and ApplyFunctor( H, b[1] ) = b[1] );
>     H := ExtendFunctorFromIdempotentCompletion( emb );
>     Assert( 0, ApplyFunctor( H, P ) = P and ApplyFunctor( H, b[1] ) = b[1] );
>     L := IdempotentCompletion( AdditiveClosure( A ) );
>     V := ApplyFunctor( EmbeddingFunctorIntoIdempotentCompletion( AdditiveClosure( A ) ), AsAdditiveClosureObject( X ) );
>     parts := KrullSchmidtDecompositionOfObjectOrFail( V );
>     Assert( 0, Length( parts[1] ) = 2 );
>     Assert( 0, IsWellDefined( DirectSum( L, List( parts[1], Source ) ) ) );
> end;;
gap> check_karoubi( HomalgFieldOfRationals( ) );
gap> check_karoubi( HomalgRingOfIntegers( 2 ) );

# The extension into rows takes an idempotent to its image.
gap> C := CategoryOfRows( HomalgFieldOfRationals( ) );;
gap> K := IdempotentCompletion( C );;
gap> v := 2 / C;; e := PrimitiveIdempotentsOfIdentity( v )[1];;
gap> IsWellDefined( ObjectConstructor( K, [ v, e + e ] ) );
false
gap> P := ObjectConstructor( K, [ v, e ] );;
gap> S := DirectSum( K, [ P, P ] );;
gap> i := InjectionOfCofactorOfDirectSum( K, [ P, P ], 1 );;
gap> p := ProjectionInFactorOfDirectSum( K, [ P, P ], 1 );;
gap> G := ExtendFunctorFromIdempotentCompletion( IdentityFunctor( C ) );;
gap> List( [ P, S ], X -> RankOfObject( ApplyFunctor( G, X ) ) );
[ 1, 2 ]
gap> PreCompose( ApplyFunctor( G, i ), ApplyFunctor( G, p ) ) = IdentityMorphism( ApplyFunctor( G, P ) );
true
gap> ApplyFunctor( G, PreCompose( p, i ) ) = PreCompose( ApplyFunctor( G, p ), ApplyFunctor( G, i ) );
true
gap> IsZeroForObjects( DirectSum( K, [] ) );
true

# The underlying construction also applies to ordinary categories.
gap> R := PathCategory( FinQuiver( "q(u,v)[a:u->v]" ) );;
gap> F := EmbeddingFunctorIntoIdempotentCompletion( R );;
gap> IsWellDefined( ApplyFunctor( F, R.a ) );
true
gap> STOP_TEST( "IdempotentCompletion.tst", 1 );
