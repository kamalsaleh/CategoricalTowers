# SPDX-License-Identifier: GPL-2.0-or-later
#@local k, A, D, u, v, B, C, a, b, x, d, q, e, s
gap> LoadPackage( "FpLinearCategories", false );;
gap> START_TEST( "PartialVertexSplitting.tst" );

# Orthogonal vertices with endomorphism rings Q and M2(Q).
gap> k := HomalgFieldOfRationals( );;
gap> A := AlgebroidFromDataTables( k[PathCategory( FinQuiver( "q(u,v)[]" ) )] );;
gap> D := AdditiveClosure( A );;
gap> u := AsAdditiveClosureObject( A.u );; v := AsAdditiveClosureObject( A.v );;
gap> B := AlgebroidFromDataTables( DataTablesOfLinearCategory( D, [ u, DirectSum( D, [ v, v ] ) ] ) );;
gap> C := AdditiveClosure( B );;
gap> a := AsAdditiveClosureObject( B.X1 );; b := AsAdditiveClosureObject( B.X2 );;
gap> [ CanCompute( C, "IdempotentSplitting" ), CanCompute( C, "IdempotentSplittingOrFail" ) ];
[ false, true ]
gap> x := DirectSum( C, [ a, a, a ] );;
gap> d := KrullSchmidtDecompositionOfObjectOrFail( C, x );;
gap> List( d[1], Source ) = [ a, a, a ] and
>     IsCompleteFamilyOfPrimitiveOrthogonalIdempotentsOrFail( x, ListN( d[2], d[1], { p, i } -> PreCompose( C, p, i ) ) );
true
gap> q := PrimitiveIdempotentsOfIdentity( b )[1];;
gap> [ IdempotentSplittingOrFail( q ), KrullSchmidtDecompositionOfObjectOrFail( b ),
>     KrullSchmidtDecompositionOfObjectOrFail( ZeroObject( C ) ) ];
[ fail, fail, [ [ ], [ ] ] ]

# A good pivot followed by an unsplit residual must discard the prefix.
gap> e := DirectSumFunctorial( C, [ IdentityMorphism( a ), q ] );;
gap> IdempotentSplittingOrFail( C, e );
fail

# The same source admits other splittings.
gap> e := DirectSumFunctorial( C, [ IdentityMorphism( a ), ZeroMorphism( C, b, b ) ] );;
gap> s := IdempotentSplittingOrFail( C, e );;
gap> IsOne( PreCompose( s[1], s[2] ) ) and PreCompose( s[2], s[1] ) = e;
true
gap> STOP_TEST( "PartialVertexSplitting.tst", 1 );
