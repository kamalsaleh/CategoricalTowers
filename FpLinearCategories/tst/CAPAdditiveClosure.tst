# SPDX-License-Identifier: GPL-2.0-or-later
gap> LoadPackage( "FpLinearCategories", false );;
gap> START_TEST( "CAPAdditiveClosure.tst" );
gap> k := HomalgFieldOfRationals( );;
gap> A := AlgebroidFromDataTables( k[PathCategory( FinQuiver( "q(u,v)[a:u->v]" ) )] );;
gap> D := AdditiveClosure( A );;
gap> u := AsAdditiveClosureObject( A.u );;
gap> v := AsAdditiveClosureObject( A.v );;
gap> l := [ u, v, v ];;
gap> i := j -> InjectionOfCofactorOfDirectSum( D, l, j );;
gap> p := j -> ProjectionInFactorOfDirectSum( D, l, j );;
gap> e := PreCompose( p(1), i(1) ) + PreCompose( p(2), i(2) + 2*i(3) );;
gap> IsKrullSchmidtCategory( D );
true
gap> s := IdempotentSplitting( D, e );;
gap> IsOne( PreCompose( s[1], s[2] ) ) and PreCompose( s[2], s[1] ) = e;
true
gap> List( KrullSchmidtDecompositionOfObject( Source( e ) ), Length );
[ 3, 3 ]
gap> IndecomposableSummandsOfObject( Source( e ) ) = l;
true
gap> KrullSchmidtDecompositionOfObject( ZeroObject( D ) );
[ [ ], [ ] ]
gap> s := IdempotentSplitting( ZeroMorphism( D, u, u ) );;
gap> IsZero( Source( s[1] ) ) and IsOne( PreCompose( s[1], s[2] ) );
true

# A vertex with endomorphism algebra M2(Q) gives no such certificate.
gap> C := CategoryOfRows( k );;
gap> B := AlgebroidFromDataTables( DataTablesOfLinearCategory( C, [ 2 / C ] ) );;
gap> CanCompute( AdditiveClosure( B ), "IdempotentSplitting" );
false
gap> STOP_TEST( "CAPAdditiveClosure.tst", 1 );
