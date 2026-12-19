# SPDX-License-Identifier: GPL-2.0-or-later
gap> LoadPackage( "FpLinearCategories", false );;
gap> START_TEST( "SplitAdditiveProjector.tst" );
gap> k := HomalgFieldOfRationals( );;
gap> A := AlgebroidFromDataTables( k[PathCategory( FinQuiver( "q(u,v)[a:u->v]" ) )] );;
gap> D := AdditiveClosure( A );;
gap> u := AsAdditiveClosureObject( A.u );;
gap> v := AsAdditiveClosureObject( A.v );;
gap> l := [ u, v, v ];;
gap> i := j -> InjectionOfCofactorOfDirectSum( D, l, j );;
gap> p := j -> ProjectionInFactorOfDirectSum( D, l, j );;
gap> e := PreCompose( p(1), i(1) ) + PreCompose( p(2), i(2) + 2*i(3) );;
gap> s := SplittingOfIdempotent( e );;
gap> Length( ObjectList( s.summand ) ) = 2 and IsOne( PreCompose( s.inclusion, s.projection ) )
>     and PreCompose( s.projection, s.inclusion ) = e;
true

# In characteristic two I + J on three copies is idempotent with zero diagonal.
gap> k := HomalgRingOfIntegers( 2 );;
gap> A := AlgebroidFromDataTables( k[PathCategory( FinQuiver( "q(u,v)[a:u->v]" ) )] );;
gap> D := AdditiveClosure( A );;
gap> l := ListWithIdenticalEntries( 3, AsAdditiveClosureObject( A.u ) );;
gap> i := j -> InjectionOfCofactorOfDirectSum( D, l, j );;
gap> p := j -> ProjectionInFactorOfDirectSum( D, l, j );;
gap> e := IdentityMorphism( DirectSum( D, l ) ) + PreCompose( Sum( [1..3], p ), Sum( [1..3], i ) );;
gap> s := SplittingOfIdempotent( e );;
gap> Length( ObjectList( s.summand ) ) = 2 and IsOne( PreCompose( s.inclusion, s.projection ) )
>     and PreCompose( s.projection, s.inclusion ) = e;
true
gap> STOP_TEST( "SplitAdditiveProjector.tst", 1 );
