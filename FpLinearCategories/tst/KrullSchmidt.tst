# SPDX-License-Identifier: GPL-2.0-or-later
gap> LoadPackage( "FpLinearCategories", false );;
gap> START_TEST( "KrullSchmidt.tst" );

gap> for k in [ HomalgFieldOfRationals( ), HomalgRingOfIntegers( 2 ) ] do
>     C := CategoryOfRows( k );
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
