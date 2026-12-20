# SPDX-License-Identifier: GPL-2.0-or-later
gap> LoadPackage( "FpLinearCategories", false );;
gap> START_TEST( "MinimalDefiningRelations" );
gap> k := HomalgFieldOfRationals( );;
gap> T := k[PathCategory( FinQuiver( "line(p,q,r)[a:p->q,b:q->r]" ) )];;
gap> MinimalSetOfDefiningRelationsOfAlgebroid( AlgebroidFromDataTables( T ) );
[  ]

# The middle quadratic relation kills both of its cubic extensions.
gap> T := k[PathCategory( FinQuiver( "line(a,b,c,d,e)[f:a->b,g:b->c,h:c->d,i:d->e]" ) )];;
gap> m := T.g*T.h;;
gap> A := AlgebroidFromDataTables( T / [ T.f*m, m*T.i, m, -m ] );;
gap> Length( MinimalSetOfDefiningRelationsOfAlgebroid( A ) );
1
gap> MinimalSetOfDefiningRelationsOfAlgebroid( A )[1][4] = [ [ 1, 2 ] ];
true

# Multiplying x^2-y^3 on the right by y and xy on the left by x
# expresses y^4 as a consequence in the ordinary path algebra.
gap> T := k[PathCategory( FinQuiver( "loops(u)[x:u->u,y:u->u]" ) )];;
gap> A := AlgebroidFromDataTables( T / [ T.x^2-T.y^3, T.x*T.y, T.y*T.x, T.y^4 ] );;
gap> R := SetOfDefiningLinearRelationsOfLinearCategory( A );;
gap> S := MinimalSetOfDefiningRelationsOfAlgebroid( A );;
gap> [ Length( R ), Length( S ), ForAll( S, r -> r in R ) ];
[ 4, 3, true ]
gap> SortedList( List( S, r -> SortedList( List( r[4], Length ) ) ) );
[ [ 2 ], [ 2 ], [ 2, 3 ] ]

# With weights 3 and 2, both terms of the mixed-length relation have degree six.
gap> B := AlgebroidFromDataTables( T / [ T.x^2-T.y^3, T.x*T.y, T.y*T.x, T.y^4 ] );;
gap> SetDegreesOfGeneratingMorphisms( B, [ 3, 2 ] );
gap> Set( MinimalSetOfDefiningRelationsOfAlgebroid( B ) ) = Set( S );
true

# A genuinely minimal cubic relation survives over a finite field.
gap> k := HomalgRingOfIntegers( 5 );;
gap> T := k[PathCategory( FinQuiver( "loop(u)[x:u->u]" ) )];;
gap> A := AlgebroidFromDataTables( T / [ T.x^3 ] );;
gap> List( MinimalSetOfDefiningRelationsOfAlgebroid( A ), r -> r[4] );
[ [ [ 0, 0, 0 ] ] ]
gap> STOP_TEST( "MinimalDefiningRelations", 1 );
