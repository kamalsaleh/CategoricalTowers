# SPDX-License-Identifier: GPL-2.0-or-later
gap> LoadPackage( "FunctorCategories", false );;
gap> START_TEST( "QuaternionDualNumbers.tst" );
gap> ReadPackage( "FunctorCategories", "examples/QuaternionDualNumbers.g" );;
gap> [ Dimension( A ), Dimension( B ), RankOfObject( S( B.X1 ) ), RankOfObject( GS( A.u ) ) ];
[ 32, 8, 4, 8 ]
gap> List( [ 0 .. 4 ], small.dimension );
[ 4, 4, 4, 4, 4 ]
gap> List( [ 0 .. 4 ], large.dimension );
[ 4, 4, 4, 4, 4 ]
gap> IsCongruentForMorphisms( PA, ApplyFunctor( G, small.differential ), large.differential );
true
gap> ForAll( [ small, large ], r -> IsZeroForMorphisms( PreCompose( r.differential, r.differential ) ) );
true
gap> ExtDataOfPeriodicSelfExtension( PB, ZeroMorphism( S, Source( p ) ), p );
fail
gap> STOP_TEST( "QuaternionDualNumbers.tst", 1 );
