# SPDX-License-Identifier: GPL-2.0-or-later
gap> LoadPackage( "FunctorCategories", false );;
gap> START_TEST( "AuslanderReitenAndExt.tst" );
gap> ReadPackage( "FunctorCategories", "examples/AuslanderReitenAndExt.g" );;
gap> List( [0..3], n -> Sum( List( ext( n ), Sum ) ) );
[ 3, 2, 1, 0 ]
gap> ext( 2 )[3][1];
1
gap> nonsplit := pair -> IsMonomorphism( pair[1] ) and IsEpimorphism( pair[2] )
>     and not IsSplitEpimorphism( pair[2] ) and IsZeroForMorphisms( PreCompose( pair[1], pair[2] ) )
>     and dimvec( Range( pair[1] ) ) = dimvec( Source( pair[1] ) ) + dimvec( Range( pair[2] ) );;
gap> ForAll( [ alpha, beta, ar ], nonsplit );
true
gap> IsProjective( Source( differential ) ) and IsProjective( Range( differential ) );
true
gap> AlmostSplitSequenceEndingIn( C, S[1] ) = fail and AuslanderReitenTranslate( C, S[1] ) = fail;
true
gap> STOP_TEST( "AuslanderReitenAndExt.tst", 1 );
