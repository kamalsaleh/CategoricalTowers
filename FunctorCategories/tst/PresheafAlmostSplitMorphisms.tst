# SPDX-License-Identifier: GPL-2.0-or-later
gap> LoadPackage( "FunctorCategories", false );;
gap> START_TEST( "PresheafAlmostSplitMorphisms" );
gap> k := HomalgFieldOfRationals( );;
gap> A := AlgebroidFromDataTables( k[PathCategory( FinQuiver( "q(u,v)[a:u->v]" ) )] );;
gap> IsAdmissibleAlgebroid( A );
true
gap> C := PreSheaves( A );;
gap> Y := YonedaEmbedding( A );;
gap> U := ApplyFunctor( Y, A.u );; V := ApplyFunctor( Y, A.v );;
gap> W := CokernelObject( C, ApplyFunctor( Y, A.a ) );;
gap> iso := { x, y } -> ForAny( BasisOfExternalHom( x, y ), IsIsomorphism );;

# The middle interval is both projective and injective.
gap> r := MinimalRightAlmostSplitMorphism( V );;
gap> l := MinimalLeftAlmostSplitMorphism( V );;
gap> IsMonomorphism( r ) and not IsSplitEpimorphism( r ) and iso( Source( r ), U );
true
gap> IsEpimorphism( l ) and not IsSplitMonomorphism( l ) and iso( Range( l ), W );
true
gap> IsZeroForMorphisms( PreCompose( r, l ) );
true
gap> IsZeroForObjects( Source( MinimalRightAlmostSplitMorphism( U ) ) );
true
gap> IsZeroForObjects( Range( MinimalLeftAlmostSplitMorphism( W ) ) );
true
gap> MinimalRightAlmostSplitMorphism( W ) = AlmostSplitSequenceEndingInOrFail( W )[2];
true
gap> MinimalLeftAlmostSplitMorphism( U ) = AlmostSplitSequenceStartingInOrFail( U )[1];
true
gap> MinimalRightAlmostSplitMorphism( Opposite( V ) ) = Opposite( l );
true
gap> STOP_TEST( "PresheafAlmostSplitMorphisms", 1 );
