# SPDX-License-Identifier: GPL-2.0-or-later
gap> LoadPackage( "FunctorCategories", false );;
gap> START_TEST( "PresheafAlmostSplitSequences" );
gap> k := HomalgFieldOfRationals( );;
gap> A := AlgebroidFromDataTables( k[PathCategory( FinQuiver( "q(u,v)[a:u->v]" ) )] );;
gap> IsAdmissibleAlgebroid( A );
true
gap> C := PreSheaves( A );;
gap> Y := YonedaEmbedding( A );;
gap> U := ApplyFunctor( Y, A.u );; V := ApplyFunctor( Y, A.v );;
gap> W := CokernelObject( C, ApplyFunctor( Y, A.a ) );;
gap> iso := { x, y } -> ForAny( BasisOfExternalHom( x, y ), IsIsomorphism );;
gap> ending := AlmostSplitSequenceEndingInOrFail( W );;
gap> starting := AlmostSplitSequenceStartingInOrFail( U );;
gap> ForAll( [ ending, starting ], pair ->
>     iso( Source( pair[1] ), U ) and iso( Range( pair[1] ), V ) and iso( Range( pair[2] ), W ) and
>     IsIsomorphism( KernelLift( C, pair[2], pair[1] ) ) and not IsSplitEpimorphism( pair[2] ) );
true
gap> [ AlmostSplitSequenceEndingInOrFail( V ), AlmostSplitSequenceStartingInOrFail( V ) ];
[ fail, fail ]
gap> AlmostSplitSequenceEndingInOrFail( Opposite( U ) ) = [ Opposite( starting[2] ), Opposite( starting[1] ) ];
true
gap> AlmostSplitSequenceEndingIn( C, W ) = ending;
true
gap> STOP_TEST( "PresheafAlmostSplitSequences", 1 );
