# SPDX-License-Identifier: GPL-2.0-or-later
gap> LoadPackage( "FunctorCategories", false );;
gap> START_TEST( "ListAlmostSplitSequence" );
gap> k := HomalgFieldOfRationals( );;
gap> m := [ [0,1], [0,0] ];;
gap> A := AlgebroidFromDataTables( [ k, "q(u)[z:u->u]", [ [ [ [], [1] ] ] ], [ [m] ], [ [m] ], true ] );;
gap> C := PreSheaves( A : FinalizeCategory := false );;
gap> chosen := [ ];;
gap> AddAlmostSplitSequenceEndingInOrFail( C, function ( cat, x )
>     if x = Range( chosen[2] ) then
>         return chosen;
>     fi;
>     return fail;
> end );;
gap> Finalize( C );;
gap> Y := YonedaEmbedding( A );;
gap> P := ApplyFunctor( Y, A.u );;
gap> p := 2 * CokernelProjection( C, ApplyFunctor( Y, A.z ) );;
gap> S := Range( p );;
gap> Append( chosen, [ KernelEmbedding( C, p ), p ] );;
gap> pair := AlmostSplitSequenceEndingIn( C, [ P, S ], S );;
gap> pair[2] = p and IsIdenticalObj( Source( pair[1] ), S );
true
gap> IsZeroForMorphisms( C, PreCompose( pair[1], pair[2] ) );
true
gap> AlmostSplitSequenceEndingIn( C, [ S, P ], P );
fail
gap> STOP_TEST( "ListAlmostSplitSequence", 1 );
