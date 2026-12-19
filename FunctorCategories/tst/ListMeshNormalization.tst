# SPDX-License-Identifier: GPL-2.0-or-later
gap> LoadPackage( "FunctorCategories", false );;
gap> START_TEST( "ListMeshNormalization" );
gap> k := HomalgFieldOfRationals( );;
gap> m := [ [0,1,0], [0,0,1], [0,0,0] ];;
gap> A := AlgebroidFromDataTables( [ k, "q(u)[z:u->u]", [ [ [ [], [1], [1,1] ] ] ], [ [m] ], [ [m] ], true ] );;
gap> C := PreSheaves( A : FinalizeCategory := false );;
gap> objects := [ ];;

# Change just one component of the right almost split map at length two.
gap> AddAlmostSplitSequenceEndingInOrFail( C, function ( cat, x )
>     local maps, p;
>     if x = objects[3] then
>         return fail;
>     fi;
>     maps := IrreducibleMorphismsEndingIn( cat, objects, x );
>     if x = objects[2] then
>         maps := [ 2 * maps[1], maps[2] ];
>     fi;
>     p := UniversalMorphismFromDirectSum( cat, List( maps, Source ), x, maps );
>     return [ KernelEmbedding( cat, p ), p ];
> end );;
gap> Finalize( C );;
gap> Y := YonedaEmbedding( A );;
gap> z := ApplyFunctor( Y, A.z );;
gap> Append( objects, [ CokernelObject( C, z ), CokernelObject( C, PreCompose( z, z ) ), ApplyFunctor( Y, A.u ) ] );
gap> arrows := Concatenation( List( objects, x -> IrreducibleMorphismsStartingIn( C, objects, x ) ) );;
gap> terms := MeshRelations( C, objects )[2].terms;;
gap> Length( terms );
2
gap> IsZeroForMorphisms( C, LinearCombinationOfMorphisms( C, objects[2], List( terms, t -> t[1] ),
>     List( terms, t -> PreComposeList( C, arrows{t[2]} ) ), objects[2] ) );
true
gap> STOP_TEST( "ListMeshNormalization", 1 );
