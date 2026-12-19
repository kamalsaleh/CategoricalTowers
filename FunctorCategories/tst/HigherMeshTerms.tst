# SPDX-License-Identifier: GPL-2.0-or-later
gap> LoadPackage( "FunctorCategories", false );;
gap> START_TEST( "HigherMeshTerms" );

# Choose lifts for the four indecomposables of Q[z]/(z^4).
gap> k := HomalgFieldOfRationals( );;
gap> m := [ [0,1,0,0], [0,0,1,0], [0,0,0,1], [0,0,0,0] ];;
gap> A := AlgebroidFromDataTables( [ k, "q(u)[z:u->u]", [ [ [ [], [1], [1,1], [1,1,1] ] ] ], [ [m] ], [ [m] ], true ] );;
gap> C := PreSheaves( A : FinalizeCategory := false );;
gap> lifts := [ ];;
gap> AddBasisOfIrreducibleMorphisms( C, { cat, x, y } ->
>     lifts[2][Position( lifts[1], x )][Position( lifts[1], y )] );;
gap> Finalize( C );;
gap> Y := YonedaEmbedding( A );;
gap> P := ApplyFunctor( Y, A.u );;
gap> z := ApplyFunctor( Y, A.z );;
gap> L := Concatenation( List( [ 1 .. 3 ], i ->
>     CokernelObject( C, PreComposeList( C, ListWithIdenticalEntries( i, z ) ) ) ), [ P ] );;
gap> T := DataTablesOfLinearCategory( C, L );;
gap> B := AlgebroidFromDataTables( T );;
gap> V := SetOfObjects( B );;
gap> b := List( V, x -> List( V, y -> List( BasisOfIrreducibleMorphisms( x, y ), a ->
>     T[8].embedding_on_morphisms( L[ObjectIndex( x )], a, L[ObjectIndex( y )] ) ) ) );;

# Perturb the inclusion into P by a path of length three.
gap> b[3][4][1] := b[3][4][1] + PreCompose( C, b[3][4][1], z );;
gap> Append( lifts, [ L, b ] );;
gap> terms := MeshRelations( C, L )[3].terms;;
gap> arrows := Concatenation( List( b, Concatenation ) );;
gap> evaluate := ts -> LinearCombinationOfMorphisms( C, L[3], List( ts, t -> t[1] ),
>     List( ts, t -> PreComposeList( C, arrows{t[2]} ) ), L[3] );;
gap> IsZeroForMorphisms( C, evaluate( Filtered( terms, t -> Length( t[2] ) = 2 ) ) );
false
gap> IsZeroForMorphisms( C, evaluate( terms ) );
true
gap> STOP_TEST( "HigherMeshTerms", 1 );
