# SPDX-License-Identifier: GPL-2.0-or-later
gap> LoadPackage( "FunctorCategories", false );;
gap> START_TEST( "AuslanderReitenD4.tst" );

# The positive roots of D4 are the eleven connected thin vectors
# and the highest root, with coefficient two at the central vertex.
gap> k := HomalgFieldOfRationals( );;
gap> A := AlgebroidFromDataTables( k[PathCategory( FinQuiver( "q(u,v,w,z)[a:u->v,b:w->v,c:z->v]" ) )] );;
gap> IsAdmissibleAlgebroid( A );
true
gap> C := PreSheaves( A );;
gap> L := IndecomposableObjectsByAuslanderReiten( C, 12 );;
gap> dimvec := X -> List( [ A.u, A.v, A.w, A.z ], a -> RankOfObject( X( a ) ) );;
gap> thin := Filtered( Tuples( [ 0, 1 ], 4 ), d -> d[2] = 1 or Sum( d ) = 1 );;
gap> SortedList( List( L, dimvec ) ) = Set( Concatenation( thin, [ [ 1, 2, 1, 1 ] ] ) );
true
gap> R := IndecomposablesFromProjectivesOrFail( C, 12 );;
gap> SortedList( List( R, dimvec ) ) = SortedList( List( L, dimvec ) );
true
gap> Q := AuslanderReitenQuiver( C, L );;
gap> [ NumberOfObjects( Q ), NumberOfMorphisms( Q ) ];
[ 12, 15 ]
gap> meshes := MeshRelations( C, L );;
gap> SortedList( List( meshes, r -> Length( r.terms ) ) );
[ 1, 1, 1, 1, 1, 1, 3, 3 ]

# Evaluate the relations in the chosen arrow bases, including the two
# three-term relations at the branch.
gap> arrows := Concatenation( List( L, X -> IrreducibleMorphismsStartingIn( C, L, X ) ) );;
gap> evaluate := word -> Iterated( arrows{word}, { f, g } -> PreCompose( C, f, g ) );;
gap> ForAll( meshes, r -> IsZeroForMorphisms( C, LinearCombinationOfMorphisms( C,
>     L[r.source], List( r.terms, t -> t[1] ), List( r.terms, t -> evaluate( t[2] ) ),
>     L[r.target] ) ) );
true
gap> STOP_TEST( "AuslanderReitenD4.tst", 1 );
