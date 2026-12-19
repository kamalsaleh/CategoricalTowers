# SPDX-License-Identifier: GPL-2.0-or-later
gap> LoadPackage( "FunctorCategories", false );;
gap> START_TEST( "AuslanderReitenA3.tst" );
gap> ReadPackage( "FunctorCategories", "examples/AuslanderReitenA3.g" );;
gap> List( L, dimvec ) = dims and ForAll( L, IsIndecomposableObject );
true
gap> [ Dimension( B ), List( [ 1 .. 4 ], n -> Length( PowerOfRadicalOfLinearCategory( B, n ) ) ) ];
[ 15, [ 9, 3, 0, 0 ] ]
gap> edges = [ [1,4], [2,5], [4,2], [4,6], [5,3], [6,5] ] and List( arrows, ends ) = edges;
true
gap> ForAll( maps, f -> IsWellDefined( f ) and not IsZeroForMorphisms( C, f ) );
true
gap> meshes;
[ [ 2, 1, [ 4 ], [ 1 ] ], [ 3, 2, [ 5 ], [ 1 ] ], [ 5, 4, [ 2, 6 ], [ 1, -1 ] ] ]
gap> ForAll( [ 1 .. Length( tau ) ], r -> IsIsomorphism( isos[r] ) and
>     IsMonomorphism( left[r] ) and IsEpimorphism( right[nonproj[r]] ) and
>     not IsSplitEpimorphism( right[nonproj[r]] ) and
>     IsZeroForMorphisms( C, PreCompose( C, left[r], right[nonproj[r]] ) ) );
true
gap> List( L, M -> AuslanderReitenTranslate( C, L, M ) ) = [ fail, L[1], L[2], fail, L[4], fail ];
true
gap> List( MeshRelations( C, L ), r -> [ r.source, r.target, r.terms ] );
[ [ 1, 2, [ [ 1, [ 1, 3 ] ] ] ], [ 2, 3, [ [ 1, [ 2, 5 ] ] ] ],
  [ 4, 5, [ [ 1, [ 3, 2 ] ], [ -1, [ 4, 6 ] ] ] ] ]
gap> List( L, M -> IrreducibleMorphismsEndingIn( C, L, M ) ) = List( indices, incoming );
true
gap> STOP_TEST( "AuslanderReitenA3.tst", 1 );
