# SPDX-License-Identifier: GPL-2.0-or-later
gap> LoadPackage( "FpLinearCategories", false );;
gap> START_TEST( "AuslanderReiten.tst" );

# The unique indecomposable in finite dimensional vector spaces is projective.
gap> C := CategoryOfRows( HomalgFieldOfRationals( ) );;
gap> line := 1 / C;;
gap> L := [ line ];;
gap> Q := AuslanderReitenQuiver( C, L );;
gap> [ NumberOfObjects( Q ), NumberOfMorphisms( Q ) ];
[ 1, 0 ]
gap> [ IrreducibleMorphismsEndingIn( C, L, line ), IrreducibleMorphismsStartingIn( C, L, line ) ];
[ [ ], [ ] ]
gap> [ AlmostSplitSequenceEndingIn( C, L, line ), AuslanderReitenTranslate( C, L, line ), MeshRelations( C, L ) ];
[ fail, fail, [ ] ]
gap> STOP_TEST( "AuslanderReiten.tst", 1 );
