# SPDX-License-Identifier: GPL-2.0-or-later
gap> LoadPackage( "FunctorCategories", false );;
gap> START_TEST( "MeshExtB2" );
gap> ReadPackage( "FunctorCategories", "examples/ValuedMeshesB2.g" );;
gap> checkMeshExt := function( C, L )
>     local T, Q, D, dims, I, pairs, products, i, block, rows, arrow, coords, change, h, pair, d, e, p, a, b;
>     T := MeshExtComparison( C, L );
>     D := T.category;
>     dims := blocks -> List( blocks, row -> List( row, b -> Length( b.basis ) ) );
>     Assert( 0, dims( T.ext1 ) = [ [0,0,0,0], [2,0,0,0], [0,2,0,0], [0,0,2,0] ] );
>     Assert( 0, dims( T.ext2 ) = [ [0,0,0,0], [0,0,0,0], [2,0,0,0], [0,1,0,0] ] );
>     # Compute Ext independently using arbitrary projective epimorphisms.
>     Assert( 0, List( T.simples, X -> List( T.simples, Y -> DimensionOfExt( D, X, Y, 2 ) ) ) = dims( T.ext2 ) );
>     I := [ 1 .. Length( T.arrows ) ];
>     Q := QuadraticDualComparison( T );
>     pairs := Q.pairs;
>     products := Q.products;
>     Assert( 0, RankOfObject( Range( Q.balance ) ) = 6 );
>     Assert( 0, RankOfObject( Source( Q.orthogonal ) ) = 3 );
>     Assert( 0, IsEqualAsSubobjects( Q.orthogonal, Q.yoneda_kernel ) );
>     Assert( 0, Q.is_isomorphism and RankOfObject( Range( Q.comparison ) ) = 3 );
>     Assert( 0, PreCompose( Q.quotient, Q.comparison ) = Q.multiplication );
>     Assert( 0, RankOfObject( Range( DegreeThreeProjectionOfQuadraticDual( Q ) ) ) = 0 );
>     Assert( 0, ForAll( T.resolutions, d -> IsProjective( Source( d.omega2 ) ) ) );
>     Assert( 0, Length( products ) = 8 );
>     Assert( 0, ForAll( products, p -> p.coordinates = p.mesh_coordinates ) );
>     Assert( 0, Number( products, p -> IsZeroForMorphisms( D, p.representative ) ) = 2 );
>     # Change from the minimal mesh resolution to CAP's chosen Ext basis.
>     arrow := function( h )
>         local i, j, d, b, f;
>         i := T.sources[h];
>         j := T.targets[h];
>         d := T.resolutions[j];
>         b := T.ext1[j][i];
>         f := b.dual_basis[Position( b.indices, h )];
>         return CoefficientsOfExtension( D, T.simples[j], T.simples[i], 1,
>             FC_AR_PUSHOUT( D, d.top, d.omega1, f ) );
>     end;
>     coords := List( I, arrow );
>     change := function( i, f )
>         local d, seq;
>         d := T.resolutions[i+2];
>         seq := FC_AR_PUSHOUT( D, d.cover, d.omega2, f );
>         return CoefficientsOfExtension( D, T.simples[i+2], T.simples[i], 2,
>             [ seq[1], PreCompose( D, seq[2], d.omega1 ), d.top ] );
>     end;
>     for i in [ 1, 2 ] do
>         block := T.ext2[i+2][i];
>         rows := Filtered( products, p -> p.indices = block.indices );
>         Assert( 0, RankMat( List( rows, p -> p.coordinates ) ) = 3-i );
>         Assert( 0, ForAll( rows, p -> IsCongruentForMorphisms( D,
>             p.representative, block.from_dual( p.mesh_coordinates ) ) ) );
>         rows := List( block.dual_basis, f -> change( i, f ) );
>         Assert( 0, RankMat( rows ) = Length( rows ) );
>         for h in PositionsProperty( products, p -> p.indices = block.indices ) do
>             pair := pairs[h];
>             # Check both squares of the comparison independently of the coordinates.
>             d := T.resolutions[i+2];
>             e := T.resolutions[i+1];
>             p := products[h];
>             a := T.ext1[i+1][i];
>             b := T.ext1[i+2][i+1];
>             Assert( 0, IsCongruentForMorphisms( D, PreCompose( D, p.lift, e.top ),
>                 PreCompose( D, d.cover, b.dual_basis[Position( b.indices, pair[2] )] ) ) );
>             Assert( 0, IsCongruentForMorphisms( D, PreCompose( D, p.shifted, e.omega1 ),
>                 PreCompose( D, d.omega2, p.lift ) ) );
>             Assert( 0, IsCongruentForMorphisms( D, p.representative,
>                 PreCompose( D, p.shifted, a.dual_basis[Position( a.indices, pair[1] )] ) ) );
>             Assert( 0, YonedaProduct( D, T.simples{[i+2,i+1,i]}, 1, 1, coords[pair[2]], coords[pair[1]] )
>                 = products[h].mesh_coordinates * rows );
>         od;
>     od;
> end;;
gap> checkMeshExt( C, L );
gap> F := PreSheaves( triangle( HomalgRingOfIntegers( 2 ) ) );;
gap> checkMeshExt( F, representatives( F ) );
gap> STOP_TEST( "MeshExtB2", 1 );
