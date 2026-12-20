# SPDX-License-Identifier: GPL-2.0-or-later
#! @BeginChunk MeshExtB2
#! Use the four indecomposables of the triangular example. The simples
#! below are presheaves over the Auslander algebra. A mesh from $i$ to $j$
#! pairs with $\operatorname{Ext}^2(S_j,S_i)$. Its source residue basis
#! gives two ground-field coordinates for the first mesh and one for the second.
#! @Example
LoadPackage( "FunctorCategories", false );;
ReadPackage( "FunctorCategories", "examples/ValuedMeshesB2.g" );;
T := MeshExtComparison( C, L );;
T.relations;
#! [ [ 1, 1 ], [ 1, 2 ], [ 2, 1 ] ]
List( T.ext2, row -> List( row, block -> Length( block.basis ) ) );
#! [ [ 0, 0, 0, 0 ], [ 0, 0, 0, 0 ], [ 2, 0, 0, 0 ], [ 0, 1, 0, 0 ] ]
#! @EndExample
#! The three species arrows have basis indices $1,2$ and occupy positions
#! $1,2$ then $3,4$ then $5,6$ in <C>T.arrows</C>. Compute the products
#! in path order and compare with contraction over the middle residue field.
#! @Example
I := [ 1 .. Length( T.arrows ) ];;
pairs := Filtered( Cartesian( I, I ), p -> T.targets[p[1]] = T.sources[p[2]] );;
products := List( pairs, p -> YonedaProductOfMeshClasses( T, p[1], p[2] ) );;
List( products, p -> p.coordinates );
#! [ [ 1, 0 ], [ 0, 1 ], [ 1, -1 ], [ 1, 0 ], [ 1 ], [ 0 ], [ 0 ], [ 1 ] ]
ForAll( products, p -> p.coordinates = p.mesh_coordinates );
#! true
#! @EndExample
#! @EndChunk
