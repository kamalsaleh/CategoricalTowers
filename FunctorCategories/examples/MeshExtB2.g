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
Q := QuadraticDualComparison( T );;
products := Q.products;;
List( products, p -> p.coordinates );
#! [ [ 1, 0 ], [ 0, 1 ], [ 1, -1 ], [ 1, 0 ], [ 1 ], [ 0 ], [ 0 ], [ 1 ] ]
ForAll( products, p -> p.coordinates = p.mesh_coordinates );
#! true
#! @EndExample
#! Eight composable pairs give six tensors after balancing over the
#! middle division algebras. The orthogonal complement of the mesh
#! relations and the kernel of Yoneda multiplication agree in this space.
#! @Example
[ Length( Q.pairs ), RankOfObject( Range( Q.balance ) ), RankOfObject( Source( Q.orthogonal ) ) ];
#! [ 8, 6, 3 ]
IsEqualAsSubobjects( Q.orthogonal, Q.yoneda_kernel );
#! true
[ RankOfObject( Source( Q.comparison ) ), RankOfObject( Range( Q.comparison ) ), Q.is_isomorphism ];
#! [ 3, 3, true ]
#! @EndExample
#! The quadratic dual is generated in degree one, so vanishing in degree
#! three suffices for all higher degrees. On the Ext side all second
#! syzygies are projective. Thus the comparison is an isomorphism in
#! every degree for this example.
#! @Example
RankOfObject( Range( DegreeThreeProjectionOfQuadraticDual( Q ) ) );
#! 0
ForAll( T.resolutions, d -> IsProjective( Source( d.omega2 ) ) );
#! true
#! @EndExample
#! @EndChunk
