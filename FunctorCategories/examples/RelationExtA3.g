# SPDX-License-Identifier: GPL-2.0-or-later
#! @BeginChunk RelationExtA3
#! First take the Auslander algebra of type $A_3$. The second presheaf
#! category is over its Gabriel presentation, with six simple objects.
#! @Example
LoadPackage( "FunctorCategories", false );;
k := HomalgFieldOfRationals( );;
A := AlgebroidFromDataTables( k[PathCategory(
    FinQuiver( "linear(p,q,r)[f:p->q,g:q->r]" ) )] );;
C := PreSheaves( A : FinalizeCategory := false );;
SetIsOfFiniteRepresentationType( C, true );
Finalize( C );;
P := MinimalPresentationOfAlgebroid( AuslanderAlgebra( C ) );;
D := PreSheaves( P );;
T := RelationExtComparison( D );;
S := T.simples;;
[ Length( S ), Length( T.relations ) ];
#! [ 6, 3 ]
#! @EndExample
#! In the presheaf convention a relation from $i$ to $j$ pairs with
#! $\operatorname{Ext}^2(S_j,S_i)$. Check all ordered pairs independently
#! by dimension shifting with projective covers.
#! @Example
dims := List( S, X -> List( S, Y -> DimensionOfExtByProjectiveCovers( D, X, Y, 2 ) ) );;
dims = List( T.ext2, row -> List( row, block -> Length( block.indices ) ) );
#! true
Filtered( Concatenation( dims ), n -> n > 0 );
#! [ 1, 1, 1 ]
#! @EndExample
#! For a relation $r$ evaluate the dual class on its lift to the second
#! syzygy. The composite must be the chosen projection onto the simple.
#! @Example
block := r -> T.ext2[r[2]+1][r[1]+1];;
dual := h -> block( T.relations[h] ).dual_basis[Position( block( T.relations[h] ).indices, h )];;
ForAll( [ 1 .. Length( T.relations ) ], h -> IsCongruentForMorphisms( D,
    PreCompose( D, T.relation_lifts[h], dual( h ) ), T.resolutions[T.relations[h][1]+1].top ) );
#! true
#! @EndExample
#! For each path $ab$ lift the class of $b$ through a projective cover,
#! restrict it to the second syzygy and compose with the class of $a$.
#! Compare with the coefficient of $ab$ in each relation. The relation
#! tuples use zero-based words. The product operation uses one-based indices.
#! @Example
arrows := [ 1 .. Length( T.sources ) ];;
pairs := Filtered( Cartesian( arrows, arrows ), w -> T.targets[w[1]] = T.sources[w[2]] );;
products := List( pairs, w -> YonedaProductOfArrowClasses( D, w[1], w[2] ) );;
coefficient := { r, w } -> Sum( r[3]{Positions( r[4], w-1 )}, Zero( k ) );;
ForAll( [ 1 .. Length( pairs ) ], h -> products[h].coordinates =
    List( products[h].indices, t -> coefficient( T.relations[t], pairs[h] ) ) );
#! true
[ Length( pairs ), Number( products, p -> IsZeroForMorphisms( D, p.representative ) ) ];
#! [ 6, 2 ]
# The two products in the same nonzero block cancel.
square := First( products, p -> Length( p.indices ) = 1 and
    Number( products, q -> q.indices = p.indices ) = 2 );;
sides := Filtered( products, p -> p.indices = square.indices );;
ForAll( sides, p -> not IsZeroForMorphisms( D, p.representative ) ) and
    IsZeroForMorphisms( D, sides[1].representative + sides[2].representative );
#! true
#! @EndExample
#! @EndChunk
