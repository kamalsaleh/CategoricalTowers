# SPDX-License-Identifier: GPL-2.0-or-later
#! @Chapter The idempotent completion
#! @Section The Karoubi envelope

DeclareCategory( "IsIdempotentCompletion", IsCapCategory );
DeclareCategory( "IsObjectInIdempotentCompletion", IsCapCategoryObject );
DeclareCategory( "IsMorphismInIdempotentCompletion", IsCapCategoryMorphism );
DeclareAttribute( "UnderlyingCategory", IsIdempotentCompletion );
DeclareAttribute( "PairOfObjectAndIdempotent", IsObjectInIdempotentCompletion );
DeclareAttribute( "UnderlyingMorphism", IsMorphismInIdempotentCompletion );

#! @Description
#!  Return the Karoubi envelope of <A>C</A>. Use
#!  <C>ObjectConstructor( K, [ X, e ] )</C> for an endomorphism $e^2=e$
#!  of $X$. Its identity is $e$. A morphism from $(X,e)$ to $(Y,d)$
#!  has datum $u:X\to Y$ satisfying $d\circ u\circ e=u$.
#!  Composition is inherited from <A>C</A>. Every idempotent splits,
#!  even when its image does not exist in <A>C</A>.
#!  Finite sums are inherited from an additive input. For an algebroid
#!  $A$, <C>IdempotentCompletion( AdditiveClosure( A ) )</C> models
#!  the finitely generated projective right modules.
#! @Arguments C
#! @Returns a CAP category
DeclareAttribute( "IdempotentCompletion", IsCapCategory );

#! @Description
#!  Return the fully faithful functor sending $X$ to $(X,1_X)$.
#! @Arguments C
#! @Returns a CAP functor
DeclareAttribute( "EmbeddingFunctorIntoIdempotentCompletion", IsCapCategory );

#! @Description
#!  Return a record with fields <C>summand</C>, <C>inclusion</C> and
#!  <C>projection</C> for an idempotent <A>e</A>. The inclusion followed
#!  by the projection is the identity of the summand. In the reverse
#!  order the composite is <A>e</A>. In a Karoubi envelope this uses
#!  the underlying idempotent. Otherwise images or kernels of complements
#!  can be used when the corresponding operations are available.
#! @Arguments e
#! @Returns a record
DeclareAttribute( "SplittingOfIdempotent", IsCapCategoryMorphism );
DeclareOperation( "SplittingOfIdempotent", [ IsCapCategory, IsCapCategoryMorphism ] );

#! @Section Splitting the vertex of a matrix algebra
#! @InsertChunk IdempotentCompletionOfMatrixAlgebra
