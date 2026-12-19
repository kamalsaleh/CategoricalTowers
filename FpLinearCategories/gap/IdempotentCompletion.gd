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
#!  Over a homalg field with computable ambient Hom-bases and coordinates,
#!  the completion provides Hom-bases and coordinates. When available,
#!  <C>BasisOfSolutionsOfHomogeneousLinearSystemInLinearCategory</C>
#!  solves $u\circ(1_X-e)=0$ and $(1_Y-d)\circ u=0$. Otherwise a basis
#!  is extracted from the projections of an ambient basis.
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
#!  Test whether a constructive splitting algorithm is known for all
#!  idempotents in <A>C</A>, or just those on the optional object <A>X</A>.
#!  A negative answer is inconclusive. Specialised categories can install
#!  a method alongside <C>SplittingOfIdempotent</C>. The object argument
#!  must belong to <A>C</A>.
#! @Arguments C[, X]
DeclareOperation( "CanSplitIdempotents", [ IsCapCategory ] );
DeclareOperation( "CanSplitIdempotents", [ IsCapCategory, IsCapCategoryObject ] );

#! @Description
#!  Use <C>IdempotentSplittingOrFail</C> for a partial splitting. In an
#!  additive closure the entry algorithm returns <K>fail</K> if no
#!  invertible entry remains in a nonzero residual projector.
#!  The CAP operation <C>IdempotentSplitting( e )</C> returns the pair
#!  <C>[ inclusion, projection ]</C>. This compatibility attribute also
#!  supports categories with splittings only on selected objects.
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

#! @Description
#!  Extend $F:C\to D$ to the idempotent completion of $C$ by sending
#!  $(X,e)$ to a chosen splitting of $F(e)$. The range must support
#!  <C>IdempotentSplitting</C> or the object-specific compatibility method. This realizes
#!  the universal property of the completion for idempotent-complete
#!  targets. The extension is unique up to natural isomorphism.
#! @Arguments F
#! @Returns a CAP functor
DeclareAttribute( "ExtendFunctorFromIdempotentCompletion", IsCapFunctor );

#! @Description
#!  Send $F:C\to D$ to the functor between Karoubi envelopes taking
#!  $(X,e)$ to $(F(X),F(e))$. No splittings in $D$ are needed.
#! @Arguments F
#! @Returns a CAP functor
DeclareAttribute( "ExtendFunctorToIdempotentCompletions", IsCapFunctor );

#! @Section Splitting the vertex of a matrix algebra
#! @InsertChunk IdempotentCompletionOfMatrixAlgebra

#! @Description
#!  For an idempotent <A>w</A> in a linear quotient, return an idempotent
#!  of the ambient category representing it. The ambient endomorphism
#!  algebra must have finite-dimensional coordinates over an internal
#!  field supported by <C>SolutionMat</C>. No nilpotence assumption on
#!  the quotient ideal is required.
#! @Arguments w
DeclareOperation( "StrictifyIdempotent", [ IsQuotientCategoryMorphism ] );
