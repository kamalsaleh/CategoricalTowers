# SPDX-License-Identifier: GPL-2.0-or-later
#! @Chapter Algebroids from data tables
#! @Section Decomposing objects in linear categories

#! @Description
#!  Decide locality without decomposing the object. Return <K>false</K>
#!  for the zero ring and <K>fail</K> for undecided rational cases.
#! @Arguments X
DeclareOperation( "IsLocalEndomorphismAlgebra", [ IsCapCategoryObject ] );
DeclareOperation( "IsLocalEndomorphismAlgebra", [ IsCapCategory, IsCapCategoryObject ] );

#! @Description
#!  Construct one nonzero idempotent distinct from the identity.
#!  Return <K>fail</K> for zero and local algebras. An undecided
#!  rational corner raises an error.
#! @Arguments X
DeclareOperation( "NontrivialIdempotentOfObject", [ IsCapCategoryObject ] );
DeclareOperation( "NontrivialIdempotentOfObject", [ IsCapCategory, IsCapCategoryObject ] );

#! @Description
#!  Prefer the CAP operation <C>PrimitiveIdempotentsOfIdentity</C> in new code.
#!  Return pairwise orthogonal primitive endomorphisms of <A>M</A>
#!  whose sum is the identity. The zero object gives the empty list.
#!  This only requires a finite-dimensional endomorphism algebra with
#!  computable basis, coordinates, composition and linear combinations.
#!  The default method supports internal finite fields and the rationals.
#!  Over the rationals, a faithful action on a right ideal of dimension
#!  <M>n</M> in a corner of dimension <M>n^2</M> allows the method to
#!  lift diagonal matrix units directly.
#!  It may enumerate linear combinations and raises an error if locality
#!  over the rationals remains undecided. The idempotents need not split
#!  in the given category.
#! @Arguments M
#! @Returns a list of idempotents
DeclareAttribute( "PrimitiveIdempotentsOfObject", IsCapCategoryObject );
DeclareOperation( "PrimitiveIdempotentsOfObject", [ IsCapCategory, IsCapCategoryObject ] );

#! @Description
#!  This compatibility attribute exposes the former record format.
#!  The CAP operation <C>KrullSchmidtDecompositionOfObject( M )</C> returns
#!  <C>[ embeddings, projections ]</C>. The sources of the embeddings
#!  are the indecomposable summands, with multiplicities.
#!  For additive quotients reuse cached ambient splittings. If the
#!  quotient lacks Hom bases or coordinates, use
#!  <C>KrullSchmidtDecompositionFromAmbientCategory</C>. For a fresh
#!  decomposition with compatible Hom structures over the same field
#!  and a positive <C>CanSplitIdempotents</C> test, prefer the ambient category
#!  when the quotient retains more than four fifths of the endomorphism
#!  dimension. Cached quotient idempotents bypass this estimate.
#!  Set the option <C>UseQuotientDimensionHeuristic := false</C> to
#!  skip the dimension comparison. The direct method will
#!  split the primitive idempotents of <A>M</A> using images or kernels
#!  of complementary idempotents. The record contains parallel lists
#!  <C>summands</C>, <C>embeddings</C>, <C>projections</C> and
#!  <C>idempotents</C>. For each index, the embedding followed by
#!  the projection is the identity of the summand. In the reverse order
#!  the composite is the corresponding idempotent on <A>M</A>.
#!  Repeated isomorphic summands are retained. In an additive closure,
#!  if every nonzero entry has primitive identity, use the canonical
#!  inclusions and projections of the formal sum and omit zero entries.
#! @Arguments M
#! @Returns a record
DeclareAttribute( "KrullSchmidtDecomposition", IsCapCategoryObject );
DeclareOperation( "KrullSchmidtDecomposition", [ IsCapCategory, IsCapCategoryObject ] );

#! @InsertChunk FreydDecomposition

#! @Description
#!  Use <C>IndecomposableSummandsOfObject</C> when available, retaining
#!  multiplicities even when the category cannot construct splitting maps.
#! @Arguments M
#! @Returns a list of objects
DeclareAttribute( "IndecomposableSummands", IsCapCategoryObject );
DeclareOperation( "IndecomposableSummands", [ IsCapCategory, IsCapCategoryObject ] );

#! @Description
#!  Test whether <A>M</A> is nonzero and indecomposable.
#!  A formal sum with at least two detectable nonzero entries is decomposable.
#!  If there are several primitive idempotents the default method
#!  requires their splittings in the given category.
#! @Arguments M
#! @Returns a boolean
DeclareProperty( "IsIndecomposable", IsCapCategoryObject );
DeclareOperation( "IsIndecomposable", [ IsCapCategory, IsCapCategoryObject ] );

#! @Description
#!  Decompose the identity over the rationals using a supplied split
#!  semisimple quotient. Each entry of <A>blocks</A> is the list of
#!  square rational matrices representing the external endomorphism
#!  basis in one simple factor, in basis order and precomposition order.
#!  Check multiplicativity, surjectivity and radical kernel before
#!  lifting the diagonal units. Return <K>fail</K> for invalid data.
#! @Arguments X, blocks
DeclareOperation( "PrimitiveIdempotentsFromSplitQuotient", [ IsCapCategoryObject, IsList ] );
DeclareOperation( "PrimitiveIdempotentsFromSplitQuotient", [ IsCapCategory, IsCapCategoryObject, IsList ] );

#! @Description
#!  Test whether a nonzero idempotent has local corner algebra.
#!  Return <K>false</K> for non-idempotents and <K>fail</K> if locality
#!  cannot be decided over the rationals.
#! @Arguments e
DeclareOperation( "IsPrimitiveIdempotent", [ IsCapCategoryMorphism ] );
DeclareOperation( "IsPrimitiveIdempotent", [ IsCapCategory, IsCapCategoryMorphism ] );

#! @Description
#!  Verify that the given family consists of orthogonal primitive
#!  endomorphisms summing to the identity, without recomputing a
#!  decomposition. Return <K>fail</K> if a corner remains undecided
#!  and no condition is known to fail.
#! @Arguments X, family
DeclareOperation( "VerifyPrimitiveIdempotents", [ IsCapCategoryObject, IsList ] );
DeclareOperation( "VerifyPrimitiveIdempotents", [ IsCapCategory, IsCapCategoryObject, IsList ] );

#! @Description
#!  Decompose the underlying object of <A>X</A> and project the splitting
#!  maps to its additive quotient. Discard precisely the summands whose
#!  identities vanish. Every surviving summand has a local endomorphism
#!  ring, as it is a nonzero quotient of a local ring. Multiplicities are
#!  retained. This requires a Krull-Schmidt decomposition in the ambient
#!  category and a test for zero morphisms in the quotient.
#! @Arguments X
#! @Returns a record with the same fields as <C>KrullSchmidtDecomposition</C>
DeclareAttribute( "KrullSchmidtDecompositionFromAmbientCategory", IsQuotientCategoryObject );
DeclareOperation( "KrullSchmidtDecompositionFromAmbientCategory",
    [ IsQuotientCategory, IsQuotientCategoryObject ] );
