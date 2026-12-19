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
#!  Split the primitive idempotents of <A>M</A> using images or kernels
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

#! @Description
#!  Return the summands of <C>KrullSchmidtDecomposition( M )</C>
#!  with multiplicities.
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
