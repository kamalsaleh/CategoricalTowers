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

#! @InsertChunk FreydDecomposition

#! @Description
#!  <C>KrullSchmidtDecompositionOfObject</C> returns the pair of lists
#!  <C>[ embeddings, projections ]</C>. The sources of the embeddings
#!  give the summands. The partial variant returns <K>fail</K> if it
#!  cannot construct the whole family. In additive quotients the dispatcher
#!  reuses ambient decompositions and drops exactly the zero retracts.
#!  For a fresh object with both routes, set <C>UseAmbientDecomposition := true</C>
#!  to request descent or <C>UseQuotientDimensionHeuristic := false</C>
#!  to skip the dimension comparison. By default, compatible Hom structures
#!  favour descent when more than four fifths of the dimension survives.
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
