# SPDX-License-Identifier: GPL-2.0-or-later
#! @Chapter Algebroids from data tables
#! @Section Decomposing objects in linear categories

#!  <C>NontrivialIdempotentOfObjectOrFail</C> searches for one
#!  nonzero proper projector without requiring the full decomposition.
#!  An undecided rational corner returns <K>fail</K>.
#!
#!  The CAP operation <C>PrimitiveIdempotentsOfIdentity</C> computes
#!  pairwise orthogonal primitive endomorphisms of an object
#!  whose sum is the identity. The zero object gives the empty list.
#!  This requires a finite-dimensional endomorphism algebra with
#!  computable basis, coordinates, composition and linear combinations.
#!  The default method is total over internal finite fields. Over the rationals,
#!  it requires a guarantee that every division factor is a field or a quaternion
#!  algebra over the rationals. For example, diagonal vertex dimensions below
#!  eight suffice for a data table algebroid and its additive closure.
#!  Over the rationals, a faithful action on a right ideal of dimension
#!  <M>n</M> in a corner of dimension <M>n^2</M> allows the method to
#!  lift diagonal matrix units directly.
#!  Without a guarantee, use <C>PrimitiveIdempotentsOfIdentityOrFail</C>.
#!  If locality remains undecided it returns <K>fail</K> and discards any
#!  partial family. The idempotents need not split in the given category.

#! @InsertChunk FreydDecomposition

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
#!  For objects in a nonadditive Karoubi envelope, split the primitive
#!  idempotents of the identity individually using <C>IdempotentSplitting</C>.
#!  The sources of the inclusions have local endomorphism rings.
