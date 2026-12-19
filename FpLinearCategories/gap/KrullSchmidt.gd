# SPDX-License-Identifier: GPL-2.0-or-later
#! @Chapter Algebroids from data tables
#! @Section Decomposing objects in linear categories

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
