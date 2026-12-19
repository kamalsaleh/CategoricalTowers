# SPDX-License-Identifier: GPL-2.0-or-later
#! @Chapter Algebroids from data tables
#! @Section Rational endomorphism algebras

#! @Description
#!  Return the right regular algebra of the rational endomorphisms of
#!  <A>X</A>, its Jacobson radical, the quotient and the projection.
#!  The entries of <C>matrices</C> and <C>images</C> correspond to
#!  the external Hom basis in order, even when some images vanish.
#! @Arguments X
#! @Returns a record
DeclareOperation( "SemisimpleQuotientOfEndomorphismAlgebra", [ IsCapCategoryObject ] );
DeclareOperation( "SemisimpleQuotientOfEndomorphismAlgebra", [ IsCapCategory, IsCapCategoryObject ] );
