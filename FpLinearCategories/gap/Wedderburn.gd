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

#! @Description
#!  Decompose the semisimple quotient into simple two-sided ideals.
#!  Each record contains the ideal, its central identity, center, degree
#!  over its center and the images of the external basis in the ideal.
#!  The degree need not be the matrix size over a division algebra.
#! @Arguments X
#! @Returns a list of records
DeclareOperation( "SimpleComponentsOfEndomorphismAlgebra", [ IsCapCategoryObject ] );
DeclareOperation( "SimpleComponentsOfEndomorphismAlgebra", [ IsCapCategory, IsCapCategoryObject ] );
