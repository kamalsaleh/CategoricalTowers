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

#! @Description
#!  Look for a rational matrix representation of each simple factor
#!  on a minimal right ideal. The result is a list of blocks in the
#!  format of <C>PrimitiveIdempotentsFromSplitQuotient</C>.
#!  Try projected basis elements, their total sum and pairwise sums
#!  and differences. A bounded search returning <K>fail</K> does
#!  not establish that the algebra is nonsplit.
#! @Arguments X
#! @Returns a list of matrix blocks or fail
DeclareOperation( "SplitMatrixBlocksOfEndomorphismAlgebra", [ IsCapCategoryObject ] );
DeclareOperation( "SplitMatrixBlocksOfEndomorphismAlgebra", [ IsCapCategory, IsCapCategoryObject ] );

#! @Description
#!  Construct the rational matrix blocks automatically, lift their
#!  diagonal units and independently check the family in the original
#!  endomorphism algebra. Return <K>fail</K> if no verified family
#!  was obtained. No arithmetic packages are required.
#! @Arguments X
#! @Returns a list of primitive idempotents or fail
DeclareOperation( "PrimitiveIdempotentsFromSplitQuotient", [ IsCapCategoryObject ] );
DeclareOperation( "PrimitiveIdempotentsFromSplitQuotient", [ IsCapCategory, IsCapCategoryObject ] );

#! @Description
#!  Return the Schur index over the center of a component returned by
#!  <C>SimpleComponentsOfEndomorphismAlgebra</C>. Fields have index one.
#!  For rational quaternion algebras use the Hilbert symbol to distinguish
#!  a split algebra from a division algebra. For larger rational central
#!  simple factors test for a quaternion division corner or a full split
#!  matrix representation. Unsupported or undecided cases return <K>fail</K>.
#! @Arguments component
DeclareOperation( "SchurIndexOfSimpleComponent", [ IsRecord ] );

#! @Description
#!  Look for an isomorphism of a rational central simple component
#!  with a matrix algebra over a quaternion division algebra.
#!  Return the corner, matrix units and mutually inverse coordinate
#!  maps. Entries of the matrices belong to the corner in the quotient.
#!  A failed bounded search returns <K>fail</K> and is inconclusive.
#! @Arguments component
DeclareOperation( "QuaternionMatrixUnitsOfSimpleComponent", [ IsRecord ] );

#! @Description
#!  Lift diagonal units from rational split matrix factors, fields
#!  and recognized matrix factors over rational quaternion division
#!  algebras. Check the family in the original endomorphism algebra.
#!  Return <K>fail</K> if any factor or verification remains undecided.
#! @Arguments X
#! @Returns a list of primitive idempotents or fail
DeclareOperation( "PrimitiveIdempotentsFromWedderburnDecomposition", [ IsCapCategoryObject ] );
DeclareOperation( "PrimitiveIdempotentsFromWedderburnDecomposition", [ IsCapCategory, IsCapCategoryObject ] );
