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
#!  on a minimal right ideal. Each block gives the images of the
#!  ordered external Hom basis as square matrices in precomposition order.
#!  Try projected basis elements, their total sum and pairwise sums
#!  and differences. A bounded search returning <K>fail</K> does
#!  not establish that the algebra is nonsplit.
#! @Arguments X
#! @Returns a list of matrix blocks or fail
DeclareOperation( "SplitMatrixBlocksOfEndomorphismAlgebra", [ IsCapCategoryObject ] );
DeclareOperation( "SplitMatrixBlocksOfEndomorphismAlgebra", [ IsCapCategory, IsCapCategoryObject ] );

#! @Description
#!  Return the Gram matrix of the rational regular trace pairing
#!  <M>(x,y) \mapsto \mathrm{Tr}_{\mathbb Q}(L_{xy})</M> in the GAP basis
#!  of the simple algebra in <A>component</A>.
#! @Arguments component
#! @Returns a rational matrix
DeclareOperation( "RegularTraceFormOfSimpleComponent", [ IsRecord ] );

#! @Description
#!  Return the positive and negative indices of inertia of the regular
#!  trace form of <A>component</A>, computed over the rationals.
#! @Arguments component
#! @Returns a pair of integers
DeclareOperation( "SignatureOfRegularTraceForm", [ IsRecord ] );

DeclareGlobalFunction( "FP_LINEAR_REAL_QUATERNION_RAMIFICATION" );

#! @Description
#!  Return the Schur index over the center of a component returned by
#!  <C>SimpleComponentsOfEndomorphismAlgebra</C>. Fields have index one.
#!  For rational quaternion algebras use the Hilbert symbol to distinguish
#!  a split algebra from a division algebra. Over larger centers a ramified
#!  real place certifies index two for degree two. Absence of real
#!  ramification leaves the finite places undecided. For larger rational central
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

# Internal fallback for the regular representation search. Lift diagonal
# units from split factors, fields and recognized quaternion blocks.
DeclareGlobalFunction( "FP_LINEAR_WEDDERBURN_PROJECTORS_OR_FAIL" );

#! @Description
#! Start an optional Julia worker for rational Schur indices, locality
#! and primitive projector families. Pass the Julia executable name or
#! path. The worker starts automatically on first use. Start before computing
#! attributes, since switching backends does not invalidate GAP caches.
#! Julia's default environment is used unless <C>JuliaProject</C> specifies
#! a directory. Stop an existing worker before switching environments.
#! Startup waits up to 60 seconds. Set the positive integer option
#! <C>HeckeStartupTimeout</C> to change this limit in seconds.
#! This preserves the distinction between total and partial methods.
#! @Arguments executable
#! @Returns true or fail
DeclareGlobalFunction( "StartHeckeForFpLinearCategories" );

#! @Description
#! Explicitly install Hecke in Julia's default environment and start the worker.
#! Requires Julia on PATH. This can download packages and change the default environment.
#! @Arguments
#! @Returns true or fail
DeclareGlobalFunction( "InstallHeckeForFpLinearCategories" );

#! @Description
#! Stop the worker and disable automatic startup until explicitly restarted.
#! @Arguments
DeclareGlobalFunction( "StopHeckeForFpLinearCategories" );
