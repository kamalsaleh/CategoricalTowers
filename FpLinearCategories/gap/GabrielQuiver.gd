# SPDX-License-Identifier: GPL-2.0-or-later
#! @Chapter Algebroids from data tables
#! @Section The radical and the Gabriel quiver

#! @Description
#!  Test whether the associated finite-dimensional algebra $\Lambda$ is
#!  split over the coefficient field $k$, i.e., whether
#!  $\Lambda/\operatorname{rad}(\Lambda)$ is a product of full matrix
#!  algebras over $k$. Matrix factors of any size are allowed.
#!  A vertex $X$ is primitive if its identity is nonzero and cannot be
#!  written as a sum of two nonzero orthogonal idempotents. For example,
#!  the unique vertex of $M_2(k)$ is not primitive since
#!  $1=E_{11}+E_{22}$, although the algebra is split.
#!  For each primitive summand $e$ of a vertex identity, the corner
#!  $E=e\operatorname{End}(X)e$ must satisfy
#!  $\dim_k(E/\operatorname{rad}(E))=1$. The summands need only exist
#!  in the idempotent completion. Zero vertices contribute no summands.
#!  The general method uses <C>PrimitiveIdempotentsOfIdentityOrFail</C> over
#!  internal finite fields and the rationals. Undecided decompositions
#!  raise an error. For a known basic algebroid the method only needs
#!  <C>IsSplitBasicAlgebroid</C>.
#! @Arguments A
#! @Returns a boolean
DeclareProperty( "IsSplitAlgebroid", IsFpAlgebroidFromDataTables );

#! @Description
#!  Test whether the objects are nonzero, pairwise non-isomorphic and have
#!  local endomorphism algebras. Thus the given vertices must already
#!  correspond to primitive idempotents. The residue division algebras
#!  need not equal the coefficient field.
#!  For nonsplit inputs the fallback uses GAP matrix algebras over internal
#!  finite fields or the rationals. A general division algebra test for
#!  noncommutative simple rational factors of dimension greater than four
#!  is not provided. Undecided cases raise an error.
#! @Arguments A
#! @Returns a boolean
DeclareProperty( "IsBasicAlgebroid", IsFpAlgebroidFromDataTables );

#! @Description
#!  Test whether <A>A</A> is basic and each residue division algebra is
#!  the coefficient field $k$. Equivalently, modulo the radical each
#!  vertex has endomorphism algebra $k$ and all other homs vanish.
#!  Admissibility over a field implies this property.
#! @Arguments A
#! @Returns a boolean
DeclareProperty( "IsSplitBasicAlgebroid", IsFpAlgebroidFromDataTables );

# Admissibility also applies to data tables over general rings.
DeclareFilter( "IsFpAlgebroidFromDataTablesOverField" );
InstallTrueMethod( IsSplitBasicAlgebroid, IsFpAlgebroidFromDataTablesOverField and IsAdmissibleAlgebroid );
InstallTrueMethod( IsBasicAlgebroid, IsSplitBasicAlgebroid );
InstallTrueMethod( IsSplitAlgebroid, IsSplitBasicAlgebroid );
InstallTrueMethod( IsSplitBasicAlgebroid, IsBasicAlgebroid and IsSplitAlgebroid );

#! @Description
#!  Return a basis of the Jacobson radical $J$ as a flat list of morphisms.
#!  The general method works over internal finite fields and the rationals
#!  without assuming splitness or admissibility. It computes the radicals
#!  of the endomorphism algebras and solves the linear conditions
#!  $gf\in\operatorname{rad}\operatorname{End}(X)$ for every $g:Y\to X$.
#!  For known split input the method can instead use primitive summands.
#!  When the characteristic divides an endomorphism dimension, extracting
#!  a scalar may require inverse Frobenius (supported for GAP finite field elements).
#! @Arguments A
#! @Returns a list
DeclareAttribute( "RadicalOfLinearCategory", IsFpAlgebroidFromDataTables );

#! @Description
#!  Return a basis of $J^n$ for $n \geq 0$. The zeroth power contains a
#!  basis of every external hom. The zero ideal is represented by the empty list.
#!  Write $X=\bigoplus_s P_s$ and $Y=\bigoplus_t P_t$ in the additive
#!  idempotent completion, with projections $p_s$ and inclusions $i_t$.
#!  For $n>0$ the method returns bases in the original algebroid using
#!  $J^n(X,Y)=\bigoplus_{s,t} i_t J^n(P_s,P_t)p_s$.
#!  For products it suffices to sum over one copy of each intermediate
#!  summand, since composition through isomorphic copies gives the same span.
#! @Arguments A, n
#! @Returns a list
KeyDependentOperation( "PowerOfRadicalOfLinearCategory", IsFpAlgebroidFromDataTables, IsInt, ReturnTrue );

#! @Description
#!  For a split basic algebroid return representatives in $J(X,Y)$ of bases of $J(X,Y)/J^2(X,Y)$,
#!  in the order of the arrows of <C>GabrielQuiver</C>.
#! @Arguments A
#! @Returns a list of morphisms in A
DeclareAttribute( "MinimalSetOfGeneratingMorphisms", IsFpAlgebroidFromDataTables );

#! @Description
#!  For a Hom-finite additive category with certified generators and split
#!  residues, return the ordinary Gabriel quiver in generator order, with
#!  one arrow per chosen irreducible basis vector. For nonsplit residues
#!  use <C>GabrielSpecies</C>. For a finite-dimensional split algebroid
#!  the following specialized construction is used.
#!  For split basic input the vertex order and labels are preserved.
#!  Otherwise decompose the vertex identities and retain one primitive
#!  idempotent $e_i$ per isomorphism class of summands, in the same order
#!  as <C>BasicAlgebroid</C>. The vertices are labelled $X_1,X_2,\ldots$.
#!  Zero objects contribute no vertices. This uses the same coefficient
#!  fields and decomposition algorithm as <C>PrimitiveIdempotentsOfIdentityOrFail</C>.
#!  In the idempotent completion put $P_i=(X,e_i)$ for $e_i$ on $X$.
#!  For $R_{ij}=\operatorname{rad}(P_i,P_j)$ the number of arrows
#!  from $i$ to $j$ is
#!  $\dim_k R_{ij}-\dim_k(\sum_h R_{hj}\circ R_{ih})$.
#!  All computations take place in the original Hom-spaces, without
#!  constructing the basic algebroid or its Morita equivalence functors.
#! @Arguments C
#! @Returns a finite quiver
DeclareAttribute( "GabrielQuiver", IsCapCategory );

#! @Description
#!  Present a split basic <A>A</A> on its Gabriel quiver using a basis of paths.
#!  The arrows are minimal. The defining relations computed from the tables
#!  by <C>SetOfDefiningLinearRelationsOfLinearCategory</C> need not be minimal.
#! @Arguments A
#! @Returns an admissible algebroid from data tables
DeclareAttribute( "MinimalPresentationOfAlgebroid", IsFpAlgebroidFromDataTables );

#! @Description
#!  Return the isomorphism from the minimal presentation <A>B</A> to the
#!  original algebroid, sending the arrows to the chosen representatives.
#! @Arguments B
#! @Returns a CAP functor
DeclareAttribute( "RealizationFunctorOfMinimalPresentation", IsFpAlgebroidFromDataTables );

#! @Description
#!  Return the inverse of <C>RealizationFunctorOfMinimalPresentation</C>(<A>B</A>).
#!  For <C>B := MinimalPresentationOfAlgebroid( A )</C>, this functor
#!  sends each object of $A$ to the object of $B$ with the same index
#!  and expresses morphisms in the chosen path bases of $B$.
#! @Arguments B
#! @Returns a CAP functor from the original algebroid to its minimal presentation
DeclareAttribute( "InverseOfRealizationFunctorOfMinimalPresentation", IsFpAlgebroidFromDataTables );

DeclareAttribute( "FP_LINEAR_CATEGORY_RADICAL_POWERS_OR_FAIL", IsFpAlgebroidFromDataTables );
DeclareAttribute( "FP_LINEAR_PRIMITIVE_CLASSES", IsFpAlgebroidFromDataTables );
DeclareAttribute( "FP_LINEAR_SPLIT_CORNER_RADICAL_OR_FAIL", IsMorphismInFpAlgebroidFromDataTables );
DeclareAttribute( "FP_LINEAR_PRIMITIVE_RADICAL", IsFpAlgebroidFromDataTables );
DeclareAttribute( "FP_LINEAR_PRIMITIVE_RADICAL_POWERS", IsFpAlgebroidFromDataTables );

DeclareAttribute( "FP_LINEAR_GENERAL_RADICAL_POWERS", IsFpAlgebroidFromDataTables );

#! @Section The radical filtration

#! @Description
#!  Return the least integer $n\geq 0$ such that $J^n=0$, where
#!  $J$ is the Jacobson radical of <A>A</A> and $J^0$ is the entire
#!  algebroid. The zero algebroid has length zero and every nonzero
#!  semisimple algebroid has length one.
#! @Arguments A
#! @Returns an integer
DeclareAttribute( "LoewyLength", IsFpAlgebroidFromDataTables );

#! @Description
#!  Construct $\operatorname{gr}_J(A)=\bigoplus_{n\geq 0}J^n/J^{n+1}$.
#!  For representatives $f\in J^p$ and $g\in J^q$ the product is the
#!  class of $gf$ modulo $J^{p+q+1}$. The degree-zero subcategory is
#!  isomorphic to <C>SemisimpleQuotient( A )</C>. Use
#!  <C>DegreesOfBasesElements</C> on the result to read the grading.
#! @Arguments A
#! @Returns an algebroid from data tables
DeclareAttribute( "AssociatedGradedAlgebroid", IsFpAlgebroidFromDataTables );

#! @Description
#!  For the result of <C>AssociatedGradedAlgebroid</C>, entry
#!  <C>[i][j][r]</C> is the degree of the corresponding morphism in
#!  <C>BasesElements</C>. Degrees start at zero.
#! @Arguments G
#! @Returns a nested list of integers
DeclareAttribute( "DegreesOfBasesElements", IsFpAlgebroidFromDataTables );

DeclareAttribute( "FP_LINEAR_RADICAL_FILTRATION", IsFpAlgebroidFromDataTables );

#! @Description
#!  For an admissible presentation $A=kQ/I$ over a field return a subset
#!  of <C>SetOfDefiningLinearRelationsOfLinearCategory</C> whose classes
#!  form a basis of $I/(JI+IJ)$, where $J$ is the arrow ideal.
#!  Each tuple consists of zero-based source and target indices, coefficients
#!  and zero-based arrow words. Apply this to <C>MinimalPresentationOfAlgebroid</C>
#!  first if the original generators are not admissible.
#!  For mixed path lengths we additionally check generation in the ordinary
#!  path algebra by exact linear combinations of path multiples. If the
#!  bounded check is inconclusive the operation raises an error.
#! @Arguments A
#! @Returns a list of defining linear relations
DeclareAttribute( "MinimalSetOfDefiningRelationsOfAlgebroid", IsFpAlgebroidFromDataTables );

#! @Description
#!  Positive weights in the order of <C>SetOfGeneratingMorphisms</C>
#!  for a homogeneous presentation.
#! @Arguments P
DeclareAttribute( "DegreesOfGeneratingMorphisms", IsFpAlgebroidFromDataTables );

#! @Description
#!  Compute the minimal graded presentation on a nonempty family of objects
#!  in a truncated Yoneda category over a field. In degree zero require
#!  only scalar endomorphisms and no maps between distinct entries.
#!  The record contains <C>presentation</C>, actual Yoneda <C>generators</C>,
#!  <C>generator_degrees</C>, <C>relations</C>, <C>relation_degrees</C>,
#!  <C>truncation_relations</C> and <C>truncation_degrees</C>. Relations use
#!  the zero-based format of <C>MinimalSetOfDefiningRelationsOfAlgebroid</C>.
#!  Above <C>bound</C> vanishing is forced and says nothing about the
#!  untruncated algebra. The flags <C>generated_in_degree_one</C> and
#!  <C>quadratic</C> concern only degrees through the bound. Quadraticity
#!  requires generation in degree one and relations generated in degree two.
#! @Arguments Y, objects
#! @Returns a record
DeclareOperation( "GradedYonedaPresentation", [ IsTruncatedYonedaCategory, IsDenseList ] );
