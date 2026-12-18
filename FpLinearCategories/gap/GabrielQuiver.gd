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
#!  The general method uses <C>PrimitiveIdempotentsOfObject</C> over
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
#!  The radical and Gabriel quiver operations assume a finite-dimensional split basic
#!  algebroid over a field, with one nonzero primitive object per isomorphism
#!  class. Thus the quotient by $J$ has only scalar endomorphisms and zero
#!  off-diagonal homs. The given presentation need not be admissible.
#!  When the characteristic divides an endomorphism dimension, extracting
#!  a scalar may require inverse Frobenius (supported for GAP finite field elements).
#! @Arguments A
#! @Returns a list
DeclareAttribute( "RadicalOfLinearCategory", IsFpAlgebroidFromDataTables );

#! @Description
#!  Return a basis of $J^n$ for $n \geq 0$. The zeroth power contains a
#!  basis of every external hom. The zero ideal is represented by the empty list.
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
#!  Return the Gabriel quiver of a finite-dimensional split algebroid.
#!  For split basic input the vertex order and labels are preserved.
#!  Otherwise decompose the vertex identities and retain one primitive
#!  idempotent $e_i$ per isomorphism class of summands, in the same order
#!  as <C>BasicAlgebroid</C>. The vertices are labelled $X_1,X_2,\ldots$.
#!  Zero objects contribute no vertices. This uses the same coefficient
#!  fields and decomposition algorithm as <C>PrimitiveIdempotentsOfObject</C>.
#!  In the idempotent completion put $P_i=(X,e_i)$ for $e_i$ on $X$.
#!  For $R_{ij}=\operatorname{rad}(P_i,P_j)$ the number of arrows
#!  from $i$ to $j$ is
#!  $\dim_k R_{ij}-\dim_k(\sum_h R_{hj}\circ R_{ih})$.
#!  All computations take place in the original Hom-spaces, without
#!  constructing the basic algebroid or its Morita equivalence functors.
#! @Arguments A
#! @Returns a finite quiver
DeclareAttribute( "GabrielQuiver", IsFpAlgebroidFromDataTables );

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
