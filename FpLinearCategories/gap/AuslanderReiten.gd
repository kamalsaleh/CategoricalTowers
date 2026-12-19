# SPDX-License-Identifier: GPL-2.0-or-later
#! @Chapter Algebroids from data tables
#! @Section Auslander-Reiten theory in finite type

DeclareOperation( "FP_LINEAR_AR_TABLES", [ IsCapCategory, IsDenseList ] );
DeclareOperation( "FP_LINEAR_AR_DATA", [ IsCapCategory, IsDenseList ] );
DeclareOperation( "FP_LINEAR_AR_CATEGORY", [ IsCapCategory, IsDenseList ] );
DeclareOperation( "FP_LINEAR_AR_SEQUENCE", [ IsCapCategory, IsDenseList, IsPosInt ] );

#! @Description
#!  Return the many-object Auslander algebra of a Hom-finite
#!  linear Krull-Schmidt category <A>C</A> over a field. This requires
#!  <C>CertifiedAdditiveGenerators</C> and <C>DataTablesOfLinearCategory</C>.
#!  For the certified representatives $X_i$ the block from $i$ to $j$
#!  is $\mathrm{Hom}_C(X_i,X_j)$. Multiplication is in diagram order.
#!  With the usual right-to-left endomorphism multiplication the category
#!  algebra is $\mathrm{End}_C(\bigoplus_i X_i)^{\mathrm{op}}$.
#!  For split residue fields apply <C>GabrielQuiver</C> to the result
#!  and <C>SetOfDefiningLinearRelationsOfLinearCategory</C> to its
#!  <C>MinimalPresentationOfAlgebroid</C>. The arrows are minimal.
#!  The defining relations may be redundant.
#! @Arguments C
#! @Returns an algebroid from data tables
DeclareAttribute( "AuslanderAlgebra", IsCapCategory );

#! @Description
#!  Return the underlying Auslander-Reiten quiver of a Hom-finite
#!  Krull-Schmidt category <A>C</A> of finite type over a field.
#!  Supply a complete list <A>L</A> of representatives of the nonzero
#!  indecomposables, with residue division rings equal to the ground field.
#!  The operations in this section check split basicness of the data tables.
#!  Completeness is a hypothesis supplied by the caller. Omitting objects
#!  can change the radical square and produce extra arrows.
#!  Vertex $i$ represents $L_i$. Arrows are chosen lifts of bases of
#!  $\operatorname{rad}(L_i,L_j)/\operatorname{rad}^2(L_i,L_j)$.
#!  When available, <C>BasisOfIrreducibleMorphisms</C> in <A>C</A>
#!  determines the lifts and their order for each pair of representatives.
#!  Otherwise the operation is computed in the full subcategory on <A>L</A>.
#!  This uses <C>DataTablesOfLinearCategory</C> and <C>GabrielQuiver</C>.
#! @Arguments C, L
#! @Returns a finite quiver
DeclareOperation( "AuslanderReitenQuiver", [ IsCapCategory, IsDenseList ] );

#! @Description
#!  Return the chosen irreducible maps into the representative <A>X</A>
#!  in <A>L</A>, in the order of the incoming arrows.
#! @Arguments C, L, X
#! @Returns a list of morphisms in C
DeclareOperation( "IrreducibleMorphismsEndingIn", [ IsCapCategory, IsDenseList, IsCapCategoryObject ] );

#! @Description
#!  Return the chosen irreducible maps out of the representative <A>X</A>
#!  in <A>L</A>, in the order of the outgoing arrows.
#! @Arguments C, L, X
#! @Returns a list of morphisms in C
DeclareOperation( "IrreducibleMorphismsStartingIn", [ IsCapCategory, IsDenseList, IsCapCategoryObject ] );

#! @Description
#!  For abelian <A>C</A>, return the two maps $[u,p]$ in the almost
#!  split sequence $0\to\tau X\xrightarrow{u}E\xrightarrow{p}X\to 0$,
#!  or <K>fail</K> for a projective representative <A>X</A>.
#!  Use <C>AlmostSplitSequenceEndingInOrFail</C> in <A>C</A> when available.
#!  Otherwise a wrapper uses <A>L</A> as additive generators and the chosen
#!  arrows as irreducible representatives. The first object is identified
#!  with its representative in <A>L</A>.
#! @Arguments C, L, X
#! @Returns a pair of morphisms or fail
DeclareOperation( "AlmostSplitSequenceEndingIn", [ IsCapCategory, IsDenseList, IsCapCategoryObject ] );

#! @Description
#!  Compute the translate using <C>AuslanderReitenTranslateOrFail</C> in
#!  the ambient category or the wrapper associated with <A>L</A>.
#!  Return the representative of $\tau X$ in <A>L</A> for abelian <A>C</A>,
#!  or <K>fail</K> if <A>X</A> is projective.
#! @Arguments C, L, X
#! @Returns an object or fail
DeclareOperation( "AuslanderReitenTranslate", [ IsCapCategory, IsDenseList, IsCapCategoryObject ] );

#! @Description
#!  For abelian <A>C</A>, return one record per nonprojective vertex
#!  in vertex order. The fields <C>source</C> and <C>target</C> are the
#!  indices of $\tau X$ and $X$. Each entry of <C>terms</C> is a pair
#!  consisting of a coefficient and a path of one-based arrow indices
#!  in traversal order in <C>AuslanderReitenQuiver</C>.
#!  If a supplied sequence uses different components, compute the kernel
#!  in the chosen quiver coordinates before projecting to the factors.
#!  The weighted sum of these paths vanishes in <A>C</A>.
#!  <C>CoefficientsOfMorphismModuloRadicalSquare</C> gives the quadratic
#!  terms when available. If a lift differs from the kernel component,
#!  an exact path expansion retains the higher terms. The first coefficient is
#!  normalized to one. The choice of representatives and bases matters.
#! @Arguments C, L
#! @Returns a list of records
DeclareOperation( "MeshRelations", [ IsCapCategory, IsDenseList ] );
