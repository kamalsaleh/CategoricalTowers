# SPDX-License-Identifier: GPL-2.0-or-later
#! @Chapter Category of presheaves of a finitely presented (linear) category
#! @Section Auslander-Reiten theory and extensions

#! @Description
#!  This delegates to <C>AuslanderReitenTranslateOrFail</C>. Its dual
#!  <C>InverseAuslanderReitenTranslateOrFail</C> uses an injective
#!  copresentation and returns <K>fail</K> on injectives.
#!  Compute $D\operatorname{Tr} M$ without a list of indecomposables.
#!  For the minimal projective presentation $P_1\xrightarrow{d}P_0\to M$
#!  take the kernel of $\nu(d)$, where $\nu$ is the Nakayama functor.
#!  Return <K>fail</K> for projectives, as in the list-based operation.
#!  The methods in this section use finite-dimensional presheaves over
#!  an admissible algebroid over a field. Check <C>IsAdmissibleAlgebroid( A )</C>
#!  before constructing <C>C := PreSheaves( A )</C> to install projective covers.
#! @Arguments C, M
#! @Returns a presheaf or fail
DeclareOperation( "AuslanderReitenTranslate", [ IsPreSheafCategory, IsObjectInPreSheafCategory ] );

#! @Description
#!  For indecomposable <A>M</A> return the maps of the almost split sequence
#!  ending in <A>M</A>, or <K>fail</K> for projectives. For $N=\tau M$,
#!  find a nonzero class in the socle of $\operatorname{Ext}^1(M,N)$
#!  under the action of $\operatorname{End}(N)$ by pushout.
#!  This delegates to <C>AlmostSplitSequenceEndingInOrFail</C>. The dual
#!  <C>AlmostSplitSequenceStartingInOrFail</C> uses the inverse translate.
#!  Neither direction requires finite representation type.
#!  At the boundaries <C>MinimalRightAlmostSplitMorphism</C> includes
#!  the radical of an indecomposable projective and
#!  <C>MinimalLeftAlmostSplitMorphism</C> projects an indecomposable
#!  injective onto its quotient by the socle.
#! @Arguments C, M
#! @Returns a pair of morphisms or fail
DeclareOperation( "AlmostSplitSequenceEndingIn", [ IsPreSheafCategory, IsObjectInPreSheafCategory ] );

#! @Description
#!  Return representatives of a basis of $\operatorname{Ext}^1(M,N)$.
#!  Each pair $[i,p]$ gives a short exact sequence
#!  $0\to N\xrightarrow{i}E\xrightarrow{p}M\to 0$.
#!  Push out the projective cover sequence along representatives in
#!  $\operatorname{Hom}(\Omega M,N)$ modulo maps extending to $P_0$.
#! @Arguments C, M, N
#! @Returns a list of pairs of morphisms
DeclareOperation( "BasisOfExtOneByProjectiveCover",
    [ IsPreSheafCategory, IsObjectInPreSheafCategory, IsObjectInPreSheafCategory ] );

#! @Description
#!  Compute $\dim_k\operatorname{Ext}^n(M,N)$ by dimension shifting.
#!  Degree zero gives the dimension of the external Hom. Positive
#!  degrees use only the first <A>n</A> projective covers.
#! @Arguments C, M, N, n
#! @Returns a nonnegative integer
DeclareOperation( "DimensionOfExtByProjectiveCovers",
    [ IsPreSheafCategory, IsObjectInPreSheafCategory, IsObjectInPreSheafCategory, IsInt ] );

#! @Description
#!  Starting from the indecomposable injectives, repeatedly take
#!  indecomposable summands of the source of <C>MinimalRightAlmostSplitMorphism</C>.
#!  For projectives this source is their radical.
#!  <P/>
#!  Why does termination certify completeness? In the category of
#!  finite-dimensional presheaves, every indecomposable admits a nonzero
#!  map to an indecomposable injective. Suppose that a finite list contains
#!  all indecomposable injectives and is closed under predecessors.
#!  A map from an omitted indecomposable to a listed object cannot be a
#!  retraction. It factors through the minimal right almost split map,
#!  including the radical inclusion when the target is projective.
#!  Its components from the middle summands are radical maps between
#!  listed objects. Iterating gives sums of composites with arbitrarily
#!  many such radical factors. The radical of the endomorphism algebra
#!  of the direct sum of the listed objects is nilpotent, so every such
#!  map must be zero. This contradicts the map to an injective.
#!  <P/>
#!  This delegates to <C>IndecomposablesFromInjectivesOrFail</C>.
#!  For the dual traversal use <C>IndecomposablesFromProjectivesOrFail</C>.
#!  The computation requires constructive Krull-Schmidt decomposition
#!  and isomorphism tests for morphisms in external Hom bases.
#!  The unbounded form assumes finite representation type and may run
#!  forever otherwise. With a positive integer bound, return <K>fail</K>
#!  if the number of discovered classes exceeds it. This does not decide
#!  whether the category is representation-infinite.
#! @Arguments C[, limit]
#! @Returns a list of presheaves or fail
DeclareAttribute( "IndecomposableObjectsByAuslanderReiten", IsPreSheafCategory );
DeclareOperation( "IndecomposableObjectsByAuslanderReiten", [ IsPreSheafCategory, IsPosInt ] );

#! @Description
#!  Compute the quiver in split finite representation type using
#!  <C>IndecomposableObjectsByAuslanderReiten( C )</C> for the vertex order.
#!  If finiteness is unknown, first use the bounded search and pass
#!  a successful result to the two-argument version.
#! @Arguments C
#! @Returns a finite quiver
DeclareOperation( "AuslanderReitenQuiver", [ IsPreSheafCategory ] );

#! @InsertChunk AuslanderReitenAndExt
#! @InsertChunk AuslanderAlgebraD4
#! @InsertChunk ValuedMeshesB2

#! @Description
#!  Given a short exact sequence $0\to S\xrightarrow{u}P\xrightarrow{p}S\to 0$
#!  with known projective middle term, return the periodic differential,
#!  bases in degrees zero and one and a dimension function. The positive
#!  degrees use the same representatives modulo restrictions from $P$.
#!  Return <K>fail</K> for invalid data or unconfirmed projectivity.
#! @Arguments C, u, p
#! @Returns a record or fail
DeclareOperation( "ExtDataOfPeriodicSelfExtension",
    [ IsPreSheafCategory, IsMorphismInPreSheafCategory, IsMorphismInPreSheafCategory ] );

#! @InsertChunk QuaternionDualNumbers

#! @Description
#!  Compose periodic Ext representatives in CAP order, first $f$ of
#!  degree $m$, then $g$ of degree $n$. Lift $f$ through the chosen
#!  projective epimorphism $n$ times and restrict to the kernel each
#!  time. The resulting endomorphism represents $g\circ\Omega^n(f)$
#!  modulo maps extending to the projective in positive degree.
#! @Arguments data, f, m, g, n
#! @Returns a representative in degree m+n
DeclareOperation( "YonedaProductOfPeriodicExtensions",
    [ IsRecord, IsMorphismInPreSheafCategory, IsInt, IsMorphismInPreSheafCategory, IsInt ] );

#! @InsertChunk QuaternionYoneda

#! @Description
#!  Construct the stable category using the chosen periodic self-extension
#!  for its endpoint and evaluation maps for other objects. The caller
#!  must know that the ambient category is Frobenius and the middle
#!  term is a projective-injective generator and cogenerator.
#!  Load the optional package <Package>StableCategories</Package> first.
#! @Arguments data
#! @Returns a stable category
DeclareOperation( "StableCategoryFromPeriodicGenerator", [ IsRecord ] );
