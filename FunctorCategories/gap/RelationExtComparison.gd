# SPDX-License-Identifier: GPL-2.0-or-later
#! @Chapter Category of presheaves of a finitely presented (linear) category
#! @Section Auslander-Reiten theory and extensions

#! @Description
#!  For presheaves <A>C</A> over an admissible data-table algebroid
#!  $kQ/I$, compute the duality between minimal relations from $i$ to $j$
#!  and $\operatorname{Ext}^2(S_j,S_i)$. Check admissibility before
#!  constructing <A>C</A>. No finite representation type is required.
#!  The fields <C>simples</C>, <C>resolutions</C>, <C>relations</C> and
#!  <C>relation_lifts</C> retain the objects, maps and ordered relation data.
#!  For each arrow $a:i\to j$ lift the representable map into
#!  $\Omega S_j$ and then through its projective cover. These maps are
#!  <C>arrow_lifts</C> and <C>projective_lifts</C>. For a relation
#!  $r=\sum c_{ua}ua$, compose each prefix $u$ with the lift of $a$.
#!  The weighted sum factors through $\Omega^2 S_j$. Pair this factor
#!  with $f:\Omega^2 S_j\to S_i$ by taking the scalar of the composite
#!  relative to the chosen projection $P_i\to S_i$.
#!  In <C>ext2[j][i]</C>, the rows of <C>pairing</C> evaluate the
#!  syzygy maps in <C>basis</C> on the relation lifts indexed by <C>indices</C>.
#!  The rows of <C>inverse</C> express <C>dual_basis</C> in that basis.
#!  Use <C>to_dual</C> and <C>from_dual</C> for the two directions.
#!  The analogous <C>ext1</C> blocks refer to arrows. Indices are one-based
#!  except inside the original relation tuples.
#! @Arguments C
#! @Returns a record
DeclareAttribute( "RelationExtComparison", IsPreSheafCategory );

#! @Description
#!  Compute the Yoneda product for composable one-based arrow indices
#!  <A>a</A> and <A>b</A> in path order. For $i\to j\to k$ first use
#!  the class dual to <A>b</A>, then the one dual to <A>a</A>.
#!  The result retains the projective <C>lift</C>, its restriction
#!  <C>shifted</C> to the syzygies, the product map <C>representative</C> and its
#!  <C>coordinates</C> in the relation-dual basis of <C>ext2[k][i]</C>.
#! @Arguments C, a, b
#! @Returns a record
DeclareOperation( "YonedaProductOfArrowClasses", [ IsPreSheafCategory, IsPosInt, IsPosInt ] );

#! @Description
#!  For an abelian category <A>C</A> and a complete list <A>L</A> of
#!  pairwise nonisomorphic indecomposables, compute minimal projective
#!  resolutions through degree two in presheaves over the Auslander algebra.
#!  Omitting <A>L</A> uses certified additive generators.
#!  The blocks <C>ext1[j][i]</C> and <C>ext2[j][i]</C> use the conventions of
#!  <Ref Attr="RelationExtComparison"/>. The ordered pairs in <C>arrows</C>
#!  index species arrows and their ground-field basis vectors. Each entry
#!  of <C>relations</C> indexes a mesh and a source residue basis vector.
#!  Pair by taking the first ground-field coordinate in Hom from the
#!  projective to its simple top. This choice of functional is noncanonical.
#! @Arguments C[, L]
#! @Returns a record
DeclareOperation( "MeshExtComparison", [ IsAbelianCategory ] );
DeclareOperation( "MeshExtComparison", [ IsAbelianCategory, IsDenseList ] );

#! @Description
#!  Compute the Yoneda product by lifting between resolutions and independently
#!  contract the mesh tensors over the middle division algebra. The indices
#!  <A>a</A>, <A>b</A> refer to <C>T.arrows</C> in path order for the result
#!  <A>T</A> of <C>MeshExtComparison</C>. Return both <C>coordinates</C> and
#!  <C>mesh_coordinates</C> in the same relation-dual basis.
#! @Arguments T, a, b
#! @Returns a record
DeclareOperation( "YonedaProductOfMeshClasses", [ IsRecord, IsPosInt, IsPosInt ] );

#! @InsertChunk MeshExtB2
#! @InsertChunk TruncatedYonedaCategoryExample

#! @Description
#!  Compare the quadratic dual with the Yoneda algebra in degree two.
#!  Pass the result of <C>RelationExtComparison</C> or <C>MeshExtComparison</C>.
#!  The rows of <C>pairs</C> are composable arrow indices in original path
#!  order, so the corresponding extension classes compose in reverse order.
#!  The map <C>balance</C> projects these coordinates onto the tensor product
#!  over the middle endomorphism algebras. The kernel embeddings
#!  <C>orthogonal</C> and <C>yoneda_kernel</C> are computed there, independently
#!  from quadratic relation coefficients and from resolution lifts.
#!  The induced <C>comparison</C> maps the degree-two part of the quadratic
#!  dual to Ext squared, in the relation-dual basis. For relations with
#!  higher terms only their quadratic parts enter the pairing.
#! @Arguments T
#! @Returns a record
DeclareOperation( "QuadraticDualComparison", [ IsRecord ] );

#! @Description
#!  For the result of <C>QuadraticDualComparison</C>, return the quotient
#!  projection on composable triples in lexicographic path order by both
#!  extensions of the quadratic kernel, including balancing. A zero target
#!  proves vanishing of the quadratic dual in every degree at least three.
#! @Arguments Q
DeclareOperation( "DegreeThreeProjectionOfQuadraticDual", [ IsRecord ] );
