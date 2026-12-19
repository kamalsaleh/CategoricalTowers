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
