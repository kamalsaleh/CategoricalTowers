# SPDX-License-Identifier: GPL-2.0-or-later
#! @Chapter Algebroids from data tables
#! @Section Auslander-Reiten theory in finite type

DeclareOperation( "FP_LINEAR_AR_DATA", [ IsCapCategory, IsDenseList ] );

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
