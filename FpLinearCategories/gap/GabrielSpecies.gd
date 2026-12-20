# SPDX-License-Identifier: GPL-2.0-or-later
#! @Chapter Algebroids from data tables
#! @Section Gabriel species

DeclareAttribute( "FP_LINEAR_SPECIES_DATA", IsFinQuiver );

#! @Description
#! Return the valued quiver with its vertex division algebras and arrow
#! bimodules. There is one arrow per nonzero irreducible space, including
#! loops. Vertices follow <C>CertifiedAdditiveGenerators</C> in an additive
#! category, or the objects of the basic algebroid for data tables.
#! This requires radical layers over the rationals or a GAP finite field.
#! @Arguments C
#! @Returns a finite quiver with species data
DeclareAttribute( "GabrielSpecies", IsCapCategory );

#! @Description
#! Return the representative of the species vertex <A>v</A>.
#! @Arguments v
DeclareAttribute( "SpeciesRepresentative", IsFinQuiverObject );

#! @Description
#! Return the GAP algebra $D_X=\operatorname{End}(X)/J(X,X)$ in its
#! right regular representation. Multiplication is in diagram order.
#! @Arguments v
DeclareAttribute( "ResidueDivisionAlgebra", IsFinQuiverObject );

#! @Description
#! Return the ordered endomorphism lifts of the residue basis used by
#! both actions. The corresponding matrices in the division algebra
#! are the basis vectors of <C>ResidueDivisionAlgebraBasis</C>.
#! @Arguments v
DeclareAttribute( "ResidueBasisLifts", IsFinQuiverObject );

#! @Description
#! Return the GAP basis corresponding to <C>ResidueBasisLifts</C>.
#! @Arguments v
DeclareAttribute( "ResidueDivisionAlgebraBasis", IsFinQuiverObject );

#! @Description
#! Return the ordered lifts of a ground-field basis of $J(X,Y)/J^2(X,Y)$
#! for the species arrow <A>a</A> from $X$ to $Y$.
#! @Arguments a
DeclareAttribute( "IrreducibleMorphismBasis", IsFinQuiverMorphism );

#! @Description
#! Return the pairs of dimensions over the source and target division
#! algebras, in this order, for the arrows of <A>S</A> in quiver order.
#! @Arguments S
DeclareAttribute( "ArrowValuations", IsFinQuiver );

#! @Description
#! Return the matrices of precomposition by the source residue basis.
#! Row $i$ gives the coordinates of <C>PreCompose( d, f_i )</C> modulo
#! the radical square. With row vectors $S(de)=S(e)S(d)$.
#! @Arguments a
DeclareAttribute( "SourceActionMatrices", IsFinQuiverMorphism );

#! @Description
#! Return the matrices of postcomposition by the target residue basis.
#! Row $i$ gives the coordinates of <C>PreCompose( f_i, d )</C> modulo
#! the radical square. With row vectors $T(de)=T(d)T(e)$ and the two
#! actions commute.
#! @Arguments a
DeclareAttribute( "TargetActionMatrices", IsFinQuiverMorphism );

#! @InsertChunk GabrielSpecies
