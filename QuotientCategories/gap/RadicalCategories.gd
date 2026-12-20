# SPDX-License-Identifier: GPL-2.0-or-later

#! @Chapter Radical quotients and associated graded categories
#! @Section Quotients
#! @Description
#! Return the category with the same objects as <A>C</A> and morphisms
#! modulo the <A>n</A>-th power of its categorical radical, for positive
#! <A>n</A>. The generic implementation uses external Hom coordinates
#! over the rationals or a GAP finite field. For <A>n</A> equal to one,
#! only the radical of each pair is needed.
#! @Arguments C, n
DeclareOperation( "RadicalPowerQuotient", [ IsCapCategory, IsInt ] );

#! @Description
#! Return the canonical functor to <C>RadicalPowerQuotient( C, n )</C>.
#! @Arguments C, n
DeclareOperation( "ProjectionOntoRadicalPowerQuotient", [ IsCapCategory, IsInt ] );

#! @Description
#! Return the quotient by the categorical radical. For algebroids from
#! data tables the result is again an algebroid from data tables, preserving
#! object indices, including repeated and zero objects.
#! @Arguments C
DeclareAttribute( "SemisimpleQuotient", IsCapCategory );

#! @Description
#! Return the canonical functor to the semisimple quotient.
#! @Arguments C
DeclareAttribute( "ProjectionOntoSemisimpleQuotient", IsCapCategory );

DeclareCategory( "IsRadicalGradedCategory", IsCapCategory );
DeclareCategory( "IsRadicalGradedObject", IsCapCategoryObject );
DeclareCategory( "IsRadicalGradedMorphism", IsCapCategoryMorphism );
DeclareAttribute( "RadicalGradedObjectDatum", IsRadicalGradedObject );
DeclareAttribute( "RadicalGradedCoordinates", IsRadicalGradedMorphism );
DeclareAttribute( "AmbientCategory", IsRadicalGradedCategory );

#! @Section Associated graded category
#! @Description
#! Construct the category with Hom spaces $\bigoplus_i J^i/J^{i+1}$.
#! Object data are objects of <A>C</A>. Morphism data are coordinate
#! lists in the order of <C>RadicalLayersOfExternalHom</C>. Multiplication
#! of homogeneous classes retains only the component of the sum of their
#! degrees. Sending an arbitrary morphism to its chosen graded coordinates
#! need not preserve composition.
#! @Arguments C
DeclareAttribute( "AssociatedGradedCategory", IsCapCategory );

#! @Description
#! Return the degrees of the ordered external Hom basis from <A>x</A>
#! to <A>y</A> in the associated graded category.
#! @Arguments x, y
DeclareOperation( "DegreesOfGradedHomBasis", [ IsRadicalGradedObject, IsRadicalGradedObject ] );
