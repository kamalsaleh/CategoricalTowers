# SPDX-License-Identifier: GPL-2.0-or-later
# FpLinearCategories: Finitely presented linear categories by generating quivers and relations
#
# Declarations
#

####################################
#
# Section Operations
#
####################################

#! @Description
#! These linear Gröbner basis algorithms require invertible leading coefficients
#! in the underlying coefficient ring. This includes nonzero coefficients over
#! fields and unit-leading relations over commutative rings. Zero relations are
#! ignored. A nonunit leading coefficient causes an error, including when it
#! arises during completion or interreduction. These methods do not implement
#! strong Gröbner bases over general rings or implicitly extend scalars to a field.
DeclareOperation( "ReductionOfMorphism", [ IsLinearClosure, IsLinearClosureMorphism, IsDenseList ] );
