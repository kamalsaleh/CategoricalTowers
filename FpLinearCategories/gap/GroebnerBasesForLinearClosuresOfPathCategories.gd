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

#! @Description
#! Returns a record with <C>remainder</C> and <C>terms</C>. Each term is
#! <C>[ coefficient, left_context, relation_index, right_context ]</C>, where
#! both contexts are morphisms in the linear closure. Indices refer to the
#! supplied list, including any zero entries. The certificate expresses the
#! input minus the remainder as the sum of these contextual multiples of the
#! supplied relations, composed in CAP's left-to-right order.
#! The relations need not form a Gröbner basis. Certificate tracking is optional;
#! <C>ReductionOfMorphism</C> continues to return only the remainder.
DeclareOperation( "ReductionOfMorphismWithCertificate", [ IsLinearClosure, IsLinearClosureMorphism, IsDenseList ] );

#! @Description
#! Returns a record with <C>basis</C> and <C>certificates</C>. The latter contains
#! one list of certificate terms per basis element, expressing that element in
#! the original input relations. The basis is not necessarily reduced.
#! As with <C>GroebnerBasis</C>, completion need not terminate. Certificates are
#! stored as expanded lists and can consume substantially more memory.
DeclareOperation( "GroebnerBasisWithCertificates", [ IsLinearClosure, IsDenseList ] );

#! @Description
#! For two parallel morphisms and a list of relations, computes a Gröbner basis
#! with certificates and returns <C>rec( terms := ... )</C> expressing their
#! difference in the original relations. Returns <C>fail</C> if the difference
#! has nonzero normal form. Completion need not terminate, and the same unit
#! leading coefficient restriction applies as for <C>GroebnerBasis</C>.
DeclareOperation( "EqualityCertificateForMorphisms", [ IsLinearClosure, IsLinearClosureMorphism, IsLinearClosureMorphism, IsDenseList ] );

#! @Description
#! Checks the certificate equation in the ambient linear closure using only
#! composition, linear arithmetic, and equality there. Does not perform reduction
#! or compute a Gröbner basis. The coefficient ring's equality test must be exact.
DeclareOperation( "VerifyEqualityCertificateForMorphisms", [ IsLinearClosure, IsLinearClosureMorphism, IsLinearClosureMorphism, IsDenseList, IsRecord ] );

#! @Description
#! Computes an equality certificate for the ambient representatives of two
#! quotient morphisms, relative to <C>DefiningRelations</C> of the quotient.
#! Certificate computation is on demand and does not change ordinary equality.
DeclareOperation( "EqualityCertificateForMorphisms", [ IsQuotientCategoryOfLinearClosureOfPathCategory, IsMorphismInQuotientCategoryOfLinearClosureOfPathCategory, IsMorphismInQuotientCategoryOfLinearClosureOfPathCategory ] );

#! @Description
#! Verifies a quotient equality certificate in the ambient linear closure,
#! relative to the original defining relations.
DeclareOperation( "VerifyEqualityCertificateForMorphisms", [ IsQuotientCategoryOfLinearClosureOfPathCategory, IsMorphismInQuotientCategoryOfLinearClosureOfPathCategory, IsMorphismInQuotientCategoryOfLinearClosureOfPathCategory, IsRecord ] );
