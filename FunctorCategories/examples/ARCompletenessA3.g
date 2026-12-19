# SPDX-License-Identifier: GPL-2.0-or-later
#! @BeginChunk ARCompletenessA3
#! A bound controls discovery. We check completeness separately, without
#! using the known number of positive roots of type $A_3$.
#! @Example
LoadPackage( "FunctorCategories", false );;
k := HomalgFieldOfRationals( );;
A := AlgebroidFromDataTables( k[PathCategory(
    FinQuiver( "q(u,v,w)[a:u->v,b:v->w]" ) )] );;
C := PreSheaves( A : check_admissibility := true );;
L := IndecomposablesFromInjectivesOrFail( C, 20 );;
Length( L );
#! 6
witness := CompletenessCertificateFromInjectivesOrFail( C, L );;
List( witness, Length );
#! [ 3, 6, 9, 3, 0 ]
IsValidCompletenessCertificateFromInjectives( C, L, witness );
#! true
#! @EndExample
#! The first two rows identify the three injectives and the six predecessor
#! occurrences with listed objects. The remaining rows give bases of
#! $J,J^2,J^3$ for the radical of the full subcategory on the list.
#! If an indecomposable were missing, a nonzero map from it to an injective
#! would factor through arbitrarily long paths of radical maps on the list.
#! This contradicts $J^3=0$. The direct sum of the six objects is therefore
#! an additive generator. The dual certificate uses projectives and successors.
#! @Example
dual := CompletenessCertificateFromProjectivesOrFail( C, L );;
IsValidCompletenessCertificateFromProjectives( C, L, dual );
#! true
CompletenessCertificateFromInjectivesOrFail( C, L{[ 1 .. 5 ]} );
#! fail
#! @EndExample
#! Reuse the certificate to install the generators before finalizing a
#! wrapper. This lets CAP derive radical powers and irreducible morphisms
#! without assuming a complete list in the original category.
#! @Example
W := CategoryWithCertifiedAdditiveGeneratorsOrFail( C, L, witness );;
G := AdditiveGenerators( W );;
List( G, ObjectDatum ) = L;
#! true
List( [ C, W ], D -> CanCompute( D, "AdditiveGenerators" ) );
#! [ false, true ]
List( [ 1 .. 3 ], n -> Sum( G, x -> Sum( G, y ->
    Length( BasisOfRadicalPowerOfExternalHom( W, x, y, n ) ) ) ) );
#! [ 9, 3, 0 ]
Sum( G, x -> Sum( G, y -> Length( BasisOfIrreducibleMorphisms( W, x, y ) ) ) );
#! 6
#! @EndExample
#! For automatic discovery use a bound on the number of classes.
#! A failed search leaves the category unchanged.
#! @Example
CategoryWithCertifiedAdditiveGeneratorsOrFail( C, 5 );
#! fail
D := CategoryWithCertifiedAdditiveGeneratorsOrFail( C, 6 );;
Length( AdditiveGenerators( D ) );
#! 6
#! @EndExample
#! @EndChunk
