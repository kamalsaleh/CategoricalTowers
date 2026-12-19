# SPDX-License-Identifier: GPL-2.0-or-later
gap> LoadPackage( "FunctorCategories", false );;
gap> START_TEST( "PresheafKroneckerAR" );
gap> k := HomalgFieldOfRationals( );;
gap> A := AlgebroidFromDataTables( k[PathCategory( FinQuiver( "q(u,v)[a:u->v,b:u->v]" ) )] );;
gap> IsAdmissibleAlgebroid( A );
true
gap> C := PreSheaves( A );;
gap> HasIsCategoryWithLeftAlmostSplitMorphisms( C ) and IsCategoryWithLeftAlmostSplitMorphisms( C );
true
gap> HasIsCategoryWithRightAlmostSplitMorphisms( C ) and IsCategoryWithRightAlmostSplitMorphisms( C );
true
gap> CanCompute( C, "AdditiveGenerators" );
false

# The regular simple at t^2 + 1 has endomorphism field Q(i).
gap> V := 2 / Target( C );;
gap> J := CategoryOfRowsMorphism( V, HomalgMatrix( [ 0, 1, -1, 0 ], 2, 2, k ), V );;
gap> M := CreatePreSheafByValues( C, [ V, V ], [ IdentityMorphism( V ), J ] );;
gap> List( [ BasisOfExternalHom( M, M ), BasisOfRadicalOfExternalHom( M, M ) ], Length );
[ 2, 0 ]
gap> iso := x -> ForAny( BasisOfExternalHom( M, x ), IsIsomorphism );;
gap> pairs := [ AlmostSplitSequenceEndingInOrFail( M ), AlmostSplitSequenceStartingInOrFail( M ) ];;
gap> ForAll( pairs, s -> iso( Source( s[1] ) ) and iso( Range( s[2] ) ) and
>     IsEpimorphism( s[2] ) and not IsSplitEpimorphism( s[2] ) and
>     IsIsomorphism( KernelLift( C, s[2], s[1] ) ) );
true

# A bounded search cannot exhaust the preinjective or preprojective component.
gap> [ IndecomposablesFromInjectivesOrFail( C, 3 ), IndecomposablesFromProjectivesOrFail( C, 3 ) ];
[ fail, fail ]
gap> CategoryWithCertifiedAdditiveGeneratorsOrFail( C, 3 );
fail
gap> CanCompute( C, "AdditiveGenerators" );
false
gap> STOP_TEST( "PresheafKroneckerAR", 1 );
