# SPDX-License-Identifier: GPL-2.0-or-later
#! @BeginChunk FiniteRepresentationType
#! For a Dynkin quiver the presheaf category is known to have finite
#! representation type. Declare this before finalizing the category.
#! CAP can then derive <C>AdditiveGenerators</C> from certified discovery.
#! The assertion permits unbounded traversal. If finite type is unknown,
#! use <C>CertifiedAdditiveGeneratorsOrFail</C> with a finite bound instead.
#! @Example
LoadPackage( "FunctorCategories", false );;
k := HomalgFieldOfRationals( );;
A := AlgebroidFromDataTables( k[PathCategory(
    FinQuiver( "linear(p,q,r)[f:p->q,g:q->r]" ) )] );;
C := PreSheaves( A : FinalizeCategory := false );;
SetIsOfFiniteRepresentationType( C, true );
Finalize( C );;
L := CertifiedAdditiveGenerators( C );;
AdditiveGenerators( C ) = L;
#! true
Length( L );
#! 6
ForAll( L, x -> IsIdenticalObj( CapCategory( x ), C ) );
#! true
#! @EndExample
#! The same category now supports radical powers and irreducible maps.
#! Sum their dimensions over all ordered pairs of indecomposables.
#! @Example
List( [ 1 .. 3 ], n -> Sum( L, x -> Sum( L, y ->
    Length( BasisOfRadicalPowerOfExternalHom( C, x, y, n ) ) ) ) );
#! [ 9, 3, 0 ]
Sum( L, x -> Sum( L, y -> Length( BasisOfIrreducibleMorphisms( C, x, y ) ) ) );
#! 6
#! @EndExample
#! @EndChunk
