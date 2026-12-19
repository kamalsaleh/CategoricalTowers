# SPDX-License-Identifier: GPL-2.0-or-later
#! @BeginChunk IntrinsicAuslanderAlgebra
#! The linear quiver of type $A_3$ has finite representation type.
#! Construct its Auslander algebra without supplying any interval modules.
#! @Example
LoadPackage( "FunctorCategories", false );;
k := HomalgFieldOfRationals( );;
A := AlgebroidFromDataTables( k[PathCategory(
    FinQuiver( "linear(p,q,r)[f:p->q,g:q->r]" ) )] );;
C := PreSheaves( A : FinalizeCategory := false );;
SetIsOfFiniteRepresentationType( C, true );
Finalize( C );;
B := AuslanderAlgebra( C );;
L := CertifiedAdditiveGenerators( C );;
Q := GabrielQuiver( B );;
[ Dimension( B ), NumberOfObjects( Q ), NumberOfMorphisms( Q ) ];
#! [ 15, 6, 6 ]
Q = AuslanderReitenQuiver( C, L );
#! true
#! @EndExample
#! The raw tables use a basis of each Hom space. Pass to the Gabriel
#! quiver before asking for relations. The relation format uses zero-based
#! vertex and arrow indices. Each entry gives the source, target,
#! coefficients and paths in traversal order.
#! @Example
P := MinimalPresentationOfAlgebroid( B );;
R := SetOfDefiningLinearRelationsOfLinearCategory( P );;
[ Dimension( P ), IsAdmissibleAlgebroid( P ), Length( R ) ];
#! [ 15, true, 5 ]
SortedList( List( R, r -> List( r[4], Length ) ) );
#! [ [ 2 ], [ 2 ], [ 2, 2 ], [ 3 ], [ 3 ] ]
#! @EndExample
#! Two quadratic paths vanish and the square commutes up to the
#! chosen arrow scalars. The two cubic relations are redundant.
#! Evaluate every relation on the irreducible maps of presheaves.
#! @Example
arrows := Concatenation( List( L, X -> IrreducibleMorphismsStartingIn( C, L, X ) ) );;
path := w -> Iterated( List( w, i -> arrows[i+1] ), { f, g } -> PreCompose( C, f, g ) );;
ForAll( R, r -> IsZeroForMorphisms( C, LinearCombinationOfMorphisms( C,
    L[r[1]+1], r[3], List( r[4], path ), L[r[2]+1] ) ) );
#! true
#! @EndExample
#! @EndChunk
