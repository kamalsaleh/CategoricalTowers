# SPDX-License-Identifier: GPL-2.0-or-later
#! @BeginChunk TruncatedYonedaCategoryExample
#! The simple module over the dual numbers has a periodic projective
#! resolution with one copy of the regular module in every degree.
#! Its Yoneda algebra is a polynomial algebra on a degree-one generator.
#! At truncation degree three we should recover $k[t]/(t^4)$.
#! @Example
LoadPackage( "FunctorCategories", false );;
k := HomalgFieldOfRationals( );;
U := k[PathCategory( FinQuiver( "q(u)[x:u->u]" ) )];;
A := AlgebroidFromDataTables( U / [ U.x^2 ] );;
C := PreSheaves( A : check_admissibility := true );;
S := SimpleObjects( C )[1];;
Y := TruncatedYonedaCategory( C, 3 );;
s := ObjectConstructor( Y, S );;
YonedaExtDimensions( s, s );
#! [ 1, 1, 1, 1 ]
t := HomogeneousYonedaMorphism( s, s, 1, [ One( k ) ] );;
t2 := PreCompose( t, t );;
t3 := PreCompose( t2, t );;
[ IsZeroForMorphisms( t3 ), IsZeroForMorphisms( PreCompose( t3, t ) ) ];
#! [ false, true ]
#! @EndExample
#! Morphism data consist of one coordinate vector per degree. The usual
#! CAP coefficient operation concatenates them in increasing degree.
#! @Example
id := IdentityMorphism( s );;
f := id + t;;
YonedaCoordinates( PreCompose( f, f ) );
#! [ [ 1 ], [ 2 ], [ 1 ], [ 0 ] ]
InverseForMorphisms( f ) = id - t + t2 - t3;
#! true
#! @EndExample
#! Form the full subcategory on the simple and pass to its minimal
#! presentation before computing defining relations. The sole generator
#! has index zero in the relation data.
#! @Example
B := AlgebroidFromDataTables( DataTablesOfLinearCategory( Y, [ s ] ) );;
P := MinimalPresentationOfAlgebroid( B );;
MinimalSetOfDefiningRelationsOfAlgebroid( P );
#! [ [ 0, 0, [ 1 ], [ [ 0, 0, 0, 0 ] ] ] ]
#! @EndExample
#! @EndChunk
