# SPDX-License-Identifier: GPL-2.0-or-later
#! @BeginChunk ProjectivesInPreSheaves
#! For the one-object algebroid with endomorphism algebra
#! $M_2(\mathbb{Q})$, a primitive idempotent cuts out a projective
#! presheaf of dimension two inside the four-dimensional representable.
#! @Example
LoadPackage( "FunctorCategories", false );;
C := CategoryOfRows( HomalgFieldOfRationals( ) );;
A := AlgebroidFromDataTables( DataTablesOfLinearCategory( C, [ 2 / C ] ) );;
F := EmbeddingFunctorOfProjectivesIntoPreSheaves( A );;
K := SourceOfFunctor( F );;
U := AsAdditiveClosureObject( A.X1 );;
e := PrimitiveIdempotentsOfIdentity( A.X1 )[1];;
P := ObjectConstructor( K, [ U, AsAdditiveClosureMorphism( e ) ] );;
M := ApplyFunctor( F, P );;
IsProjective( M );
#! true
RankOfObject( M( A.X1 ) );
#! 2
ApplyFunctor( F, IdentityMorphism( P ) ) = IdentityMorphism( M );
#! true
#! @EndExample
#! @EndChunk
