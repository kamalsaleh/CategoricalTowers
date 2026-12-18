# SPDX-License-Identifier: GPL-2.0-or-later
#! @BeginChunk IdempotentCompletionOfMatrixAlgebra
#! Let $A$ have a single object $V$ with endomorphism algebra
#! $M_2(\mathbb{Q})$. The rank-one projectors on $V$ have no images
#! among the objects of $A$. In the Karoubi envelope they define two
#! isomorphic objects $P$ and $Q$. For example, the same matrix $e$
#! represents both the projection onto $P$ and its inclusion into $V$.
#! @Example
LoadPackage( "FpLinearCategories", false );;
C := CategoryOfRows( HomalgFieldOfRationals( ) );;
A := AlgebroidFromDataTables( DataTablesOfLinearCategory( C, [ 2 / C ] ) );;
K := IdempotentCompletion( A );;
emb := EmbeddingFunctorIntoIdempotentCompletion( A );;
V := ApplyFunctor( emb, A.X1 );;
es := PrimitiveIdempotentsOfObject( A.X1 );;
P := ObjectConstructor( K, [ A.X1, es[1] ] );;
Q := ObjectConstructor( K, [ A.X1, es[2] ] );;
i := MorphismConstructor( K, P, es[1], V );;
p := MorphismConstructor( K, V, es[1], P );;
PreCompose( K, i, p ) = IdentityMorphism( K, P );
#! true
PreCompose( K, p, i ) = ApplyFunctor( emb, es[1] );
#! true
#! @EndExample
#! @EndChunk
