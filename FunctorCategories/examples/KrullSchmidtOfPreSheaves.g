#! @BeginChunk KrullSchmidtOfPreSheaves

#! Let $R=k[z]/(z^2)$. The representable presheaf $P$ is the regular
#! module. Its quotient $S=P/zP$ is simple and nonprojective.
#! Both are indecomposable, although the endomorphism algebra of $P$
#! contains a nonzero nilpotent.

#! @Example
LoadPackage( "FunctorCategories", false );;
k := HomalgFieldOfRationals( );;
m := [ [ 0, 1 ], [ 0, 0 ] ];;
R := AlgebroidFromDataTables( [ k, "q(u)[z:u->u]", [ [ [ [], [1] ] ] ],
    [ [ m ] ], [ [ m ] ], true, fail ] );;
C := PreSheaves( R );;
Y := YonedaEmbeddingOfSourceCategory( C );;
P := ApplyFunctor( Y, R.u );;
S := CokernelObject( C, ApplyFunctor( Y, R.z ) );;
[ IsIndecomposableObject( P ), IsIndecomposableObject( S ) ];
#! [ true, true ]
#! @EndExample

#! Decompose a presheaf with two copies of the simple summand.
#! The computation uses the endomorphisms of $M$ in the presheaf category.
#! The order of the primitive idempotents is immaterial.

#! @Example
M := DirectSum( C, [ P, S, S ] );;
[ IsIndecomposableObject( M ), Length( PrimitiveIdempotentsOfIdentity( M ) ) ];
#! [ false, 3 ]
rank := N -> RankOfObject( N( R.u ) );;
SortedList( List( IndecomposableSummandsOfObject( M ), rank ) );
#! [ 1, 1, 2 ]
d := KrullSchmidtDecompositionOfObject( M );;
ForAll( List( d[1], Source ), IsIndecomposableObject );
#! true
#! @EndExample

#! Check the splitting maps as natural transformations. Composing
#! the embedding of one summand with the projection onto another
#! gives zero. For the same summand this gives its identity.
#! The composites in the reverse order sum to the identity of $M$.

#! @Example
indices := [ 1 .. Length( d[1] ) ];;
component := { i, j } -> PreCompose( C, d[1][i], d[2][j] );;
ForAll( indices, i -> IsCongruentForMorphisms( C,
    component( i, i ), IdentityMorphism( C, Source( d[1][i] ) ) ) );
#! true
ForAll( indices, i -> ForAll( indices, j ->
    i = j or IsZeroForMorphisms( C, component( i, j ) ) ) );
#! true
projectors := List( indices, i ->
    PreCompose( C, d[2][i], d[1][i] ) );;
IsCompleteFamilyOfPrimitiveOrthogonalIdempotentsOrFail( M, projectors );
#! true
IsCongruentForMorphisms( C, Sum( projectors ), IdentityMorphism( C, M ) );
#! true
#! @EndExample

#! @EndChunk
