# SPDX-License-Identifier: GPL-2.0-or-later
#! @BeginChunk AuslanderReitenA3
#! Consider the path algebroid $A$ of $1\to 2\to 3$ over $\mathbb Q$.
#! Presheaves are representations of $1\leftarrow 2\leftarrow 3$.
#! By the interval classification, the six intervals $[i,j]$ form a
#! complete list of indecomposables up to isomorphism. Each has a copy
#! of the field at the vertices in its support and identity maps inside it.
#! @Example
LoadPackage( "FunctorCategories", false );;
k := HomalgFieldOfRationals( );;
A := AlgebroidFromDataTables( k[PathCategory(
    FinQuiver( "q(u,v,w)[a:u->v,b:v->w]" ) )] );;
C := PreSheaves( A );;
V := Target( C );;
dims := [ [1,0,0], [0,1,0], [0,0,1], [1,1,0], [0,1,1], [1,1,1] ];;
action := { X, Y } -> First( [ IdentityMorphism( V, X ), ZeroMorphism( V, X, Y ) ],
    f -> Range( f ) = Y );;
interval := values -> CreatePreSheafByValues( C, values,
    List( [ 1, 2 ], i -> action( values[i+1], values[i] ) ) );;
L := List( dims, d -> interval( List( d, n -> n / V ) ) );;
ForAll( L, M -> IsWellDefined( M ) and IsIndecomposableObject( M ) );
#! true
#! @EndExample
#! Number the intervals in this order. Their full subcategory gives
#! the many-object form of the Auslander algebra. All endomorphism
#! rings are $\mathbb Q$. By additivity, a factorization through any
#! presheaf is a sum of factorizations through these six objects.
#! Thus computing the radical square here gives the ambient radical
#! square. Omitting indecomposables could introduce spurious arrows.
#! @Example
T := DataTablesOfLinearCategory( C, L );;
B := AlgebroidFromDataTables( T );;
Q := GabrielQuiver( B );;
[ Dimension( B ), NumberOfObjects( Q ), NumberOfMorphisms( Q ) ];
#! [ 15, 6, 6 ]
edges := SortedList( TransposedMat( [ IndicesOfSources( Q ), IndicesOfTargets( Q ) ] ) );;
edges;
#! [ [ 1, 4 ], [ 2, 5 ], [ 4, 2 ], [ 4, 6 ], [ 5, 3 ], [ 6, 5 ] ]
#! @EndExample
#! Lift representatives of a basis of $\operatorname{rad}/\operatorname{rad}^2$
#! to natural transformations. The ranks of their three components
#! describe their supports in the order of the arrows above.
#! @Example
ends := f -> [ ObjectIndex( Source( f ) ), ObjectIndex( Range( f ) ) ];;
arrows := SortedList( MinimalSetOfGeneratingMorphisms( B ),
    { f, g } -> ends( f ) < ends( g ) );;
List( arrows, ends ) = edges;
#! true
realize := a -> T[8].embedding_on_morphisms(
    L[ObjectIndex( Source( a ) )], a, L[ObjectIndex( Range( a ) )] );;
maps := List( arrows, realize );;
ForAll( maps, IsWellDefined );
#! true
List( maps, f -> List( SetOfObjects( A ), x -> RankOfObject( ImageObject( V, f( x ) ) ) ) );
#! [ [ 1, 0, 0 ], [ 0, 1, 0 ], [ 0, 1, 0 ], [ 1, 1, 0 ], [ 0, 0, 1 ], [ 0, 1, 1 ] ]
#! @EndExample
#! For each target $X$, assemble the incoming maps into $p_X:E_X\to X$.
#! Check that it has no section and every map from a different interval
#! factors through it. Noninvertible endomorphisms are zero here.
#! This proves the right almost split property by Krull-Schmidt.
#! Each $p_X$ is right minimal since its components form a basis modulo
#! the radical square. For nonprojective $X$ it is epic and
#! $\tau X\cong\ker p_X$.
#! @Example
indices := [ 1 .. Length( L ) ];;
incoming := j -> Filtered( maps, f -> Range( f ) = L[j] );;
right := List( indices, j -> UniversalMorphismFromDirectSum( C,
    List( incoming( j ), Source ), L[j], incoming( j ) ) );;
ForAll( indices, j -> Length( BasisOfExternalHom( C, L[j], L[j] ) ) = 1
    and not IsSplitEpimorphism( C, right[j] ) and ForAll( indices, i -> i = j
    or ForAll( BasisOfExternalHom( C, L[i], L[j] ), f -> IsLiftable( C, f, right[j] ) ) ) );
#! true
nonproj := Filtered( indices, j -> IsEpimorphism( right[j] ) );
#! [ 2, 3, 5 ]
nonproj = Filtered( indices, j -> not IsProjective( L[j] ) );
#! true
#! @EndExample
#! Identify each kernel by its dimension vector and verify the isomorphism.
#! Project the kernel map to each middle summand and express the resulting
#! map in the chosen arrow basis. These Hom-spaces are one-dimensional.
#! Normalize the first coefficient to one. Each row gives the index of $X$,
#! the index of $\tau X$, the middle indices and the mesh coefficients.
#! @Example
dimvec := M -> List( SetOfObjects( A ), x -> RankOfObject( M( x ) ) );;
kernels := List( nonproj, j -> KernelEmbedding( C, right[j] ) );;
tau := List( kernels, u -> Position( dims, dimvec( Source( u ) ) ) );;
isos := List( [ 1 .. Length( tau ) ], r ->
    BasisOfExternalHom( C, L[tau[r]], Source( kernels[r] ) )[1] );;
ForAll( isos, IsIsomorphism );
#! true
left := List( [ 1 .. Length( tau ) ], r -> PreCompose( C, isos[r], kernels[r] ) );;
middle := j -> List( incoming( j ), Source );;
legs := { h, factors } -> List( [ 1 .. Length( factors ) ], r ->
    PreCompose( C, h, ProjectionInFactorOfDirectSum( C, factors, r ) ) );;
parallel := g -> First( maps, f -> Source( f ) = Source( g ) and Range( f ) = Range( g ) );;
coord := g -> CoefficientsOfMorphism( C, g )[1];;
normalize := weights -> weights / weights[1];;
weights := { h, j } -> normalize( List( legs( h, middle( j ) ),
    g -> coord( g ) / coord( parallel( g ) ) ) );;
meshes := List( [ 1 .. Length( tau ) ], r -> [ nonproj[r], tau[r],
    List( middle( nonproj[r] ), M -> Position( L, M ) ), weights( left[r], nonproj[r] ) ] );
#! [ [ 2, 1, [ 4 ], [ 1 ] ], [ 3, 2, [ 5 ], [ 1 ] ], [ 5, 4, [ 2, 6 ], [ 1, -1 ] ] ]
#! @EndExample
#! Writing $a_{ij}:L_i\to L_j$ for the computed arrows, the relations are
#! $a_{42}a_{14}=0$, $a_{53}a_{25}=0$ and $a_{25}a_{42}=a_{65}a_{46}$
#! with composition read from right to left. Check them in the presheaf category.
#! @Example
arrow := ij -> maps[Position( edges, ij )];;
path := { i, j, k } -> PreCompose( C, arrow( [ i, j ] ), arrow( [ j, k ] ) );;
[ IsZeroForMorphisms( C, path( 1, 4, 2 ) ),
  IsZeroForMorphisms( C, path( 2, 5, 3 ) ),
  IsCongruentForMorphisms( C, path( 4, 2, 5 ), path( 4, 6, 5 ) ),
  IsZeroForMorphisms( C, path( 4, 2, 5 ) ) ];
#! [ true, true, true, false ]
#! @EndExample

#! The following calls perform these steps directly from $C$ and $L$.
#! The middle mesh ends at $L_5$. Its two paths have arrow indices
#! $(3,2)$ and $(4,6)$ in traversal order.
#! @Example
AR := AuslanderReitenQuiver( C, L );;
[ IndicesOfSources( AR ), IndicesOfTargets( AR ) ];
#! [ [ 1, 2, 4, 4, 5, 6 ], [ 4, 5, 2, 6, 3, 5 ] ]
List( IrreducibleMorphismsEndingIn( C, L, L[5] ), f -> Position( L, Source( f ) ) );
#! [ 2, 6 ]
List( IrreducibleMorphismsStartingIn( C, L, L[4] ), f -> Position( L, Range( f ) ) );
#! [ 2, 6 ]
seq := AlmostSplitSequenceEndingIn( C, L, L[5] );;
IsZeroForMorphisms( C, PreCompose( C, seq[1], seq[2] ) );
#! true
List( nonproj, j -> Position( L, AuslanderReitenTranslate( C, L, L[j] ) ) );
#! [ 1, 2, 4 ]
List( MeshRelations( C, L ), r -> r.terms );
#! [ [ [ 1, [ 1, 3 ] ] ], [ [ 1, [ 2, 5 ] ] ], [ [ 1, [ 3, 2 ] ], [ -1, [ 4, 6 ] ] ] ]
#! @EndExample
#! @EndChunk
