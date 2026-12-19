# SPDX-License-Identifier: GPL-2.0-or-later
#! @BeginChunk AuslanderAlgebraD4
#! Take the rational path algebroid with all arrows pointing to the
#! central vertex. The presheaves have the opposite orientation.
#! The positive roots consist of eleven thin vectors and the highest root.
#! We construct the Auslander algebra first as the category algebra of
#! the full subcategory on these twelve objects, using diagram order.
#! @Example
LoadPackage( "FunctorCategories", false );;
k := HomalgFieldOfRationals( );;
A := AlgebroidFromDataTables( k[PathCategory(
    FinQuiver( "q(u,v,w,z)[a:u->v,b:w->v,c:z->v]" ) )] );;
Assert( 0, IsAdmissibleAlgebroid( A ) );
C := PreSheaves( A );;
L := IndecomposableObjectsByAuslanderReiten( C, 12 );;
dv := x -> List( SetOfObjects( A ), v -> RankOfObject( x(v) ) );;
thin := Filtered( Tuples( [ 0, 1 ], 4 ), d -> d[2] = 1 or Sum( d ) = 1 );;
SortedList( List( L, dv ) ) = Set( Concatenation( thin, [ [ 1, 2, 1, 1 ] ] ) );
#! true
bt := DataTablesOfLinearCategory( C, L );;
B := AlgebroidFromDataTables( bt );;
[ Dimension( B ), IsSplitBasicAlgebroid( B ) ];
#! [ 56, true ]
# Construct the one-object algebroid of the direct sum independently.
M := DirectSum( C, L );;
dv( M );
#! [ 6, 10, 6, 6 ]
et := DataTablesOfLinearCategory( C, [ M ] );;
EndM := AlgebroidFromDataTables( et );;
es := PrimitiveIdempotentsOfIdentityOrFail( EndM.X1 );;
[ Dimension( EndM ), Length( es ), IsCompleteFamilyOfPrimitiveOrthogonalIdempotentsOrFail( EndM.X1, es ) ];
#! [ 56, 12, true ]
# Read the projectors in the vertex order of the basic algebroid.
B2 := BasicAlgebroid( EndM );;
J := EmbeddingFunctorOfBasicAlgebroidIntoIdempotentCompletion( EndM );;
W := SetOfObjects( B2 );;
projectors := List( W, x -> UnderlyingMorphism( ApplyFunctor( J, IdentityMorphism( x ) ) ) );;
Length( W ) = 12 and ForAll( projectors, e -> e in es );
#! true
[ Dimension( B2 ), Length( RadicalOfLinearCategory( B2 ) ), IsSplitBasicAlgebroid( B2 ) ];
#! [ 56, 44, true ]
realize := e -> et[8].embedding_on_morphisms( M, e, M );;
splits := List( projectors, e -> IdempotentSplittingOrFail( C, realize( e ) ) );;
# Match the summands by their dimension vectors and construct actual
# isomorphisms. Transport the splittings along these isomorphisms.
idx := [ 1 .. 12 ];;
recovered := List( splits, s -> Source( s[1] ) );;
perm := List( L, x -> Position( List( recovered, dv ), dv( x ) ) );;
Assert( 0, Set( perm ) = idx );
parts := splits{perm};;
iso := List( idx, i -> First(
    BasisOfExternalHom( C, L[i], Source( parts[i][1] ) ), IsIsomorphism ) );;
Assert( 0, not fail in iso );
inc := List( idx, i -> PreCompose( C, iso[i], parts[i][1] ) );;
pr := List( idx, i -> PreCompose( C,
    parts[i][2], InverseForMorphisms( C, iso[i] ) ) );;
# Extend each basis map by zero. The rows of T are its coordinates
# in the independently computed endomorphism basis.
V := SetOfObjects( B );;
basis := Concatenation( List( V, x -> Concatenation(
    List( V, y -> BasisOfExternalHom( B, x, y ) ) ) ) );;
src := f -> ObjectIndex( Source( f ) );;
tgt := f -> ObjectIndex( Range( f ) );;
embed := f -> bt[8].embedding_on_morphisms( L[src( f )], f, L[tgt( f )] );;
extend := f -> PreCompose( C, pr[src( f )], PreCompose( C, embed( f ), inc[tgt( f )] ) );;
T := List( basis, f -> et[8].inverse_on_morphisms( 1, extend( f ), 1 ) );;
RankMat( T );
#! 56
U := T^-1;;
T*U = IdentityMat( 56 ) and U*T = IdentityMat( 56 );
#! true
# Express an arbitrary block in the endomorphism basis using T.
block := f -> PositionsProperty( basis, g -> src( g ) = src( f ) and tgt( g ) = tgt( f ) );;
image := f -> Sum( ListN( CoefficientsList( f ), T{block( f )},
    { c, row } -> c * row ), Zero( T[1] ) );;
Sum( List( V, x -> image( IdentityMorphism( B, x ) ) ) ) =
    CoefficientsList( IdentityMorphism( EndM.X1 ) );
#! true
# Right multiplication by each basis image acts on all 56 rows at once.
# Check every product, including zero products between unrelated blocks.
unit := IdentityMorphism( EndM.X1 );;
right := row -> EntriesOfHomalgMatrixAsListList( UnderlyingMatrix(
    HomomorphismStructureOnMorphisms( EndM, unit,
        MorphismConstructor( EndM, EndM.X1, row, EndM.X1 ) ) ) );;
products := List( T, row -> T * right( row ) );;
indices := [ 1 .. Length( basis ) ];;
checkProduct := { f, g, a } ->
    ( tgt( f ) <> src( g ) and IsZero( a ) ) or
    ( tgt( f ) = src( g ) and a = image( PreCompose( B, f, g ) ) );;
ForAll( indices, i -> ForAll( indices, j ->
    checkProduct( basis[i], basis[j], products[j][i] ) ) );
#! true
# Number the arrows in the displayed order. A pair [i,j] means
# first traverse arrow i, then arrow j. For these choices of
# irreducibles the first term of each mesh has coefficient one
# and every remaining term has coefficient minus one.
Q := AuslanderReitenQuiver( C, L );;
ListN( IndicesOfSources( Q ), IndicesOfTargets( Q ), { i, j } -> [ i, j ] );
#! [ [ 1, 2 ], [ 3, 2 ], [ 4, 2 ], [ 5, 1 ], [ 5, 3 ], [ 5, 4 ],
#!   [ 6, 5 ], [ 7, 5 ], [ 8, 5 ], [ 9, 6 ], [ 9, 7 ], [ 9, 8 ],
#!   [ 10, 9 ], [ 11, 9 ], [ 12, 9 ] ]
meshes := MeshRelations( C, L );;
List( meshes, r -> List( r.terms, t -> t[2] ) );
#! [ [ [ 9, 4 ] ], [ [ 4, 1 ], [ 5, 2 ], [ 6, 3 ] ], [ [ 7, 5 ] ],
#!   [ [ 8, 6 ] ], [ [ 10, 7 ], [ 11, 8 ], [ 12, 9 ] ],
#!   [ [ 14, 10 ] ], [ [ 15, 11 ] ], [ [ 13, 12 ] ] ]
Set( meshes, r -> List( r.terms, t -> t[1] ) );
#! [ [ 1 ], [ 1, -1, -1 ] ]
# Evaluate the meshes on the minimal generators of B. This gives
# a surjection from the mesh algebra to the category algebra.
# Equality of dimensions proves that these relations suffice.
arrows := MinimalSetOfGeneratingMorphisms( B );;
path := { D, gens, w } -> PreCompose( D, gens[w[1]], gens[w[2]] );;
relation := { D, objects, gens, r } -> LinearCombinationOfMorphisms( D,
    objects[r.source], List( r.terms, t -> t[1] ),
    List( r.terms, t -> path( D, gens, t[2] ) ), objects[r.target] );;
List( arrows, src ) = IndicesOfSources( Q ) and List( arrows, tgt ) = IndicesOfTargets( Q )
  and ForAll( meshes, r -> IsZeroForMorphisms( B, relation( B, V, arrows, r ) ) );
#! true
D := k[PathCategory( Q )];;
rels := List( meshes, r -> relation( D, SetOfObjects( D ),
    SetOfGeneratingMorphisms( D ), r ) );;
R := AlgebroidFromDataTables( D / rels );;
[ Dimension( R ), IsAdmissibleAlgebroid( R ) ];
#! [ 56, true ]
# Compute the global dimension from minimal projective resolutions
# of the simple presheaves over the mesh presentation.
P := PreSheaves( R );;
syz := x -> KernelObject( P, EpimorphismFromProjectiveCoverObject( P, x ) );;
s0 := SimpleObjects( P );;
s1 := List( s0, syz );;
s2 := List( s1, syz );;
ForAll( s2, x -> IsZeroForObjects( P, syz( x ) ) );
#! true
pds := List( idx, i -> Number( [ s1[i], s2[i] ], x -> not IsZeroForObjects( P, x ) ) );;
pds;
#! [ 2, 2, 2, 2, 2, 2, 2, 2, 1, 0, 0, 0 ]
# Compute the first three minimal injective terms for each projective.
envelope := x -> MonomorphismIntoInjectiveEnvelopeObject( P, x );;
nextTerm := f -> envelope( CokernelObject( P, f ) );;
i0 := List( IndecomposableProjectiveObjects( P ), envelope );;
i1 := List( i0, nextTerm );;
i2 := List( i1, nextTerm );;
# A term is projective precisely when its projective cover is invertible.
proj := f -> IsIsomorphism( EpimorphismFromProjectiveCoverObject( P, Range( f ) ) );;
ForAll( Concatenation( i0, i1 ), proj );
#! true
ForAll( i2, f -> IsZeroForObjects( P, Range( f ) ) or not proj( f ) );
#! true
terms := [ i0, i1, i2 ];;
dds := List( idx, i -> First( [ 0, 1, 2, infinity ],
    d -> d = infinity or not proj( terms[d+1][i] ) ) );;
dds;
#! [ infinity, infinity, infinity, infinity, 2, 2, 2, 2, 2, 2, 2, 2 ]
[ Maximum( pds ), Minimum( dds ) ];
#! [ 2, 2 ]
#! @EndExample
#! @EndChunk
