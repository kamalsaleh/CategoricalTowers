# SPDX-License-Identifier: GPL-2.0-or-later
#! @BeginChunk ValuedMeshesB2
#! Let $E=k[t]/(t^2+t+1)$ for $k=\mathbb Q$ or $\mathbb F_2$.
#! Use the triangular example from <Package>FpLinearCategories</Package>.
#! A presheaf is given by a $k$-linear map $V\to U$, with $U$ an
#! $E$-vector space. After splitting off the kernel, write $W$ for
#! the image. Split off the largest $E$-subspace $W\cap tW$ of $W$.
#! In the quotient a $k$-basis of the remaining image is independent
#! over $E$, since the image has zero intersection with its translate
#! by $t$. This gives the four indecomposables below, in order
#! $0\to E$, $k\to E$, $E\to E$, $k\to 0$.
#! @Example
LoadPackage( "FunctorCategories", false );;
ReadPackage( "FpLinearCategories", "examples/GabrielSpecies.g" );;
representatives := function( C )
    local V, k, o, l, d, t, i, objects;
    V := Target( C );
    k := CommutativeSemiringOfLinearCategory( C );
    o := 0 / V;
    l := 1 / V;
    d := 2 / V;
    t := CategoryOfRowsMorphism( d, HomalgMatrix( [ [0,1], [-1,-1] ], 2, 2, k ), d );
    i := CategoryOfRowsMorphism( l, HomalgMatrix( [ [1,0] ], 1, 2, k ), d );
    objects := List( [ ZeroMorphism( o, d ), i, IdentityMorphism( d ) ],
        f -> CreatePreSheafByValues( C, [ d, Source( f ) ], [ t, f ] ) );
    return Concatenation( objects, [ CreatePreSheafByValues( C, [ o, l ],
        [ IdentityMorphism( o ), ZeroMorphism( l, o ) ] ) ] );
end;;
C := PreSheaves( A );;
L := representatives( C );;
S := AuslanderReitenSpecies( C, L );;
[ IndicesOfSources( S ), IndicesOfTargets( S ), ArrowValuations( S ) ];
#! [ [ 1, 2, 3 ], [ 2, 3, 4 ], [ [ 1, 2 ], [ 2, 1 ], [ 1, 2 ] ] ]
List( L, x -> Position( L, AuslanderReitenTranslate( C, L, x ) ) );
#! [ fail, fail, 1, 2 ]
#! @EndExample
#! The first two objects are projective. Both remaining vertices have
#! two incoming irreducible basis vectors over $k$. Over the source
#! division algebras their multiplicities are two and one respectively.
#! @Example
meshes := ValuedMeshRelations( C, L );;
List( meshes, m -> [ m.source, m.target, Length( m.components ) ] );
#! [ [ 1, 3, 2 ], [ 2, 4, 1 ] ]
ForAll( meshes, m -> IsZeroForMorphisms( C,
    Sum( List( m.components, p -> PreCompose( C, p[1], p[2] ) ) ) ) );
#! true
#! @EndExample
#! @EndChunk
