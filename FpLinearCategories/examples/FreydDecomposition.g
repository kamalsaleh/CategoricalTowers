# SPDX-License-Identifier: GPL-2.0-or-later
#! @BeginChunk FreydDecomposition
#! In the Freyd category of the additive closure of the rational path
#! algebroid $u\to v$, decompose the object presented by the single
#! relation $(0,a,2a)$ from $u$ to $u\oplus v\oplus v$.
#! Write $P_u,P_v$ for the representables and $S_v$ for the cokernel
#! of the induced map $P_u\to P_v$. We use dimensions of maps from
#! the representables to identify candidates, then verify isomorphisms.
#! @Example
LoadPackage( "FpLinearCategories", false );;
k := HomalgFieldOfRationals( );;
A := AlgebroidFromDataTables( k[PathCategory( FinQuiver( "q(u,v)[a:u->v]" ) )] );;
D := AdditiveClosure( A );;
F := FreydCategory( D );;
Pu := AsFreydCategoryObject( AsAdditiveClosureObject( A.u ) );;
Pv := AsFreydCategoryObject( AsAdditiveClosureObject( A.v ) );;
S := FreydCategoryObject( AsAdditiveClosureMorphism( A.a ) );;
a := AsAdditiveClosureMorphism( A.a );;
u := Source( a );;
v := Range( a );;
r := UniversalMorphismIntoDirectSum( D, [ u, v, v ], u,
    [ ZeroMorphism( D, u, u ), a, 2*a ] );;
Assert( 0, IsWellDefined( r ) );
M := FreydCategoryObject( r );;
dim := x -> List( [ Pu, Pv ], p -> DimensionOfExternalHom( F, p, x ) );;
[ dim( M ), DimensionOfExternalHom( F, M, M ) ];
#! [ [ 2, 2 ], 5 ]
dec := KrullSchmidtDecompositionOfObjectOrFail( F, M );;
summands := List( dec[1], Source );;
ForAll( summands, x -> IsIndecomposableObjectOrFail( x ) = true );
#! true
IsCompleteFamilyOfPrimitiveOrthogonalIdempotentsOrFail( F, M, ListN( dec[2], dec[1], { p, i } -> PreCompose( F, p, i ) ) );
#! true
expected := [ Pu, Pv, S ];;
List( expected, dim );
#! [ [ 1, 0 ], [ 1, 1 ], [ 0, 1 ] ]
matches := List( summands, x -> Position( List( expected, dim ), dim( x ) ) );;
ids := [ 1 .. 3 ];;
SortedList( matches ) = ids;
#! true
ForAll( ids, i -> ForAny( BasisOfExternalHom( F,
    summands[i], expected[matches[i]] ), IsIsomorphism ) );
#! true
# Verify both biproduct identities modulo the Freyd relations.
IsCongruentForMorphisms( F,
    Sum( ids, i -> PreCompose( F, dec[2][i], dec[1][i] ) ),
    IdentityMorphism( F, M ) );
#! true
entry := { i, j } -> PreCompose( F, dec[1][i], dec[2][j] );;
ForAll( ids, i -> ForAll( ids, j ->
    ( i = j and IsCongruentForMorphisms( F, entry( i, j ),
        IdentityMorphism( F, summands[i] ) ) ) or
    ( i <> j and IsZeroForMorphisms( F, entry( i, j ) ) ) ) );
#! true
#! @EndExample
#! @EndChunk
