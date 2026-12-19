# SPDX-License-Identifier: GPL-2.0-or-later
#! @BeginChunk QuaternionDualNumbers
#! Let $D$ be the Hamilton quaternions over the rationals. We use
#! the two matrix units $E_{12},E_{21}$, a central square-zero element
#! and the Hamilton generators to present $M_2(D[\varepsilon]/(\varepsilon^2))$.
#! @Example
LoadPackage( "FunctorCategories", false );;
k := HomalgFieldOfRationals( );;
ii := [ [0,1,0,0], [-1,0,0,0], [0,0,0,-1], [0,0,1,0] ];;
jj := [ [0,0,1,0], [0,0,0,1], [-1,0,0,0], [0,-1,0,0] ];;
base := [ IdentityMat(2), [ [0,1], [0,0] ], [ [0,0], [1,0] ], [ [0,0], [0,1] ] ];;
eps := [ [0,1], [0,0] ];;
ms := List( Cartesian( base, [ IdentityMat(2), eps ], [ IdentityMat(4), ii, jj, ii*jj ] ),
    p -> KroneckerProduct( p[1], KroneckerProduct( p[2], p[3] ) ) );;
words := List( Cartesian( [ [], [1], [2], [2,1] ], [ [], [3] ], [ [], [4], [5], [4,5] ] ), Concatenation );;
gen := ms{[9,17,5,2,3]};;
bs := List( ms, Flat );;
coords := m -> SolutionMat( bs, Flat( m ) );;
right := List( gen, a -> List( ms, b -> coords( b*a ) ) );;
left := List( gen, a -> List( ms, b -> coords( a*b ) ) );;
A := AlgebroidFromDataTables( [ k, "q(u)[x:u->u,y:u->u,z:u->u,i:u->u,j:u->u]",
    [ [ words ] ], [ right ], [ left ], false, fail ] );;
# E22 is a proper nonzero idempotent at the unique vertex.
SetIsBasicAlgebroid( A, false );
B := BasicAlgebroid( A );;
[ Dimension( A ), Dimension( B ) ];
#! [ 32, 8 ]
mor := MoritaEquivalenceOfPreSheaves( A );;
G := mor.backward;;
PB := PreSheaves( B );;
PA := PreSheaves( A );;
Y := YonedaEmbeddingOfSourceCategory( PB );;
#! @EndExample
#! The quaternion generators and the central element act on the corner by restriction. Identify
#! their coordinates using the actual corner embedding.
#! @Example
J := EmbeddingFunctorOfBasicAlgebroidIntoIdempotentCompletion( A );;
arrows := BasisOfExternalHom( B, B.X1, B.X1 );;
rows := List( arrows, b -> CoefficientsList( UnderlyingMorphism( ApplyFunctor( J, b ) ) ) );;
corner := a -> LinearCombinationOfMorphisms( B, B.X1,
    SolutionMat( rows, CoefficientsList( PreCompose( UnderlyingMorphism(
        ApplyFunctor( J, IdentityMorphism( B.X1 ) ) ), a ) ) ), arrows, B.X1 );;
d := ApplyFunctor( Y, corner( A.z ) );;
p := CokernelProjection( PB, d );;
u := ColiftAlongEpimorphism( PB, p, d );;
S := Range( p );;
gp := ApplyFunctor( G, p );;
gu := ApplyFunctor( G, u );;
GS := Range( gp );;
[ RankOfObject( S( B.X1 ) ), RankOfObject( GS( A.u ) ) ];
#! [ 4, 8 ]
#! @EndExample
#! The representable is projective, and the equivalence preserves
#! projectives. Each exact pair identifies its kernel with its target.
#! @Example
SetIsProjective( Source( gp ), true );
small := ExtDataOfPeriodicSelfExtension( PB, u, p );;
large := ExtDataOfPeriodicSelfExtension( PA, gu, gp );;
List( [ 0 .. 4 ], small.dimension );
#! [ 4, 4, 4, 4, 4 ]
List( [ 0 .. 4 ], large.dimension );
#! [ 4, 4, 4, 4, 4 ]
#! @EndExample
#! @EndChunk
