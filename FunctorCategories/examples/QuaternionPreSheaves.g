# SPDX-License-Identifier: GPL-2.0-or-later
#! @BeginChunk QuaternionPreSheaves
#! Use the matrix algebra and quaternion corner from the example
#! <C>QuaternionMorita.g</C> in <Package>FpLinearCategories</Package>.
#! @Example
LoadPackage( "FunctorCategories", false );;
ReadPackage( "FpLinearCategories", "examples/QuaternionMorita.g" );;
mor := MoritaEquivalenceOfPreSheaves( A );;
F := mor.forward;;
G := mor.backward;;
PA := PreSheaves( A );;
PB := PreSheaves( B );;
Y := YonedaEmbeddingOfSourceCategory( PA );;
YB := YonedaEmbeddingOfSourceCategory( PB );;
R := ApplyFunctor( Y, A.X1 );;
P := ApplyFunctor( YB, B.X1 );;
M := ApplyFunctor( G, P );;
[ RankOfObject( R( A.X1 ) ), RankOfObject( ApplyFunctor( F, R )( B.X1 ) ),
  RankOfObject( P( B.X1 ) ), RankOfObject( M( A.X1 ) ) ];
#! [ 16, 8, 4, 8 ]
#! @EndExample
#! The regular module of the matrix algebra corresponds to two
#! copies of the quaternion regular module. The latter corresponds
#! to a simple module of rational dimension eight.
#! @Example
u := ApplyNaturalTransformation( mor.unit, M );;
c := ApplyNaturalTransformation( mor.counit, P );;
[ IsIsomorphism( u ), IsIsomorphism( c ) ];
#! [ true, true ]
#! @EndExample
#! @EndChunk
