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
#! The only minimal relation is forced by truncation. It gives no
#! obstruction to quadraticity through degree three.
#! @Example
T := GradedYonedaPresentation( Y, [ s ] );;
[ T.generator_degrees, T.relations, T.truncation_degrees, T.quadratic ];
#! [ [ 1 ], [  ], [ 4 ], true ]
#! @EndExample
#! For $k[x]/(x^3)$ the Ext dimensions are again one in every degree,
#! but the square of the degree-one class vanishes. We need a second
#! generator in degree two. Write $u,v$ for the two generators.
#! @Example
A3 := AlgebroidFromDataTables( U / [ U.x^3 ] );;
C3 := PreSheaves( A3 : check_admissibility := true );;
Y3 := TruncatedYonedaCategory( C3, 4 );;
s3 := ObjectConstructor( Y3, SimpleObjects( C3 )[1] );;
R := GradedYonedaPresentation( Y3, [ s3 ] );;
[ R.generator_degrees, R.generated_in_degree_one, R.quadratic ];
#! [ [ 1, 2 ], false, false ]
u := R.generators[1];;
v := R.generators[2];;
[ IsZeroForMorphisms( PreCompose( u, u ) ), PreCompose( u, v ) = PreCompose( v, u ) ];
#! [ true, true ]
[ R.relation_degrees, R.truncation_degrees ];
#! [ [ 2, 3 ], [ 5, 6 ] ]
#! @EndExample
#! Thus through degree four the minimal relations are $u^2=0$ and
#! $uv=vu$. The cutoff also kills $vuv$ and $v^3$.
#! @EndChunk
