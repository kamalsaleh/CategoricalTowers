# SPDX-License-Identifier: GPL-2.0-or-later
#! @BeginChunk AuslanderReitenAndExt
#! Let $A$ be the rational path algebroid of $1\to2\to3$ with the
#! length-two path set to zero. Its presheaves have arrows pointing
#! to the left. Check admissibility before constructing the category
#! so that projective covers are available.
#! @Example
LoadPackage( "FunctorCategories", false );;
k := HomalgFieldOfRationals( );;
D := k[PathCategory( FinQuiver( "q(u,v,w)[a:u->v,b:v->w]" ) )];;
A := AlgebroidFromDataTables( D / [ PreCompose( D, D.a, D.b ) ] );;
IsAdmissibleAlgebroid( A );
#! true
C := PreSheaves( A );;
S := SimpleObjects( C );;
dimvec := M -> List( SetOfObjects( A ), x -> RankOfObject( M( x ) ) );;
List( S, dimvec );
#! [ [ 1, 0, 0 ], [ 0, 1, 0 ], [ 0, 0, 1 ] ]
#! @EndExample
#! We can translate an individual module before enumerating the
#! indecomposables. For $S_3$ we obtain $\tau S_3\cong S_2$.
#! The middle term of its almost split sequence is the projective $P_3$.
#! @Example
dimvec( AuslanderReitenTranslate( C, S[3] ) );
#! [ 0, 1, 0 ]
ar := AlmostSplitSequenceEndingIn( C, S[3] );;
[ dimvec( Source( ar[2] ) ), IsProjective( Source( ar[2] ) ), IsSplitEpimorphism( ar[2] ) ];
#! [ [ 0, 1, 1 ], true, false ]
#! @EndExample
#! To discover all vertices start with the injectives and close under
#! predecessors. A nonzero map from an omitted indecomposable into an
#! injective would factor through arbitrarily long paths of radical maps
#! among the discovered objects. When the search closes, the endomorphism
#! algebra of their finite direct sum has nilpotent radical, ruling this out.
#! @Example
L := IndecomposableObjectsByAuslanderReiten( C );;
SortedList( List( L, dimvec ) );
#! [ [ 0, 0, 1 ], [ 0, 1, 0 ], [ 0, 1, 1 ], [ 1, 0, 0 ], [ 1, 1, 0 ] ]
Q := AuslanderReitenQuiver( C );;
[ NumberOfObjects( Q ), NumberOfMorphisms( Q ) ];
#! [ 5, 4 ]
#! @EndExample
#! Compute the Ext matrices with the first argument indexing the rows.
#! The two arrows occur in degree one and the defining relation in
#! degree two. The projective dimensions of the simples are $0,1,2$.
#! @Example
ext := n -> List( S, M -> List( S, N -> DimensionOfExt( C, M, N, n ) ) );;
ext( 1 );
#! [ [ 0, 0, 0 ], [ 1, 0, 0 ], [ 0, 1, 0 ] ]
ext( 2 );
#! [ [ 0, 0, 0 ], [ 0, 0, 0 ], [ 1, 0, 0 ] ]
ext( 3 );
#! [ [ 0, 0, 0 ], [ 0, 0, 0 ], [ 0, 0, 0 ] ]
#! @EndExample
#! Take generators of $\operatorname{Ext}^1(S_2,S_1)$ and
#! $\operatorname{Ext}^1(S_3,S_2)$ and splice their short exact sequences.
#! This yields $0\to S_1\to P_2\to P_3\to S_3\to 0$.
#! Since $P_3$ is projective, the connecting map from
#! $\operatorname{Ext}^1(S_2,S_1)$ to $\operatorname{Ext}^2(S_3,S_1)$
#! is an isomorphism. It is the Yoneda product with the second extension,
#! so the splice represents a nonzero generator.
#! @Example
alpha := BasisOfExtOne( C, S[2], S[1] )[1];;
beta := BasisOfExtOne( C, S[3], S[2] )[1];;
differential := PreCompose( C, alpha[2], beta[1] );;
[ IsProjective( Source( differential ) ), IsProjective( Range( differential ) ) ];
#! [ true, true ]
[ IsZeroForMorphisms( C, PreCompose( C, alpha[1], differential ) ),
  IsZeroForMorphisms( C, PreCompose( C, differential, beta[2] ) ) ];
#! [ true, true ]
#! @EndExample
#! We can also construct the degree-two sequence directly. Check that
#! the projective and injective representatives have the same dimension.
#! @Example
xi := BasisOfExt( C, S[3], S[1], 2 )[1];;
List( xi, f -> [ dimvec( Source( f ) ), dimvec( Range( f ) ) ] );
#! [ [ [ 1, 0, 0 ], [ 1, 1, 0 ] ], [ [ 1, 1, 0 ], [ 0, 1, 1 ] ],
#!   [ [ 0, 1, 1 ], [ 0, 0, 1 ] ] ]
[ Length( BasisOfExtByProjectives( C, S[3], S[1], 2 ) ),
  Length( BasisOfExtByInjectives( C, S[3], S[1], 2 ) ) ];
#! [ 1, 1 ]
#! @EndExample
#! Compose in the order of the Ext arguments. The rightmost short exact
#! sequence in the splice is applied first. Compare the resulting class
#! with the explicit splice, then reconstruct a representative.
#! @Example
v := CoefficientsOfExtension( C, S[3], S[2], 1, beta );;
w := CoefficientsOfExtension( C, S[2], S[1], 1, alpha );;
vw := YonedaProduct( C, [ S[3], S[2], S[1] ], 1, 1, v, w );;
vw = CoefficientsOfExtension( C, S[3], S[1], 2, [ alpha[1], differential, beta[2] ] );
#! true
eta := ExtensionFromCoefficients( C, S[3], S[1], 2, vw );;
CoefficientsOfExtension( C, S[3], S[1], 2, eta ) = vw;
#! true
#! @EndExample
#! @EndChunk
