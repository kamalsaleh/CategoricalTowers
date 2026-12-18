#! @BeginChunk MoritaEquivalenceOfPreSheaves

#! The regular module and a simple module over the matrix algebra.
#! Let $A$ have one object $x$ with endomorphism algebra $M_2(k)$.
#! Its basic algebroid $B$ has one object $b$ with endomorphism algebra $k$.

#! @Example
LoadPackage( "FunctorCategories", false );;
k := HomalgFieldOfRationals( );;
V := CategoryOfRows( k );;
A := AlgebroidFromDataTables( DataTablesOfLinearCategory( V, [ 2 / V ] ) );;
B := BasicAlgebroid( A );;
[ Dimension( A ), Dimension( B ), SetOfGeneratingMorphisms( B ) ];
#! [ 4, 1, [ ] ]
PA := PreSheaves( A );;
PB := PreSheaves( B );;
x := A.X1;;
b := B.X1;;
D := FunctorToAdditiveClosureOfBasicAlgebroid( A );;
ObjectList( ApplyFunctor( D, x ) ) = [ b, b ];
#! true
#! @EndExample

#! The representable presheaf $P = A(-,x)$ is the regular module.
#! In this presentation one of the generators is a rank-one idempotent.
#! Its image under Yoneda cuts out a simple summand $S$ of $P$.

#! @Example
Y := YonedaEmbeddingOfSourceCategory( PA );;
P := ApplyFunctor( Y, x );;
e := First( SetOfGeneratingMorphisms( A ), f -> PreCompose( f, f ) = f );;
p := ApplyFunctor( Y, e );;
S := ImageObject( PA, p );;
[ RankOfObject( P( x ) ), RankOfObject( S( x ) ) ];
#! [ 4, 2 ]
#! @EndExample

#! A presheaf on $B$ is determined by its value at $b$.
#! Send $M$ to the image of $M(e)$ and restrict each natural
#! transformation to these images. The projection on the regular module
#! becomes a rank-one projection on a two-dimensional space.

#! @Example
F := MoritaEquivalenceToPreSheavesOfBasicAlgebroid( A );;
G := MoritaEquivalenceFromPreSheavesOfBasicAlgebroid( A );;
[ IsIdenticalObj( SourceOfFunctor( F ), PA ),
  IsIdenticalObj( RangeOfFunctor( F ), PB ) ];
#! [ true, true ]
[ RankOfObject( ApplyFunctor( F, P )( b ) ),
  RankOfObject( ApplyFunctor( F, S )( b ) ) ];
#! [ 2, 1 ]
fp := ApplyFunctor( F, p );;
[ IsWellDefined( fp ), RankOfObject( ImageObject( fp )( b ) ) ];
#! [ true, 1 ]
#! @EndExample

#! To go back, extend a presheaf $N$ on $B$ to direct sums and
#! precompose with $D$. For each summand of $D(x)$ take a copy of
#! the corresponding value of $N$. Contravariance reverses the order
#! of the block indices since $N(a)$ goes from $N(y)$ to $N(x)$
#! for $a:x \to y$ in the additive closure.
#! The unit gives an explicit isomorphism from $S$ to $G(F(S))$.
#! The counit gives one from $F(G(N))$ to $N$. The two ways of
#! cancelling a round trip agree by the triangle identities.

#! @Example
unit := UnitOfMoritaEquivalenceOfPreSheaves( A );;
counit := CounitOfMoritaEquivalenceOfPreSheaves( A );;
N := ApplyFunctor( F, S );;
u := ApplyNaturalTransformation( unit, S );;
c := ApplyNaturalTransformation( counit, N );;
[ IsIsomorphism( u ), IsIsomorphism( c ) ];
#! [ true, true ]
IsOne( PreCompose( PB, ApplyFunctor( F, u ), c ) );
#! true
v := ApplyNaturalTransformation( unit, ApplyFunctor( G, N ) );;
IsOne( PreCompose( PA, v, ApplyFunctor( G, c ) ) );
#! true
#! @EndExample

#! A nonsplit quotient over the dual numbers.
#! Take two copies of the unique object of $R = k[z]/(z^2)$.
#! The resulting algebroid $C$ has two isomorphic objects.
#! Its basic algebroid $L$ has just one. In the basis $(1,z)$,
#! multiplication by $z$ is given by the matrix $m$.

#! @Example
m := [ [ 0, 1 ], [ 0, 0 ] ];;
R := AlgebroidFromDataTables( [ k, "q(u)[z:u->u]", [ [ [ [], [1] ] ] ],
    [ [ m ] ], [ [ m ] ], true, fail ] );;
C := AlgebroidFromDataTables( DataTablesOfLinearCategory( R, [ R.u, R.u ] ) );;
L := BasicAlgebroid( C );;
PL := PreSheaves( L );;
PC := PreSheaves( C );;
H := MoritaEquivalenceFromPreSheavesOfBasicAlgebroid( C );;
[ Dimension( C ), Dimension( L ) ];
#! [ 8, 2 ]
#! @EndExample

#! A generator of the radical acts on the representable by $d$.
#! Its cokernel is the simple presheaf. Transport the quotient map
#! to presheaves on $C$ and read off the two dimension vectors.

#! @Example
r := RadicalOfLinearCategory( L )[1];;
d := ApplyFunctor( YonedaEmbeddingOfSourceCategory( PL ), r );;
q := CokernelProjection( PL, d );;
h := ApplyFunctor( H, q );;
dims := M -> List( SetOfObjects( C ), v -> RankOfObject( M( v ) ) );;
[ dims( Source( h ) ), dims( Range( h ) ) ];
#! [ [ 2, 2 ], [ 1, 1 ] ]
[ IsWellDefined( h ), IsEpimorphism( h ) ];
#! [ true, true ]
hd := ApplyFunctor( H, d );;
[ IsZeroForMorphisms( hd ), IsZeroForMorphisms( PreCompose( hd, h ) ) ];
#! [ false, true ]
#! @EndExample

#! Every map back from the simple presheaf becomes zero after
#! composition with $h$. By linearity it suffices to check a basis.
#! Thus $h$ has no section and its target is not projective.

#! @Example
ForAll( BasisOfExternalHom( PC, Range( h ), Source( h ) ),
    f -> IsZeroForMorphisms( PreCompose( f, h ) ) );
#! true
#! @EndExample

#! Transport the quotient back. Naturality of the counit identifies
#! the resulting map with the original quotient, including its target.

#! @Example
K := MoritaEquivalenceToPreSheavesOfBasicAlgebroid( C );;
eps := CounitOfMoritaEquivalenceOfPreSheaves( C );;
s := ApplyNaturalTransformation( eps, Source( q ) );;
t := ApplyNaturalTransformation( eps, Range( q ) );;
[ IsIsomorphism( s ), IsIsomorphism( t ) ];
#! [ true, true ]
IsCongruentForMorphisms( PL, PreCompose( PL, ApplyFunctor( K, h ), t ),
    PreCompose( PL, s, q ) );
#! true
#! @EndExample

#! @EndChunk
