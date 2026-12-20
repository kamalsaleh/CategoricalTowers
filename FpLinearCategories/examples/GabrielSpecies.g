# SPDX-License-Identifier: GPL-2.0-or-later
#! @BeginChunk GabrielSpecies
#! Put $E=k[t]/(t^2+t+1)$ for $k=\mathbb{Q}$ or $\mathbb{F}_2$.
#! Take two objects with endomorphism rings $E$ and $k$, respectively.
#! The only nonzero off-diagonal Hom is $E$ from the first to the second,
#! with basis $a,ta$. The matrix below is multiplication by $t$.
#! @Example
LoadPackage( "FpLinearCategories", false );;
triangle := function( k )
    local m, words, post, pre;
    m := One( k ) * [ [ 0, 1 ], [ -1, -1 ] ];
    words := [ [ [ [], [1] ], [ [2], [1,2] ] ], [ [], [ [] ] ] ];
    post := [ [ m, One( k ) * IdentityMat( 2 ) ], [ [], [] ] ];
    pre := [ [ m, [] ], [ m, [ [ One( k ), Zero( k ) ] ] ] ];
    return AlgebroidFromDataTables( [ k, "q(u,v)[t:u->u,a:u->v]", words, post, pre ] );
end;;
A := triangle( HomalgFieldOfRationals( ) );;
C := AdditiveClosure( A );;
S := GabrielSpecies( C );;
List( SetOfObjects( S ), v -> Dimension( ResidueDivisionAlgebra( v ) ) );
#! [ 2, 1 ]
ArrowValuations( S );
#! [ [ 1, 2 ] ]
a := SetOfMorphisms( S )[1];;
Length( IrreducibleMorphismBasis( a ) );
#! 2
SourceActionMatrices( a )[2];
#! [ [ 0, 1 ], [ -1, -1 ] ]
TargetActionMatrices( a ) = [ IdentityMat( 2 ) ];
#! true
#! @EndExample
#! The two ground-field basis vectors generate one copy over the source
#! field and two copies over the target field. These are precisely the
#! multiplicities in the minimal right and left almost split morphisms.
#! @Example
u := SpeciesRepresentative( Source( a ) );;
v := SpeciesRepresentative( Range( a ) );;
ObjectList( Source( MinimalRightAlmostSplitMorphism( v ) ) ) = ObjectList( u );
#! true
ObjectList( Range( MinimalLeftAlmostSplitMorphism( u ) ) ) = Concatenation( ObjectList( v ), ObjectList( v ) );
#! true
#! @EndExample
#! @EndChunk
