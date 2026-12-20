# SPDX-License-Identifier: GPL-2.0-or-later
gap> LoadPackage( "FunctorCategories", false );;
gap> START_TEST( "ValuedMeshesB2" );
gap> ReadPackage( "FunctorCategories", "examples/ValuedMeshesB2.g" );;

# Compute the kernel on the balanced tensor product independently.
# For the first mesh use both incoming basis elements over k. For
# the second mesh the first incoming element alone is a basis over E.
gap> check := function( C, L )
>     local S, arrows, relations, m, i, left, right, products, kernel,
>           coeffs, term, path, orbit, seq, r, s;
>     S := AuslanderReitenQuiver( C, L );
>     Assert( 0, ForAll( L, IsWellDefined ) );
>     Assert( 0, List( SetOfObjects( S ), SpeciesRepresentative ) = L );
>     Assert( 0, List( SetOfObjects( S ), v -> Dimension( ResidueDivisionAlgebra( v ) ) ) = [ 2, 1, 2, 1 ] );
>     Assert( 0, ArrowValuations( S ) = [ [1,2], [2,1], [1,2] ] );
>     Assert( 0, List( L, x -> Length( IrreducibleMorphismsEndingIn( C, L, x ) ) ) = [ 0, 2, 2, 2 ] );
>     Assert( 0, List( L, x -> Length( IrreducibleMorphismsStartingIn( C, L, x ) ) ) = [ 2, 2, 2, 0 ] );
>     Assert( 0, List( L, x -> Position( L, AuslanderReitenTranslate( C, L, x ) ) ) = [ fail, fail, 1, 2 ] );
>     Assert( 0, ForAll( L{[1,2]}, x -> AlmostSplitSequenceEndingIn( C, L, x ) = fail ) );
>     relations := MeshRelations( C, L );
>     Assert( 0, List( relations, m -> [ m.source, m.target, Length( m.components ) ] ) = [ [1,3,2], [2,4,1] ] );
>     arrows := SetOfMorphisms( S );
>     for m in relations do
>         i := m.source;
>         seq := AlmostSplitSequenceEndingIn( C, L, L[m.target] );
>         Assert( 0, IsMonomorphism( seq[1] ) and IsEpimorphism( seq[2] ) );
>         Assert( 0, IsZeroForMorphisms( PreCompose( seq[1], seq[2] ) ) );
>         Assert( 0, IsZeroForMorphisms( Sum( List( m.components, p -> PreCompose( p[1], p[2] ) ) ) ) );
>         left := IrreducibleMorphismBasis( arrows[i] );
>         right := IrreducibleMorphismBasis( arrows[i+1] ){[ 1 .. 3-i ]};
>         products := Concatenation( List( right, g -> List( left, f -> CoefficientsOfMorphism( PreCompose( f, g ) ) ) ) );
>         kernel := NullspaceMat( products );
>         Assert( 0, Length( kernel ) = 3-i );
>         coeffs := List( right, g -> List( left, f -> Zero( CommutativeSemiringOfLinearCategory( C ) ) ) );
>         for term in m.terms do
>             path := term[2];
>             Assert( 0, List( path, p -> p[1] ) = [ i, i+1 ] );
>             r := path[2][2];
>             s := path[1][2];
>             coeffs[r][s] := coeffs[r][s] + term[1];
>         od;
>         orbit := List( SourceActionMatrices( arrows[i] ), M -> Flat( coeffs * M ) );
>         Assert( 0, RankMat( orbit ) = Length( kernel ) );
>         Assert( 0, RankMat( Concatenation( orbit, kernel ) ) = Length( kernel ) );
>     od;
> end;;
gap> check( C, L );
gap> F := PreSheaves( triangle( HomalgRingOfIntegers( 2 ) ) );;
gap> check( F, representatives( F ) );
gap> STOP_TEST( "ValuedMeshesB2", 1 );
