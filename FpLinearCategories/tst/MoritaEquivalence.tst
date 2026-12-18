# SPDX-License-Identifier: GPL-2.0-or-later
gap> LoadPackage( "FpLinearCategories", false );;
gap> START_TEST( "MoritaEquivalence.tst" );

# Check the corner spaces and their multiplication before using Freyd categories.
gap> check_corners := function ( A )
>     local B, K, J, image, X, Y, Z, maps, d, f, g;
>     B := BasicAlgebroid( A );
>     K := IdempotentCompletion( A );
>     J := EmbeddingFunctorOfBasicAlgebroidIntoIdempotentCompletion( A );
>     Assert( 0, IsIdenticalObj( SourceOfFunctor( J ), B ) and IsIdenticalObj( RangeOfFunctor( J ), K ) );
>     image := x -> ApplyFunctor( J, x );
>     for X in SetOfObjects( B ) do
>         Assert( 0, IsWellDefined( image( X ) ) and IsOne( image( IdentityMorphism( X ) ) ) );
>         for Y in SetOfObjects( B ) do
>             maps := BasisOfExternalHom( B, X, Y );
>             d := Length( BasisOfExternalHom( K, image( X ), image( Y ) ) );
>             Assert( 0, Length( maps ) = d and ForAll( maps, f -> IsWellDefined( image( f ) ) ) );
>             Assert( 0, d = 0 or RankMat( List( maps, f -> CoefficientsOfMorphism( K, image( f ) ) ) ) = d );
>             for Z in SetOfObjects( B ) do
>                 for f in maps do
>                     for g in BasisOfExternalHom( B, Y, Z ) do
>                         Assert( 0, image( PreCompose( f, g ) ) = PreCompose( image( f ), image( g ) ) );
>                     od;
>                 od;
>             od;
>         od;
>     od;
> end;;

# The single vertex of M_2(k) splits into two copies of one projective.
gap> check_matrix := function ( k )
>     local C, A, B, D, E, F, G, P, Q, x, y, z, a, b, f, g;
>     C := CategoryOfRows( k );
>     A := AlgebroidFromDataTables( DataTablesOfLinearCategory( C, [ ObjectConstructor( C, 2 ) ] ) );
>     B := BasicAlgebroid( A );
>     check_corners( A );
>     Assert( 0, not HasFreydCategory( AdditiveClosure( A ) ) and not HasFreydCategory( AdditiveClosure( B ) ) );
>     Assert( 0, not HasMoritaEquivalenceToBasicAlgebroid( A ) and not HasMoritaEquivalenceFromBasicAlgebroid( A ) );
>     Assert( 0, IsBasicAlgebroid( B ) and Dimension( B ) = 1 );
>     Assert( 0, IsIdenticalObj( BasicAlgebroid( B ), B ) );
>     D := FunctorToAdditiveClosureOfBasicAlgebroid( A );
>     E := EmbeddingFunctorOfBasicAlgebroid( A );
>     Assert( 0, ObjectList( ApplyFunctor( D, A.X1 ) ) = [ B.X1, B.X1 ] );
>     Assert( 0, IsWellDefined( ApplyFunctor( E, B.X1 ) ) );
>     for a in BasisOfExternalHom( A, A.X1, A.X1 ) do
>         for b in BasisOfExternalHom( A, A.X1, A.X1 ) do
>             Assert( 0, ApplyFunctor( D, PreCompose( a, b ) ) =
>                 PreCompose( ApplyFunctor( D, a ), ApplyFunctor( D, b ) ) );
>         od;
>     od;
>     F := MoritaEquivalenceToBasicAlgebroid( A );
>     G := MoritaEquivalenceFromBasicAlgebroid( A );
>     P := FreydCategory( AdditiveClosure( A ) );
>     Q := FreydCategory( AdditiveClosure( B ) );
>     Assert( 0, IsIdenticalObj( SourceOfFunctor( F ), P ) and IsIdenticalObj( RangeOfFunctor( F ), Q ) );
>     Assert( 0, IsIdenticalObj( SourceOfFunctor( G ), Q ) and IsIdenticalObj( RangeOfFunctor( G ), P ) );
>     x := AsFreydCategoryObject( AsAdditiveClosureObject( A.X1 ) );
>     y := ApplyFunctor( F, x );
>     z := ApplyFunctor( G, y );
>     Assert( 0, IsWellDefined( y ) and IsWellDefined( z ) );
>     f := AsFreydCategoryMorphism( AsAdditiveClosureMorphism( A.g1 ) );
>     g := ApplyFunctor( G, ApplyFunctor( F, f ) );
>     Assert( 0, IsWellDefined( g ) and not IsZeroForMorphisms( g ) );
>     Assert( 0, IsZeroForMorphisms( PreCompose( g, g ) ) );
>     if Characteristic( k ) = 0 then
>         a := BasisOfExternalHom( P, x, z );
>         Assert( 0, Length( a ) = 4 );
>         Assert( 0, ForAny( Combinations( [1..4], 2 ), pair -> IsIsomorphism( Sum( a{pair} ) ) ) );
>         b := AsFreydCategoryObject( AsAdditiveClosureObject( B.X1 ) );
>         Assert( 0, ForAny( BasisOfExternalHom( Q, b, ApplyFunctor( F, ApplyFunctor( G, b ) ) ), IsIsomorphism ) );
>     fi;
> end;;
gap> k := HomalgFieldOfRationals( );;
gap> check_matrix( k );
gap> check_matrix( HomalgRingOfIntegers( 2 ) );

# The upper triangular algebra with basis 1, 1 + e_11, e_12.
# Splitting the shifted generator requires primary decomposition.
gap> right := [ [ [0,1,0], [-2,3,0], [0,0,1] ], [ [0,0,1], [0,0,2], [0,0,0] ] ];;
gap> left := [ [ [0,1,0], [-2,3,0], [0,0,2] ], [ [0,0,1], [0,0,1], [0,0,0] ] ];;
gap> A := AlgebroidFromDataTables( [ k, "q(u)[x:u->u,y:u->u]", [ [ [ [], [1], [2] ] ] ], [right], [left] ] );;
gap> B := BasicAlgebroid( A );;
gap> check_corners( A );
gap> [ Dimension( B ), NumberOfObjects( GabrielQuiver( B ) ), NumberOfMorphisms( GabrielQuiver( B ) ) ];
[ 3, 2, 1 ]

# Removing a repeated vertex preserves the nonzero composite of two arrows.
gap> D := k[PathCategory( FinQuiver( "q(X,Y,Z)[a:X->Y,b:Y->Z]" ) )];;
gap> A := AlgebroidFromDataTables( DataTablesOfLinearCategory( D, [ D.X, D.Y, D.Y, D.Z ] ) );;
gap> check_corners( A );
gap> Dimension( BasicAlgebroid( A ) );
6

# Two copies of the dual numbers and a nonprojective simple module.
gap> m := [ [0,1], [0,0] ];;
gap> R := AlgebroidFromDataTables( [ k, "q(u)[x:u->u]", [ [ [ [], [1] ] ] ], [ [m] ], [ [m] ], true ] );;
gap> A := AlgebroidFromDataTables( DataTablesOfLinearCategory( R, [ R.u, R.u ] ) );;
gap> B := BasicAlgebroid( A );;
gap> check_corners( A );
gap> [ Dimension( B ), Length( SetOfObjects( B ) ) ];
[ 2, 1 ]
gap> F := MoritaEquivalenceToBasicAlgebroid( A );;
gap> G := MoritaEquivalenceFromBasicAlgebroid( A );;
gap> x := FreydCategoryObject( AsAdditiveClosureMorphism( A.g1 ) );;
gap> z := ApplyFunctor( G, ApplyFunctor( F, x ) );;
gap> List( BasisOfExternalHom( x, z ), IsIsomorphism );
[ true ]
gap> IsCongruentForMorphisms( IdentityMorphism( z ), ApplyFunctor( G, ApplyFunctor( F, IdentityMorphism( x ) ) ) );
true

# Zero objects disappear. Already basic nonsplit algebroids are preserved.
gap> C := CategoryOfRows( k );;
gap> A := AlgebroidFromDataTables( DataTablesOfLinearCategory( C, [ ObjectConstructor( C, 0 ) ] ) );;
gap> SetOfObjects( BasicAlgebroid( A ) );
[  ]
gap> m := [ [0,1], [-1,0] ];;
gap> A := AlgebroidFromDataTables( [ k, "q(u)[x:u->u]", [ [ [ [], [1] ] ] ], [ [m] ], [ [m] ] ] );;
gap> IsIdenticalObj( BasicAlgebroid( A ), A );
true
gap> check_corners( A );
gap> STOP_TEST( "MoritaEquivalence.tst", 1 );
