# SPDX-License-Identifier: GPL-2.0-or-later
gap> LoadPackage( "FunctorCategories", false );;
gap> START_TEST( "MoritaEquivalenceOfPreSheaves.tst" );
gap> check_morita := function ( A )
>     local B, PA, PB, F, G, unit, counit, Y, Z, check_A, check_B, a, b;
>     B := BasicAlgebroid( A );
>     PA := PreSheaves( A );
>     PB := PreSheaves( B );
>     F := MoritaEquivalenceToPreSheavesOfBasicAlgebroid( A );
>     G := MoritaEquivalenceFromPreSheavesOfBasicAlgebroid( A );
>     Assert( 0, IsIdenticalObj( SourceOfFunctor( F ), PA ) and IsIdenticalObj( RangeOfFunctor( F ), PB ) );
>     Assert( 0, IsIdenticalObj( SourceOfFunctor( G ), PB ) and IsIdenticalObj( RangeOfFunctor( G ), PA ) );
>     Assert( 0, not HasEmbeddingFunctorOfBasicAlgebroid( A ) );
>     Assert( 0, not HasMoritaEquivalenceToBasicAlgebroid( A ) and not HasMoritaEquivalenceFromBasicAlgebroid( A ) );
>     unit := M -> ApplyNaturalTransformation( UnitOfMoritaEquivalenceOfPreSheaves( A ), M );
>     counit := N -> ApplyNaturalTransformation( CounitOfMoritaEquivalenceOfPreSheaves( A ), N );
>     check_A := function ( f )
>         local M, u, g;
>         M := Source( f );
>         u := unit( M );
>         g := ApplyFunctor( F, f );
>         Assert( 0, IsWellDefined( g ) and IsWellDefined( u ) and IsIsomorphism( u ) );
>         Assert( 0, IsCongruentForMorphisms( PA, PreCompose( PA, u, ApplyFunctor( G, g ) ),
>             PreCompose( PA, f, unit( Range( f ) ) ) ) );
>         Assert( 0, IsOne( PreCompose( PB, ApplyFunctor( F, u ), counit( Source( g ) ) ) ) );
>     end;
>     check_B := function ( g )
>         local N, c, f;
>         N := Source( g );
>         c := counit( N );
>         f := ApplyFunctor( G, g );
>         Assert( 0, IsWellDefined( f ) and IsWellDefined( c ) and IsIsomorphism( c ) );
>         Assert( 0, IsCongruentForMorphisms( PB, PreCompose( PB, c, g ),
>             PreCompose( PB, ApplyFunctor( F, f ), counit( Range( g ) ) ) ) );
>         Assert( 0, IsOne( PreCompose( PA, unit( Source( f ) ), ApplyFunctor( G, c ) ) ) );
>     end;
>     Y := YonedaEmbeddingOfSourceCategory( PA );
>     Z := YonedaEmbeddingOfSourceCategory( PB );
>     for a in SetOfObjects( A ) do
>         check_A( IdentityMorphism( PA, ApplyFunctor( Y, a ) ) );
>     od;
>     for b in SetOfObjects( B ) do
>         check_B( IdentityMorphism( PB, ApplyFunctor( Z, b ) ) );
>     od;
>     for a in SetOfGeneratingMorphisms( A ) do
>         check_A( ApplyFunctor( Y, a ) );
>     od;
>     for b in RadicalOfLinearCategory( B ) do
>         check_B( ApplyFunctor( Z, b ) );
>         check_B( CokernelProjection( PB, ApplyFunctor( Z, b ) ) );
>         check_A( ApplyFunctor( G, CokernelProjection( PB, ApplyFunctor( Z, b ) ) ) );
>     od;
> end;;
gap> k := HomalgFieldOfRationals( );;
gap> V := CategoryOfRows( k );;
gap> check_morita( AlgebroidFromDataTables( DataTablesOfLinearCategory( V, [ 2 / V, 0 / V, 1 / V ] ) ) );
gap> check_morita( AlgebroidFromDataTables( DataTablesOfLinearCategory( V, [ 1 / V ] ) ) );
gap> V := CategoryOfRows( HomalgRingOfIntegers( 2 ) );;
gap> check_morita( AlgebroidFromDataTables( DataTablesOfLinearCategory( V, [ 2 / V ] ) ) );
gap> m := [ [ 0, 1 ], [ 0, 0 ] ];;
gap> R := AlgebroidFromDataTables( [ k, "q(u)[z:u->u]", [ [ [ [], [1] ] ] ], [ [ m ] ], [ [ m ] ], true ] );;
gap> check_morita( AlgebroidFromDataTables( DataTablesOfLinearCategory( R, [ R.u, R.u ] ) ) );

# The shifted generator of the triangular algebra gives a non-admissible
# presentation. Its basic algebroid has two vertices and a non-loop arrow.
gap> right := [ [ [0,1,0], [-2,3,0], [0,0,1] ], [ [0,0,1], [0,0,2], [0,0,0] ] ];;
gap> left := [ [ [0,1,0], [-2,3,0], [0,0,2] ], [ [0,0,1], [0,0,1], [0,0,0] ] ];;
gap> A := AlgebroidFromDataTables( [ k, "q(u)[x:u->u,y:u->u]", [ [ [ [], [1], [2] ] ] ], [right], [left] ] );;
gap> check_morita( A );
gap> STOP_TEST( "MoritaEquivalenceOfPreSheaves.tst", 1 );
