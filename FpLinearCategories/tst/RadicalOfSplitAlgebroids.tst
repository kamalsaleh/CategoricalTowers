# SPDX-License-Identifier: GPL-2.0-or-later
gap> LoadPackage( "FpLinearCategories", false );;
gap> START_TEST( "RadicalOfSplitAlgebroids.tst" );

# Two isomorphic copies of k[x]/(x^3). Check the full block basis in each
# original Hom, including the off-diagonal blocks between isomorphic copies.
gap> dims := A -> List( [ 0 .. 4 ], n -> Length( PowerOfRadicalOfLinearCategory( A, n ) ) );;
gap> check_copies := function ( k )
>     local m, R, data, A, objs, J, J2, coordinates, images, s, t, x, y;
>     m := [ [0,1,0], [0,0,1], [0,0,0] ];
>     R := AlgebroidFromDataTables( [ k, "q(u)[x:u->u]", [ [ [ [], [1], [1,1] ] ] ], [ [m] ], [ [m] ], true ] );
>     data := DataTablesOfLinearCategory( R, [ R.u, R.u ] );
>     A := AlgebroidFromDataTables( data );
>     J2 := PowerOfRadicalOfLinearCategory( A, 2 );
>     J := RadicalOfLinearCategory( A );
>     Assert( 0, dims( A ) = [ 12, 8, 4, 0, 0 ] );
>     Assert( 0, PowerOfRadicalOfLinearCategory( A, 100000 ) = [] );
>     Assert( 0, J = PowerOfRadicalOfLinearCategory( A, 1 ) );
>     Assert( 0, ForAll( J, f -> IsIdenticalObj( CapCategory( f ), A ) ) );
>     objs := SetOfObjects( A );
>     coordinates := f -> List( CoefficientsList( f ), c -> One( k ) * c );
>     images := function ( layer, s, t )
>         local block;
>         block := Filtered( layer, f -> Source( f ) = s and Range( f ) = t );
>         return BaseMat( List( block, f -> coordinates( data[8].embedding_on_morphisms( R.u, f, R.u ) ) ) );
>     end;
>     x := coordinates( R.x );
>     y := coordinates( PreCompose( R, R.x, R.x ) );
>     for s in objs do
>         for t in objs do
>             Assert( 0, images( J, s, t ) = BaseMat( [ x, y ] ) );
>             Assert( 0, images( J2, s, t ) = BaseMat( [ y ] ) );
>         od;
>     od;
>     Assert( 0, not HasBasicAlgebroid( A ) and not HasFP_LINEAR_MORITA_DATA( A ) );
>     Assert( 0, NumberOfMorphisms( GabrielQuiver( A ) ) = 1 );
> end;;
gap> k := HomalgFieldOfRationals( );;
gap> check_copies( k );
gap> check_copies( HomalgRingOfIntegers( 3 ) );

# The matrix algebra has nilpotent elements but zero radical.
gap> C := CategoryOfRows( k );;
gap> A := AlgebroidFromDataTables( DataTablesOfLinearCategory( C, [ ObjectConstructor( C, 2 ) ] ) );;
gap> dims( A );
[ 4, 0, 0, 0, 0 ]

# Both copies now occur inside a single vertex of M_2(k[x]/(x^3)).
gap> m := [ [0,1,0], [0,0,1], [0,0,0] ];;
gap> R := AlgebroidFromDataTables( [ k, "q(u)[x:u->u]", [ [ [ [], [1], [1,1] ] ] ], [ [m] ], [ [m] ], true ] );;
gap> T := TensorProductOfAlgebroids( A, R );;
gap> dims( T );
[ 12, 8, 4, 0, 0 ]
gap> List( [ 1, 2 ], n -> RankMat( List( PowerOfRadicalOfLinearCategory( T, n ), CoefficientsList ) ) );
[ 8, 4 ]

# Zero objects contribute no blocks.
gap> A := AlgebroidFromDataTables( DataTablesOfLinearCategory( C, [ ObjectConstructor( C, 0 ) ] ) );;
gap> dims( A );
[ 0, 0, 0, 0, 0 ]

# In the upper triangular algebra with basis 1, 1 + e_11, e_12 the
# off-diagonal block between two summands of one object spans the radical.
gap> right := [ [ [0,1,0], [-2,3,0], [0,0,1] ], [ [0,0,1], [0,0,2], [0,0,0] ] ];;
gap> left := [ [ [0,1,0], [-2,3,0], [0,0,2] ], [ [0,0,1], [0,0,1], [0,0,0] ] ];;
gap> A := AlgebroidFromDataTables( [ k, "q(u)[x:u->u,y:u->u]", [ [ [ [], [1], [2] ] ] ], [right], [left] ] );;
gap> q := GabrielQuiver( A );;
gap> dims( A );
[ 3, 1, 0, 0, 0 ]
gap> BaseMat( List( RadicalOfLinearCategory( A ), CoefficientsList ) ) = BaseMat( [ CoefficientsList( A.y ) ] );
true

# Repeating only the middle vertex doubles the arrows, but the composites
# through either copy span the same one-dimensional subspace.
gap> L := k[PathCategory( FinQuiver( "q(u,v,w)[a:u->v,b:v->w]" ) )];;
gap> R := AlgebroidFromDataTables( L );;
gap> A := AlgebroidFromDataTables( DataTablesOfLinearCategory( R, SetOfObjects( R ){[ 1, 2, 2, 3 ]} ) );;
gap> dims( A );
[ 11, 5, 1, 0, 0 ]
gap> f := PowerOfRadicalOfLinearCategory( A, 2 )[1];;
gap> [ ObjectIndex( Source( f ) ), ObjectIndex( Range( f ) ) ];
[ 1, 4 ]
gap> STOP_TEST( "RadicalOfSplitAlgebroids.tst", 1 );
