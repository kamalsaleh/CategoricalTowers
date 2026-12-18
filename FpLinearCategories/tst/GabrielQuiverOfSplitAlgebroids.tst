# SPDX-License-Identifier: GPL-2.0-or-later
gap> LoadPackage( "FpLinearCategories", false );;
gap> START_TEST( "GabrielQuiverOfSplitAlgebroids.tst" );

# Compare vertex order and directed arrow multiplicities with the Morita construction.
gap> quiver_data := q -> [ LabelsOfObjects( q ), IndicesOfSources( q ), IndicesOfTargets( q ) ];;
gap> check_direct := function ( A )
>     local q;
>     q := GabrielQuiver( A );
>     Assert( 0, not HasBasicAlgebroid( A ) and not HasFP_LINEAR_MORITA_DATA( A ) );
>     Assert( 0, IsSplitAlgebroid( A ) and not IsSplitBasicAlgebroid( A ) );
>     Assert( 0, quiver_data( q ) = quiver_data( GabrielQuiver( BasicAlgebroid( A ) ) ) );
>     return [ NumberOfObjects( q ), NumberOfMorphisms( q ) ];
> end;;

# The matrix algebra has one simple module even in characteristic two.
gap> for k in [ HomalgFieldOfRationals( ), HomalgRingOfIntegers( 2 ) ] do
>     C := CategoryOfRows( k );
>     A := AlgebroidFromDataTables( DataTablesOfLinearCategory( C, [ ObjectConstructor( C, 2 ) ] ) );
>     Assert( 0, check_direct( A ) = [ 1, 0 ] );
> od;
gap> k := HomalgFieldOfRationals( );;
gap> C := CategoryOfRows( k );;
gap> A := AlgebroidFromDataTables( DataTablesOfLinearCategory( C, [ ObjectConstructor( C, 0 ) ] ) );;
gap> check_direct( A );
[ 0, 0 ]

# The middle vertex occurs twice.
# The two parallel arrows survive, while the two paths of length two disappear.
gap> L := k[PathCategory( FinQuiver( "q(u,v,w)[a:u->v,b:u->v,c:v->w]" ) )];;
gap> R := AlgebroidFromDataTables( L );;
gap> A := AlgebroidFromDataTables( DataTablesOfLinearCategory( R, SetOfObjects( R ){[ 1, 2, 2, 3 ]} ) );;
gap> check_direct( A );
[ 3, 3 ]
gap> q := GabrielQuiver( A );;
gap> SortedList( List( Collected( IndicesOfSources( q ) ), Last ) );
[ 1, 2 ]

# The corner radical has dimension two, but only one loop survives modulo its square.
gap> for k in [ HomalgFieldOfRationals( ), HomalgRingOfIntegers( 3 ) ] do
>     m := [ [0,1,0], [0,0,1], [0,0,0] ];
>     R := AlgebroidFromDataTables( [ k, "q(u)[x:u->u]", [ [ [ [], [1], [1,1] ] ] ], [ [m] ], [ [m] ], true ] );
>     A := AlgebroidFromDataTables( DataTablesOfLinearCategory( R, [ R.u, R.u ] ) );
>     Assert( 0, check_direct( A ) = [ 1, 1 ] );
> od;

# Q[x]/(x^3-x^2) is the product of the dual numbers and Q.
# The loop belongs to the proper summand with identity 1-x^2.
gap> k := HomalgFieldOfRationals( );;
gap> m := [ [0,1,0], [0,0,1], [0,0,1] ];;
gap> A := AlgebroidFromDataTables( [ k, "q(u)[x:u->u]", [ [ [ [], [1], [1,1] ] ] ], [ [m] ], [ [m] ] ] );;
gap> check_direct( A );
[ 2, 1 ]
gap> IndicesOfSources( GabrielQuiver( A ) ) = IndicesOfTargets( GabrielQuiver( A ) );
true

# An arrow between two different primitive summands of one vertex.
# The algebra is upper triangular with basis 1, 1 + e_11, e_12.
gap> right := [ [ [0,1,0], [-2,3,0], [0,0,1] ], [ [0,0,1], [0,0,2], [0,0,0] ] ];;
gap> left := [ [ [0,1,0], [-2,3,0], [0,0,2] ], [ [0,0,1], [0,0,1], [0,0,0] ] ];;
gap> A := AlgebroidFromDataTables( [ k, "q(u)[x:u->u,y:u->u]", [ [ [ [], [1], [2] ] ] ], [right], [left] ] );;
gap> check_direct( A );
[ 2, 1 ]
gap> IndicesOfSources( GabrielQuiver( A ) ) = IndicesOfTargets( GabrielQuiver( A ) );
false
gap> STOP_TEST( "GabrielQuiverOfSplitAlgebroids.tst", 1 );
