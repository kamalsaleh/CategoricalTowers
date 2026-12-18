# SPDX-License-Identifier: GPL-2.0-or-later
gap> LoadPackage( "FpLinearCategories", false );;
gap> START_TEST( "BasicAlgebroids.tst" );
gap> k := HomalgFieldOfRationals( );;
gap> quadratic := function ( field, a, b, admissible )
>     local m;
>     m := [ [ 0, 1 ], [ a, b ] ];
>     return AlgebroidFromDataTables( [ field, "q(u)[x:u->u]", [ [ [ [], [1] ] ] ],
>              [ [ m ] ], [ [ m ] ], admissible, fail ] );
> end;;
gap> properties := A -> [ IsBasicAlgebroid( A ), IsSplitBasicAlgebroid( A ) ];;

# Admissibility implies split basicness over fields only.
gap> A := quadratic( k, 0, 0, true );;
gap> [ HasIsSplitBasicAlgebroid( A ), HasIsBasicAlgebroid( A ) ];
[ true, true ]
gap> properties( A );
[ true, true ]
gap> A := quadratic( HomalgRingOfIntegers( ), 0, 0, true );;
gap> [ HasIsSplitBasicAlgebroid( A ), HasIsBasicAlgebroid( A ) ];
[ false, false ]

# The presentation by a unit x with (x-1)^2=0 is not admissible.
gap> A := quadratic( k, -1, 2, false );;
gap> IsSplitBasicAlgebroid( A );
true
gap> [ HasIsBasicAlgebroid( A ), IsBasicAlgebroid( A ), IsAdmissibleAlgebroid( A ) ];
[ true, true, false ]
gap> List( RadicalOfLinearCategory( A ), CoefficientsList );
[ [ -1, 1 ] ]

# A quadratic field, a product of fields at one vertex, and GF(4) over GF(2).
gap> properties( quadratic( k, -1, 0, fail ) );
[ true, false ]
gap> properties( quadratic( k, 0, 1, fail ) );
[ false, false ]
gap> properties( quadratic( HomalgRingOfIntegers( 2 ), 1, 1, fail ) );
[ true, false ]

# A nonsplit local algebra with nonzero radical, Q[x]/((x^2+1)^2).
gap> m := [ [0,1,0,0], [0,0,1,0], [0,0,0,1], [-1,0,-2,0] ];;
gap> A := AlgebroidFromDataTables( [ k, "q(u)[x:u->u]", [ [ [ [], [1], [1,1], [1,1,1] ] ] ], [ [ m ] ], [ [ m ] ] ] );;
gap> properties( A );
[ true, false ]

# Zero objects, repeated vertices and decomposable objects.
gap> C := CategoryOfRows( k );;
gap> u := ObjectConstructor( C, 1 );;
gap> List( [ [], [ u ], [ ObjectConstructor( C, 0 ) ], [ u, u ], [ ObjectConstructor( C, 2 ) ] ],
>          L -> properties( AlgebroidFromDataTables( DataTablesOfLinearCategory( C, L ) ) ) );
[ [ true, true ], [ true, true ], [ false, false ], [ false, false ], [ false, false ] ]

# Quaternion algebras (a,b) with basis 1,i,j,ij. Test division at infinity,
# division at an odd prime, and the split matrix algebra, respectively.
gap> quaternion := function ( a, b )
>     local right, left;
>     right := [ [ [0,1,0,0], [a,0,0,0], [0,0,0,-1], [0,0,-a,0] ],
>                [ [0,0,1,0], [0,0,0,1], [b,0,0,0], [0,b,0,0] ] ];
>     left := [ [ [0,1,0,0], [a,0,0,0], [0,0,0,1], [0,0,a,0] ],
>               [ [0,0,1,0], [0,0,0,-1], [b,0,0,0], [0,-b,0,0] ] ];
>     return AlgebroidFromDataTables( [ k, "q(u)[i:u->u,j:u->u]",
>              [ [ [ [], [1], [2], [1,2] ] ] ], [ right ], [ left ] ] );
> end;;
gap> properties( quaternion( -1, -1 ) );
[ true, false ]
gap> properties( quaternion( 2, 3 ) );
[ true, false ]
gap> properties( quaternion( 1, 1 ) );
[ false, false ]
gap> STOP_TEST( "BasicAlgebroids.tst", 1 );
