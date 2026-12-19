# SPDX-License-Identifier: GPL-2.0-or-later
#@local C, x, y
gap> LoadPackage( "FpLinearCategories", false );;
gap> START_TEST( "CAPSummands.tst" );
gap> IsBoundGlobal( "IndecomposableSummands" );
false

# A category may know the summands without constructing their maps.
gap> C := CreateCapCategory( "summands only" );;
gap> SetIsKrullSchmidtCategory( C, true );
gap> AddIsEqualForObjects( C, { cat, a, b } -> IsIdenticalObj( a, b ) );
gap> AddIsCongruentForMorphisms( C, { cat, a, b } -> IsIdenticalObj( a, b ) );
gap> x := CreateCapCategoryObjectWithAttributes( C );;
gap> y := CreateCapCategoryObjectWithAttributes( C );;
gap> AddIndecomposableSummandsOfObject( C, function ( cat, a )
>     if IsIdenticalObj( a, x ) then
>         return [ y, y ];
>     fi;
>     return [ y ];
> end );
gap> Finalize( C );;
gap> CanCompute( C, "KrullSchmidtDecompositionOfObject" );
false
gap> List( IndecomposableSummandsOfObject( x ), a -> IsIdenticalObj( a, y ) );
[ true, true ]
gap> List( [ x, y ], IsIndecomposableObject );
[ false, true ]
gap> STOP_TEST( "CAPSummands.tst", 1 );
