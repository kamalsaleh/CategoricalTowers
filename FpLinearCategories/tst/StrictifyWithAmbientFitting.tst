# SPDX-License-Identifier: GPL-2.0-or-later
gap> LoadPackage( "FpLinearCategories", false );;
gap> START_TEST( "StrictifyWithAmbientFitting.tst" );

# Mod out the factor at 2 in Q[t]/(t(t-1)(t-2)). The ideal is not nilpotent.
gap> k := HomalgFieldOfRationals( );;
gap> m := [ [ 0, 1, 0 ], [ 0, 0, 1 ], [ 0, -2, 3 ] ];;
gap> A := AlgebroidFromDataTables( [ k, "q(u)[t:u->u]", [ [ [ [], [1], [1,1] ] ] ],
>     [ [ m ] ], [ [ m ] ], false, fail ] );;
gap> vanishes := f -> IsZero( CoefficientsList( f )[1] ) and IsZero( Sum( CoefficientsList( f ) ) );;
gap> B := QuotientCategory( rec( underlying_category := A, name := "opaque representatives",
>     congruence_func := IsZeroForMorphisms, nr_arguments_of_congruence_func := 1 )
>     : FinalizeCategory := false );;
gap> AddFittingIdempotent( B, { cat, f } -> FittingIdempotent( A, UnderlyingCell( f ) ) / B );
gap> Finalize( B );;
gap> Q := QuotientCategory( rec( underlying_category := B, name := "evaluation at 0 and 1",
>     congruence_func := f -> vanishes( UnderlyingCell( f ) ), nr_arguments_of_congruence_func := 1 ) );;
gap> w := ( A.t / B ) / Q;;
gap> [ CanCompute( B, "CoefficientsOfMorphism" ), IsIdempotent( UnderlyingCell( w ) ), IsIdempotent( w ) ];
[ false, false, true ]
gap> e := StrictifyIdempotent( w );;
gap> [ IsIdempotent( e ), IsCongruentForMorphisms( Q, e / Q, w ), CoefficientsList( UnderlyingCell( e ) ) ];
[ true, true, [ 0, 3/2, -1/2 ] ]
gap> STOP_TEST( "StrictifyWithAmbientFitting.tst", 1 );
