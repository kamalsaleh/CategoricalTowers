# SPDX-License-Identifier: GPL-2.0-or-later
gap> LoadPackage( "FpLinearCategories", false );;
gap> START_TEST( "StrictifyIdempotent.tst" );

# Mod out the factor at 2 in Q[t]/(t(t-1)(t-2)). The ideal is not nilpotent.
gap> k := HomalgFieldOfRationals( );;
gap> m := [ [ 0, 1, 0 ], [ 0, 0, 1 ], [ 0, -2, 3 ] ];;
gap> A := AlgebroidFromDataTables( [ k, "q(u)[t:u->u]", [ [ [ [], [1], [1,1] ] ] ],
>     [ [ m ] ], [ [ m ] ], false, fail ] );;
gap> vanishes := f -> IsZero( CoefficientsList( f )[1] ) and IsZero( Sum( CoefficientsList( f ) ) );;
gap> Q := QuotientCategory( rec( underlying_category := A, name := "evaluation at 0 and 1",
>     congruence_func := vanishes, nr_arguments_of_congruence_func := 1 ) );;
gap> U := ObjectConstructor( Q, A.u );;
gap> lift := f -> MorphismConstructor( Q, U, f, U );;
gap> w := lift( A.t );;
gap> IsCongruentForMorphisms( Q, PreCompose( Q, w, w ), w );
true
gap> e := StrictifyIdempotent( w );;
gap> [ e = PreCompose( A, e, e ), IsCongruentForMorphisms( Q, lift( e ), w ) ];
[ true, true ]
gap> CoefficientsList( e );
[ 0, 3/2, -1/2 ]
gap> StrictifyIdempotent( lift( e ) ) = e;
true
gap> STOP_TEST( "StrictifyIdempotent.tst", 1 );
