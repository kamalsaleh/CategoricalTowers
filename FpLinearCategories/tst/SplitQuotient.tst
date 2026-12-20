# SPDX-License-Identifier: GPL-2.0-or-later
gap> LoadPackage( "FpLinearCategories", false );;
gap> START_TEST( "SplitQuotient.tst" );

# Q[t]/(t^3-t^2) has two simple factors and radical (t-t^2).
# The linear lift t of the second diagonal unit is not idempotent.
gap> k := HomalgFieldOfRationals( );;
gap> m := [ [0,1,0], [0,0,1], [0,0,1] ];;
gap> A := AlgebroidFromDataTables( [ k, "q(u)[t:u->u]", [ [ [ [], [1], [1,1] ] ] ], [ [m] ], [ [m] ], true, fail ] );;
gap> q := SemisimpleQuotientOfEndomorphismAlgebra( A.u );;
gap> Dimension( q.radical );
1
gap> t := q.matrices[2];;
gap> lifts := [ One( t ) - t, t ];;
gap> ForAll( lifts, x -> x^2 <> x and x^2 - x in q.radical );
true
gap> es := FP_LINEAR_LIFT_PROJECTORS( A, A.u, BasisOfExternalHom( A, A.u, A.u ), lifts );;
gap> List( es, CoefficientsList );
[ [ 1, 0, -1 ], [ 0, 0, 1 ] ]
gap> IsCompleteFamilyOfPrimitiveOrthogonalIdempotentsOrFail( A.u, es );
true
gap> auto := FP_LINEAR_WEDDERBURN_PROJECTORS_OR_FAIL( A, A.u );;
gap> Set( List( auto, CoefficientsList ) ) = Set( List( es, CoefficientsList ) );
true
gap> STOP_TEST( "SplitQuotient.tst", 1 );
