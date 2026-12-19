# SPDX-License-Identifier: GPL-2.0-or-later
gap> LoadPackage( "FpLinearCategories", false );;
gap> START_TEST( "ARRepresentatives" );
gap> k := HomalgFieldOfRationals( );;
gap> m := [ [0,1,0], [0,0,1], [0,0,0] ];;
gap> A := AlgebroidFromDataTables( [ k, "q(t)[z:t->t]", [ [ [ [], [1], [1,1] ] ] ], [ [m] ], [ [m] ], true ] : FinalizeCategory := false );;
gap> AddBasisOfIrreducibleMorphisms( A, { cat, x, y } -> [ 2 * cat.z + PreCompose( cat.z, cat.z ) ] );;
gap> Finalize( A );;
gap> reps := BasisOfIrreducibleMorphisms( A.t, A.t );;
gap> IrreducibleMorphismsStartingIn( A, [ A.t ], A.t ) = reps;
true
gap> IrreducibleMorphismsEndingIn( A, [ A.t ], A.t ) = reps;
true
gap> STOP_TEST( "ARRepresentatives", 1 );
