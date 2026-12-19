# SPDX-License-Identifier: GPL-2.0-or-later
gap> LoadPackage( "FunctorCategories", false );;
gap> START_TEST( "MeshCoordinates" );
gap> k := HomalgFieldOfRationals( );;
gap> m := [ [0,1], [0,0] ];;
gap> A := AlgebroidFromDataTables( [ k, "q(u)[z:u->u]", [ [ [ [], [1] ] ] ], [ [m] ], [ [m] ], true ] );;
gap> C := PreSheaves( A );;
gap> Y := YonedaEmbedding( A );;
gap> L := [ CokernelObject( C, ApplyFunctor( Y, A.z ) ), ApplyFunctor( Y, A.u ) ];;
gap> B := FP_LINEAR_AR_DATA( C, Immutable( L ) ).algebra;;
gap> List( MeshRelations( C, L ), r -> [ r.source, r.target, r.terms ] );
[ [ 1, 1, [ [ 1, [ 1, 2 ] ] ] ] ]
gap> HasMinimalPresentationOfAlgebroid( B );
false
gap> STOP_TEST( "MeshCoordinates", 1 );
