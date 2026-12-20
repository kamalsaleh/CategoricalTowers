# SPDX-License-Identifier: GPL-2.0-or-later
gap> LoadPackage( "FunctorCategories", false );;
gap> START_TEST( "RadicalQuotient" );
gap> k := HomalgFieldOfRationals( );;
gap> A := AlgebroidFromDataTables( k[PathCategory( FinQuiver( "q(u,v,w)[a:u->v,b:v->w]" ) )] );;
gap> C := PreSheaves( A : check_admissibility := true );;
gap> CanCompute( C, "AdditiveGenerators" );
false
gap> L := IndecomposablesFromInjectivesOrFail( C, 20 );;
gap> Q := SemisimpleQuotient( C );;
gap> P := ProjectionOntoSemisimpleQuotient( C );;
gap> x := ApplyFunctor( P, L[1] );;
gap> IsIdenticalObj( Q, RangeOfFunctor( P ) ) and IsHomFiniteLinearCategory( Q );
true
gap> CoefficientsOfMorphism( IdentityMorphism( x ) );
[ 1 ]
gap> ForAll( [ 2 .. 6 ], i -> IsEmpty( BasisOfExternalHom( x, ApplyFunctor( P, L[i] ) ) ) );
true
gap> STOP_TEST( "RadicalQuotient", 1 );
