# SPDX-License-Identifier: GPL-2.0-or-later
#@local k, A, D, u, v, B, C, a, b, x, d, q, e, s, Q, R, w, t
gap> LoadPackage( "FpLinearCategories", false );;
gap> START_TEST( "PartialQuotientDecomposition.tst" );

# Orthogonal vertices with endomorphism rings Q and M2(Q).
gap> k := HomalgFieldOfRationals( );;
gap> A := AlgebroidFromDataTables( k[PathCategory( FinQuiver( "q(u,v)[]" ) )] );;
gap> D := AdditiveClosure( A );;
gap> u := AsAdditiveClosureObject( A.u );; v := AsAdditiveClosureObject( A.v );;
gap> B := AlgebroidFromDataTables( DataTablesOfLinearCategory( D, [ u, DirectSum( D, [ v, v ] ) ] ) );;
gap> C := AdditiveClosure( B );;
gap> a := AsAdditiveClosureObject( B.X1 );; b := AsAdditiveClosureObject( B.X2 );;
gap> Q := QuotientCategory( rec( underlying_category := C, name := "zero ideal",
>     congruence_func := IsZeroForMorphisms, nr_arguments_of_congruence_func := 1 ) );;

# No Hom coordinates are supplied downstairs.
gap> x := DirectSum( C, [ a, a ] ) / Q;;
gap> [ CanCompute( Q, "KrullSchmidtDecompositionOfObject" ), CanCompute( Q, "KrullSchmidtDecompositionOfObjectOrFail" ) ];
[ false, true ]
gap> d := KrullSchmidtDecompositionOfObjectOrFail( Q, x );;
gap> List( d, Length ) = [ 2, 2 ] and ForAll( d[1], i -> Source( i ) = a / Q );
true
gap> IsCongruentForMorphisms( Q, Sum( ListN( d[2], d[1], { p, i } -> PreCompose( Q, p, i ) ) ), IdentityMorphism( x ) );
true
gap> KrullSchmidtDecompositionOfObjectOrFail( b / Q );
fail
gap> KrullSchmidtDecompositionOfObjectOrFail( b );
fail
gap> HasKrullSchmidtDecompositionOfObjectOrFail( b ) and not FP_LINEAR_HAS_CACHED_DECOMPOSITION( b );
true
gap> FP_LINEAR_HAS_CACHED_DECOMPOSITION( UnderlyingCell( b / Q ) );
false

# Failure upstairs does not prevent recognizing zero downstairs.
gap> R := QuotientCategory( rec( underlying_category := C, name := "whole ideal",
>     congruence_func := f -> true, nr_arguments_of_congruence_func := 1 ) );;
gap> KrullSchmidtDecompositionOfObjectOrFail( b / R );
[ [ ], [ ] ]
gap> STOP_TEST( "PartialQuotientDecomposition.tst", 1 );
