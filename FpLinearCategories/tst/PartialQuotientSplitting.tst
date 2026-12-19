# SPDX-License-Identifier: GPL-2.0-or-later
#@local k, A, D, u, v, B, C, a, b, x, d, q, e, s, Q, R, w, t, T, V
gap> LoadPackage( "FpLinearCategories", false );;
gap> START_TEST( "PartialQuotientSplitting.tst" );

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
gap> q := PrimitiveIdempotentsOfIdentity( b )[1];;
gap> [ CanCompute( Q, "IdempotentSplitting" ), IdempotentSplittingOrFail( q / Q ) ];
[ false, fail ]
gap> x := DirectSum( C, [ a, a ] );;
gap> e := PrimitiveIdempotentsOfIdentity( x )[1];;
gap> s := IdempotentSplittingOrFail( e / Q );;
gap> IsOne( PreCompose( s[1], s[2] ) ) and IsCongruentForMorphisms( Q, PreCompose( s[2], s[1] ), e / Q );
true

# Kill the second vertex. A non-idempotent representative now defines
# a projector. Its strict lift can be split by an invertible entry.
gap> R := QuotientCategory( rec( underlying_category := C, name := "kill b",
>     congruence_func := f -> ForAll( MorphismMatrix( f ), row -> ForAll( row, g ->
>         Source( g ) <> B.X1 or Range( g ) <> B.X1 or IsZeroForMorphisms( B, g ) ) ),
>     nr_arguments_of_congruence_func := 1 ) );;
gap> t := DirectSumFunctorial( C, [ e, 2 * IdentityMorphism( b ) ] );;
gap> w := t / R;;
gap> [ IsIdempotent( t ), IsIdempotent( w ) ];
[ false, true ]
gap> s := IdempotentSplittingOrFail( R, w );;
gap> IsOne( PreCompose( s[1], s[2] ) ) and IsCongruentForMorphisms( R, PreCompose( s[2], s[1] ), w );
true
gap> IsZero( Source( IdempotentSplittingOrFail( q / R )[1] ) );
true

# Descend once more through a category with only partial splitting.
gap> T := QuotientCategory( rec( underlying_category := C, name := "opaque partial model",
>     congruence_func := IsZeroForMorphisms, nr_arguments_of_congruence_func := 1 )
>     : FinalizeCategory := false );;
gap> AddFittingIdempotent( T, { cat, f } -> FittingIdempotent( C, UnderlyingCell( f ) ) / T );
gap> Finalize( T );;
gap> V := QuotientCategory( rec( underlying_category := T, name := "second quotient",
>     congruence_func := IsZeroForMorphisms, nr_arguments_of_congruence_func := 1 ) );;
gap> [ CanCompute( V, "IdempotentSplitting" ), CanCompute( V, "IdempotentSplittingOrFail" ) ];
[ false, true ]
gap> IdempotentSplittingOrFail( q / T / V ) = fail;
true
gap> w := e / T / V;; s := IdempotentSplittingOrFail( w );;
gap> IsOne( PreCompose( s[1], s[2] ) ) and IsCongruentForMorphisms( V, PreCompose( s[2], s[1] ), w );
true
gap> STOP_TEST( "PartialQuotientSplitting.tst", 1 );
