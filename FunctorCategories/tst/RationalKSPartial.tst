# SPDX-License-Identifier: GPL-2.0-or-later
gap> START_TEST( "RationalKSPartial" );
gap> LoadPackage( "FunctorCategories", false );;
gap> ReadPackage( "FunctorCategories", "tst/QuaternionPresheaves.g" );;
gap> PushOptions( rec( UseHecke := false ) );
gap> obj := DirectSum( C, [ M, N ] );;
gap> Assert( 0, ForAll( [ M, N, obj ], IsWellDefined ) );
gap> Assert( 0, List( [ M, N, obj ], Y -> Length( BasisOfExternalHom( C, Y, Y ) ) ) = [ 8, 1, 9 ] );
gap> for op in [ "IsLocalEndomorphismRing", "IsIndecomposableObject",
>             "PrimitiveIdempotentsOfIdentity", "IsPrimitiveIdempotentMorphism",
>             "KrullSchmidtDecompositionOfObject" ] do
>     Assert( 0, not CanCompute( C, op ) );
>     Assert( 0, CanCompute( C, Concatenation( op, "OrFail" ) ) );
> od;
gap> component := SimpleComponentsOfEndomorphismAlgebra( M )[1];;
gap> sig := SignatureOfRegularTraceForm( component );;
gap> indexM := SchurIndexOfSimpleComponent( component );;
gap> Print( [ sig, indexM ], "\n" );
[ [ 2, 6 ], 2 ]
gap> Assert( 0, sig = [ 2, 6 ] and indexM = 2 );
gap> Assert( 0, IsLocalEndomorphismRingOrFail( C, M ) = true );
gap> Assert( 0, IsIndecomposableObjectOrFail( C, M ) = true );
gap> Assert( 0, IsPrimitiveIdempotentMorphismOrFail( C, IdentityMorphism( C, M ) ) = true );
gap> dec := KrullSchmidtDecompositionOfObjectOrFail( C, obj );;
gap> Assert( 0, dec <> fail );
gap> inc := dec[1];;
gap> pr := dec[2];;
gap> summands := List( inc, Source );;
gap> Assert( 0, Length( inc ) = 2 and Length( pr ) = 2 );
gap> Assert( 0, ForAll( summands, x -> IsIndecomposableObjectOrFail( C, x ) = true ) );
gap> # Restrict the original projections and compare both composites.
gap> original := [ M, N ];;
gap> verify := function( i )
>     local j, f, g;
>     j := Position( [ 8, 1 ], DimensionOfExternalHom( C, summands[i], summands[i] ) );
>     f := PreCompose( C, inc[i], ProjectionInFactorOfDirectSum( C, original, j ) );
>     g := PreCompose( C, InjectionOfCofactorOfDirectSum( C, original, j ), pr[i] );
>     return IsCongruentForMorphisms( C, PreCompose( C, f, g ), IdentityMorphism( C, summands[i] ) )
>        and IsCongruentForMorphisms( C, PreCompose( C, g, f ), IdentityMorphism( C, original[j] ) );
> end;;
gap> Assert( 0, ForAll( [ 1, 2 ], verify ) );
gap> Assert( 0, ForAll( [ 1, 2 ], i -> IsCongruentForMorphisms( C,
>     PreCompose( C, inc[i], pr[i] ), IdentityMorphism( C, summands[i] ) ) ) );
gap> Assert( 0, ForAll( [ 1, 2 ], i -> IsZeroForMorphisms( C, PreCompose( C, inc[i], pr[3-i] ) ) ) );
gap> es := ListN( pr, inc, { p, i } -> PreCompose( C, p, i ) );;
gap> Assert( 0, IsCongruentForMorphisms( C, es[1] + es[2], IdentityMorphism( C, obj ) ) );
gap> Assert( 0, IsCompleteFamilyOfPrimitiveOrthogonalIdempotentsOrFail( C, obj, es ) = true );
gap> Print( SortedList( List( summands, x -> DimensionOfExternalHom( C, x, x ) ) ), "\n" );
[ 1, 8 ]
gap> # No real place of Q(sqrt(-7)) can certify this quaternion algebra.
gap> cneg := SimpleComponentsOfEndomorphismAlgebra( Mneg )[1];;
gap> [ SignatureOfRegularTraceForm( cneg ), SchurIndexOfSimpleComponent( cneg ) ];
[ [ 4, 4 ], fail ]
gap> [ IsLocalEndomorphismRingOrFail( C, Mneg ), IsIndecomposableObjectOrFail( C, Mneg ) ];
[ fail, fail ]
gap> unknown := DirectSum( C, [ Mneg, N ] );;
gap> PrimitiveIdempotentsOfIdentityOrFail( C, unknown );
fail
gap> KrullSchmidtDecompositionOfObjectOrFail( C, unknown );
fail
gap> Assert( 0, not HasIsLocalEndomorphismRing( Mneg ) and not HasIsIndecomposableObject( Mneg ) );
gap> Assert( 0, not HasPrimitiveIdempotentsOfIdentity( unknown ) and not HasKrullSchmidtDecompositionOfObject( unknown ) );
gap> PopOptions();
gap> STOP_TEST( "RationalKSPartial" );
