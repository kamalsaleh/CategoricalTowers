# SPDX-License-Identifier: GPL-2.0-or-later
# Optional integration test. Start in a fresh GAP process.
LoadPackage( "FunctorCategories", false );;
Assert( 0, not FP_LINEAR_HECKE.attempted );
ReadPackage( "FunctorCategories", "tst/QuaternionPresheaves.g" );;
component := SimpleComponentsOfEndomorphismAlgebra( Mneg )[1];;
Assert( 0, SchurIndexOfSimpleComponent( component ) = 2 );
Assert( 0, FP_LINEAR_HECKE.worker <> fail );
Assert( 0, IsLocalEndomorphismRingOrFail( C, Mneg ) = true );
Assert( 0, IsIndecomposableObjectOrFail( C, Mneg ) = true );
Assert( 0, not CanCompute( C, "KrullSchmidtDecompositionOfObject" ) );
obj := DirectSum( C, [ Mneg, N ] );;
dec := KrullSchmidtDecompositionOfObjectOrFail( C, obj );;
Assert( 0, dec <> fail and Length( dec[1] ) = 2 );
Assert( 0, SortedList( List( dec[1], i -> DimensionOfExternalHom( C, Source( i ), Source( i ) ) ) ) = [ 1, 8 ] );
es := ListN( dec[2], dec[1], { p, i } -> PreCompose( C, p, i ) );;
Assert( 0, IsCompleteFamilyOfPrimitiveOrthogonalIdempotentsOrFail( C, obj, es ) = true );
Assert( 0, ForAll( [1,2], j -> IsCongruentForMorphisms( C,
    PreCompose( C, dec[1][j], dec[2][j] ), IdentityMorphism( C, Source( dec[1][j] ) ) ) ) );
Assert( 0, ForAll( [1,2], j -> IsZeroForMorphisms( C, PreCompose( C, dec[1][j], dec[2][3-j] ) ) ) );
e := NontrivialIdempotentOfObjectOrFail( C, obj );;
Assert( 0, e <> fail and IsPrimitiveIdempotentMorphismOrFail( C, e ) = true );
StopHeckeForFpLinearCategories();
Print( "PASS quaternion over Q(sqrt(-7)) and its direct sum with N\n" );
