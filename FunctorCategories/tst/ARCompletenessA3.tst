# SPDX-License-Identifier: GPL-2.0-or-later
gap> LoadPackage( "FunctorCategories", false );;
gap> START_TEST( "ARCompletenessA3" );
gap> ReadPackage( "FunctorCategories", "examples/ARCompletenessA3.g" );;
gap> List( witness, Length );
[ 3, 6, 9, 3, 0 ]
gap> verify := IsValidCompletenessCertificateFromInjectives;;
gap> verify( C, L, witness ) and IsValidCompletenessCertificateFromProjectives( C, L, dual );
true
gap> CompletenessCertificateFromInjectivesOrFail( C, L{[ 1 .. 5 ]} );
fail

# Removing an occurrence breaks closure. Replacing a basis vector by zero
# preserves the row lengths but cannot certify the same radical power.
gap> verify( C, L, Concatenation( [ witness[1], [] ], witness{[ 3 .. 5 ]} ) );
false
gap> bad := List( witness, ShallowCopy );;
gap> f := bad[4][1];; bad[4][1] := ZeroMorphism( Source( f ), Range( f ) );;
gap> verify( C, L, bad );
false
gap> verify( C, L, [ witness[1], witness[2], witness[3], [] ] );
false
gap> verify( C, L, Concatenation( witness{[ 1, 2 ]}, List( witness{[ 3 .. 5 ]}, Reversed ) ) );
true

# Certification makes the radical and irreducible derivations available
# on the wrapper, preserving the order of the certified representatives.
gap> List( G, ObjectDatum ) = L and ForAll( G, x -> IsIdenticalObj( CapCategory( x ), W ) );
true
gap> List( [ C, W ], cat -> CanCompute( cat, "AdditiveGenerators" ) );
[ false, true ]
gap> List( [ 1 .. 3 ], n -> Sum( G, x -> Sum( G, y ->
> Length( BasisOfRadicalPowerOfExternalHom( W, x, y, n ) ) ) ) );
[ 9, 3, 0 ]
gap> Sum( G, x -> Sum( G, y -> Length( BasisOfIrreducibleMorphisms( W, x, y ) ) ) );
6
gap> CategoryWithCertifiedAdditiveGeneratorsOrFail( C, L, bad );
fail
gap> CategoryWithCertifiedAdditiveGeneratorsOrFail( C, 5 );
fail
gap> Length( AdditiveGenerators( D ) );
6
gap> STOP_TEST( "ARCompletenessA3", 1 );
