gap> LoadPackage( "FpLinearCategories", false );
true
gap> START_TEST( "GroebnerBasisCertificates.tst" );
gap> C := PathCategory( FinQuiver( "q(o)[x:o->o,y:o->o]" ) );; L := HomalgFieldOfRationals( )[C];;
gap> z := ZeroMorphism( L, L.o, L.o );;
gap> relations := [ z, 2 * ( L.x * L.y - L.x ), 3 * ( L.y * L.x - L.y ) ];;

# Completion adds relations; every witness uses the original (unnormalized) list.
gap> data := GroebnerBasisWithCertificates( L, relations );;
gap> Length( data.basis ) > 2;
true
gap> data.basis = GroebnerBasis( L, relations );
true
gap> ForAll( [ 1 .. Length( data.basis ) ], i -> VerifyEqualityCertificateForMorphisms( L, data.basis[i], z, relations, rec( terms := data.certificates[i] ) ) );
true
gap> ForAll( Concatenation( data.certificates ), t -> t[3] in [ 2, 3 ] );
true

# Arbitrary reduction has a witness even when the remainder is nonzero.
gap> f := 5 * L.y * relations[2] * L.x + L.id_o;;
gap> red := ReductionOfMorphismWithCertificate( L, f, relations );;
gap> red.remainder = ReductionOfMorphism( L, f, relations );
true
gap> not IsZeroForMorphisms( red.remainder );
true
gap> VerifyEqualityCertificateForMorphisms( L, f, red.remainder, relations, red );
true

# A derived equality, a genuine inequality, and the empty proof.
gap> cert := EqualityCertificateForMorphisms( L, L.x^2, L.x, relations );;
gap> cert <> fail;
true
gap> VerifyEqualityCertificateForMorphisms( L, L.x^2, L.x, relations, cert );
true
gap> EqualityCertificateForMorphisms( L, L.x, L.id_o, relations ) = fail;
true
gap> EqualityCertificateForMorphisms( L, L.x, L.x, [] ).terms;
[  ]
gap> GroebnerBasisWithCertificates( L, [ z ] );
rec( basis := [  ], certificates := [  ] )
gap> red := ReductionOfMorphismWithCertificate( L, L.x, [] );;
gap> red.remainder = L.x and IsEmpty( red.terms );
true

# The verifier rejects changed coefficients, invalid indices, and contexts.
gap> bad := rec( terms := List( cert.terms, ShallowCopy ) );; bad.terms[1][1] := bad.terms[1][1] + 1;;
gap> VerifyEqualityCertificateForMorphisms( L, L.x^2, L.x, relations, bad );
false
gap> bad := rec( terms := List( cert.terms, ShallowCopy ) );; bad.terms[1][3] := 0;;
gap> VerifyEqualityCertificateForMorphisms( L, L.x^2, L.x, relations, bad );
false

# Quotient certificates refer to the ambient representatives and defining relations.
gap> Q := L / relations;;
gap> cert := EqualityCertificateForMorphisms( Q, Q.x^2, Q.x );;
gap> VerifyEqualityCertificateForMorphisms( Q, Q.x^2, Q.x, cert );
true
gap> EqualityCertificateForMorphisms( Q, Q.x, Q.id_o ) = fail;
true

# Identity relations at an interior vertex, with both contexts nontrivial.
gap> C := PathCategory( FinQuiver( "q(u,z,v)[a:u->z,b:z->v]" ) );; L := HomalgFieldOfRationals( )[C];;
gap> relations := [ L.id_z - L.id_z, 2 * L.id_z ];; f := PreCompose( L.a, L.b );;
gap> red := ReductionOfMorphismWithCertificate( L, f, relations );;
gap> IsZeroForMorphisms( red.remainder );
true
gap> red.terms[1][3];
2
gap> VerifyEqualityCertificateForMorphisms( L, f, red.remainder, relations, red );
true
gap> bad := rec( terms := List( red.terms, ShallowCopy ) );; bad.terms[1][2] := L.id_u;;
gap> VerifyEqualityCertificateForMorphisms( L, f, red.remainder, relations, bad );
false

# Unit-leading relations over Z, and normalization over a finite field.
gap> C := PathCategory( FinQuiver( "q(o)[x:o->o,y:o->o]" ) );;
gap> L := HomalgRingOfIntegers( )[C];; relations := [ L.x * L.y - L.x, L.y * L.x - L.y ];;
gap> cert := EqualityCertificateForMorphisms( L, L.x^2, L.x, relations );;
gap> VerifyEqualityCertificateForMorphisms( L, L.x^2, L.x, relations, cert );
true
gap> L := HomalgRingOfIntegers( 5 )[C];; relations := [ 2 * ( L.x * L.y - L.x ), 3 * ( L.y * L.x - L.y ) ];;
gap> cert := EqualityCertificateForMorphisms( L, L.x^2, L.x, relations );;
gap> VerifyEqualityCertificateForMorphisms( L, L.x^2, L.x, relations, cert );
true

# Both relations vanish modulo (2,x^2), but y survives.
gap> L := HomalgRingOfIntegers( )[C];;
gap> half := MorphismConstructor( L, L.o, Pair( [ 1/2 ], [ IdentityMorphism( C, C.o ) ] ), L.o );;
gap> bad := rec( terms := [ [ 1, half, 1, L.id_o ], [ -1, half, 2, L.id_o ] ] );;
gap> VerifyEqualityCertificateForMorphisms( L, L.y, L.y - L.y, [ L.x * L.x + 2 * L.y, L.x * L.x ], bad );
false

# A length-zero path cannot connect distinct vertices.
gap> C := PathCategory( FinQuiver( "q(u,v)[]" ) );; L := HomalgFieldOfRationals( )[C];;
gap> p := MorphismConstructor( C, C.u, Pair( 0, [] ), C.v );;
gap> q := MorphismConstructor( C, C.v, Pair( 0, [] ), C.u );;
gap> make_bad := function( p, q )
>     local a, b;
>     a := MorphismConstructor( L, L.u, Pair( [ 1 ], [ p ] ), L.v );
>     b := MorphismConstructor( L, L.v, Pair( [ 1 ], [ q ] ), L.u );
>     return rec( terms := [ [ 1, a, 1, b ] ] );
> end;;
gap> z := ZeroMorphism( L, L.u, L.u );;
gap> VerifyEqualityCertificateForMorphisms( L, L.id_u, z, [ L.id_v ], make_bad( p, q ) );
false

# Valid paths must agree with the endpoints of their linear combination.
gap> VerifyEqualityCertificateForMorphisms( L, L.id_u, z, [ L.id_v ], make_bad( IdentityMorphism( C, C.u ), IdentityMorphism( C, C.v ) ) );
false
gap> STOP_TEST( "GroebnerBasisCertificates.tst", 1 );
