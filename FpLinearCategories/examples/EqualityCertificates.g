# SPDX-License-Identifier: GPL-2.0-or-later
# Equality certificates in a linear closure of a path category.
# A term [c,u,i,v] denotes c * PreComposeList([u,relations[i],v]).
# The contexts are morphisms in the ambient linear closure, and i always
# indexes the original relation list, even after completion or normalization.

LoadPackage( "FpLinearCategories", false );
k := HomalgFieldOfRationals( );;
C := PathCategory( FinQuiver( "q(o)[x:o->o,y:o->o]" ) );;
L := k[C];;
relations := [ L.x * L.y - L.x, L.y * L.x - L.y ];;

# Completion is needed to deduce x^2 = x from xy = x and yx = y.
certificate := EqualityCertificateForMorphisms( L, L.x^2, L.x, relations );;
Assert( 0, certificate <> fail );
Assert( 0, VerifyEqualityCertificateForMorphisms( L, L.x^2, L.x, relations, certificate ) );

# One witness, written by hand, is x*r2 - r1*x + r1 = x^2 - x.
# Verification does not use completion, so it also checks hand-written proofs.
one := One( k );;
id := L.id_o;;
manual_certificate := rec( terms := [ [ one, L.x, 2, id ], [ -one, id, 1, L.x ], [ one, id, 1, id ] ] );;
Assert( 0, VerifyEqualityCertificateForMorphisms( L, L.x^2, L.x, relations, manual_certificate ) );

# Reduction returns f = remainder + the certified sum, even for nonzero rest.
f := L.x * relations[2] + L.id_o;;
reduction := ReductionOfMorphismWithCertificate( L, f, relations );;
Assert( 0, VerifyEqualityCertificateForMorphisms( L, f, reduction.remainder, relations, reduction ) );

# Reuse completion and its witnesses for several calculations:
data := GroebnerBasisWithCertificates( L, relations );;
Assert( 0, ForAll( [ 1 .. Length( data.basis ) ], i -> VerifyEqualityCertificateForMorphisms( L, data.basis[i], ZeroMorphism( L, L.o, L.o ), relations, rec( terms := data.certificates[i] ) ) ) );

# Quotient convenience methods certify the current ambient representatives.
Q := L / relations;;
certificate := EqualityCertificateForMorphisms( Q, Q.x^2, Q.x );;
Assert( 0, VerifyEqualityCertificateForMorphisms( Q, Q.x^2, Q.x, certificate ) );
Assert( 0, EqualityCertificateForMorphisms( Q, Q.x, Q.id_o ) = fail );
