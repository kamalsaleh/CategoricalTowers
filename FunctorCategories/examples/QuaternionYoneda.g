# SPDX-License-Identifier: GPL-2.0-or-later
#! @BeginChunk QuaternionYoneda
#! Identify each syzygy with the simple module using the periodic
#! extension. The four degree-one classes are the periodicity class
#! and its multiples by the Hamilton generators and their product.
#! @Example
LoadPackage( "FunctorCategories", false );;
ReadPackage( "FunctorCategories", "examples/QuaternionDualNumbers.g" );;
onSimple := a -> ColiftAlongEpimorphism( PB, p, PreCompose( PB, ApplyFunctor( Y, corner( a ) ), p ) );;
qi := onSimple( A.i );;
qj := onSimple( A.j );;
qk := onSimple( PreCompose( A.i, A.j ) );;
classes := [ IdentityMorphism( S ), qi, qj, qk ];;
product := { r, a, b } -> YonedaProductOfPeriodicExtensions( r, a, 1, b, 1 );;
IsCongruentForMorphisms( PB, product( small, qi, qj ), qk );
#! true
IsCongruentForMorphisms( PB, product( small, qj, qi ), -qk );
#! true
#! @EndExample
#! The equivalence preserves the entire multiplication table, with
#! the same order of the two factors. Here the quotient by restrictions
#! is trivial since all maps from the projective to the simple kill its radical.
#! @Example
transport := f -> ApplyFunctor( G, f );;
compatible := pair -> IsCongruentForMorphisms( PA, transport( product( small, pair[1], pair[2] ) ),
    product( large, transport( pair[1] ), transport( pair[2] ) ) );;
ForAll( Cartesian( classes, classes ), compatible );
#! true
#! @EndExample
#! @EndChunk
