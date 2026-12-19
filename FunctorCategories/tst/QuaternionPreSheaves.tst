# SPDX-License-Identifier: GPL-2.0-or-later
gap> LoadPackage( "FunctorCategories", false );;
gap> START_TEST( "QuaternionPreSheaves.tst" );
gap> ReadPackage( "FunctorCategories", "examples/QuaternionPreSheaves.g" );;
gap> [ RankOfObject( R( A.X1 ) ), RankOfObject( ApplyFunctor( F, R )( B.X1 ) ),
>       RankOfObject( P( B.X1 ) ), RankOfObject( M( A.X1 ) ) ];
[ 16, 8, 4, 8 ]
gap> IsWellDefined( M ) and IsIsomorphism( u ) and IsIsomorphism( c );
true
gap> IsOne( PreCompose( PA, u, ApplyFunctor( G, c ) ) );
true
gap> IsOne( PreCompose( PB, ApplyFunctor( F, u ), ApplyNaturalTransformation( mor.counit, ApplyFunctor( F, M ) ) ) );
true

# Check both inverse Hom maps on noncommuting endomorphisms.
gap> maps := List( BasisOfExternalHom( B, B.X1, B.X1 ), a -> ApplyFunctor( YB, a ) );;
gap> ForAll( maps, h -> IsCongruentForMorphisms( PB,
>     mor.inverse_on_backward_hom( P, ApplyFunctor( G, h ), P ), h ) );
true
gap> ForAll( maps, h -> IsCongruentForMorphisms( PA,
>     mor.inverse_on_forward_hom( M, ApplyFunctor( F, ApplyFunctor( G, h ) ), M ), ApplyFunctor( G, h ) ) );
true
gap> ForAll( Cartesian( maps, maps ), pair -> IsCongruentForMorphisms( PA,
>     ApplyFunctor( G, PreCompose( PB, pair[1], pair[2] ) ),
>     PreCompose( PA, ApplyFunctor( G, pair[1] ), ApplyFunctor( G, pair[2] ) ) ) );
true

# The same construction recovers a map between unequal objects.
gap> h := InjectionOfCofactorOfDirectSum( PB, [ P, P ], 1 );;
gap> IsCongruentForMorphisms( PB, mor.inverse_on_backward_hom( P, ApplyFunctor( G, h ), Range( h ) ), h );
true
gap> STOP_TEST( "QuaternionPreSheaves.tst", 1 );
