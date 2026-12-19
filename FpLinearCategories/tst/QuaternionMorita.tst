# SPDX-License-Identifier: GPL-2.0-or-later
gap> LoadPackage( "FpLinearCategories", false );;
gap> START_TEST( "QuaternionMorita.tst" );
gap> ReadPackage( "FpLinearCategories", "examples/QuaternionMorita.g" );;
gap> [ Dimension( B ), IsBasicAlgebroid( B ), IsSplitAlgebroid( B ) ];
[ 4, true, false ]
gap> ForAll( arrows, a -> recover( ApplyFunctor( D, a ) ) = a );
true

# Check the order of the quaternion factors in a nondiagonal entry.
gap> a := arrows[6];; b := arrows[11];;
gap> PreCompose( a, b ) <> PreCompose( b, a );
true
gap> recover( PreCompose( ApplyFunctor( D, a ), ApplyFunctor( D, b ) ) ) = PreCompose( a, b );
true
gap> J := FunctorToAdditiveClosureOfBasicAlgebroid( B );;
gap> ForAll( BasisOfExternalHom( B, B.X1, B.X1 ),
>     h -> MorphismFromBasicProjectiveMatrix( B, B.X1, ApplyFunctor( J, h ), B.X1 ) = h );
true
gap> STOP_TEST( "QuaternionMorita.tst", 1 );
