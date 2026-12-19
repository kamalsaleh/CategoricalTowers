# SPDX-License-Identifier: GPL-2.0-or-later
LoadPackage( "HomotopyCategories", false );;
ReadPackage( "FunctorCategories", "examples/QuaternionPreSheaves.g" );;
kmor := MoritaEquivalenceOfPreSheavesByCochains( A );;
KF := kmor.forward;;
KG := kmor.backward;;
KA := SourceOfFunctor( KF );;
KB := SourceOfFunctor( KG );;

# The differential is the Yoneda image of the matrix unit e12.
# Its image has half the dimension of the regular module.
delta := ApplyFunctor( Y, arrows[5] );;
Assert( 0, RankOfObject( ImageObject( delta( A.X1 ) ) ) = 8 );
T := CreateComplex( KA, [ delta ], 0 );;
FT := ApplyFunctor( KF, T );;
Assert( 0, IsWellDefined( T ) and IsWellDefined( FT ) );
etaT := ApplyNaturalTransformation( kmor.unit, T );;
epsFT := ApplyNaturalTransformation( kmor.counit, FT );;
Assert( 0, IsOne( PreCompose( KB, ApplyFunctor( KF, etaT ), epsFT ) ) );
GFT := ApplyFunctor( KG, FT );;
etaGFT := ApplyNaturalTransformation( kmor.unit, GFT );;
Assert( 0, IsOne( PreCompose( KA, etaGFT, ApplyFunctor( KG, epsFT ) ) ) );

# The identity differential gives a contractible two-term complex.
disk := CreateComplex( KA, [ IdentityMorphism( M ) ], 0 );;
Assert( 0, IsZeroForObjects( KA, disk ) and IsZeroForObjects( KB, ApplyFunctor( KF, disk ) ) );
