# SPDX-License-Identifier: GPL-2.0-or-later
gap> LoadPackage( "FunctorCategories", false );;
gap> START_TEST( "StableQuaternionYoneda.tst" );

# Optional integration with the Frobenius adapter in StableCategories.
gap> if TestPackageAvailability( "StableCategories", ">= 2026.12-01" ) <> fail then
>     ReadPackage( "FunctorCategories", "examples/StableQuaternionYoneda.g" );
> fi;
gap> STOP_TEST( "StableQuaternionYoneda.tst", 1 );
