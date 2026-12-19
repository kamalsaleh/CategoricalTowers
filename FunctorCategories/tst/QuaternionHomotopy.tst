# SPDX-License-Identifier: GPL-2.0-or-later
gap> LoadPackage( "FunctorCategories", false );;
gap> START_TEST( "QuaternionHomotopy.tst" );

# This integration test requires HigherHomologicalAlgebra.
gap> if TestPackageAvailability( "HomotopyCategories" ) <> fail then
>     ReadPackage( "FunctorCategories", "examples/QuaternionHomotopy.g" );
> fi;
gap> STOP_TEST( "QuaternionHomotopy.tst", 1 );
