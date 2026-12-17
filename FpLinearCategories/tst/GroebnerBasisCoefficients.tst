gap> LoadPackage( "FpLinearCategories", false );
true
gap> START_TEST( "GroebnerBasisCoefficients.tst" );
gap> C := PathCategory( FinQuiver( "q(o)[x:o->o,y:o->o]" ) );;
gap> ZC := HomalgRingOfIntegers( )[C];;

# Unit-leading relations over Z remain supported.
gap> ReducedGroebnerBasis( ZC, [ -ZC.x ] ) = [ ZC.x ];
true
gap> ReductionOfMorphism( ZC, 2 * ZC.x, [ ZC.x ] ) = ZeroMorphism( ZC, ZC.o, ZC.o );
true
gap> Length( GroebnerBasis( ZC, [ ZC.x - ZC.y ] ) );
1

# Inverting 2 in Q must not silently change a problem over Z.
gap> saved_break_on_error := BreakOnError;; BreakOnError := false;;
gap> ReductionOfMorphism( ZC, ZC.x, [ 2 * ZC.x ] );
Error, Groebner basis: leading coefficient is not a unit in the underlying ring
gap> GroebnerBasis( ZC, [ 2 * ZC.x ] );
Error, Groebner basis: leading coefficient is not a unit in the underlying ring
gap> ReducedGroebnerBasisWithGivenGroebnerBasis( ZC, [ 2 * ZC.x ] );
Error, Groebner basis: leading coefficient is not a unit in the underlying ring

# Unit-leading inputs can generate a nonunit-leading relation (2*x or 2*y).
gap> GroebnerBasis( ZC, [ ZC.x - ZC.y, ZC.x + ZC.y ] );
Error, Groebner basis: leading coefficient is not a unit in the underlying ring
gap> ReducedGroebnerBasisWithGivenGroebnerBasis( ZC, [ ZC.x - ZC.y, ZC.x + ZC.y ] );
Error, Groebner basis: leading coefficient is not a unit in the underlying ring
gap> BreakOnError := saved_break_on_error;;

# The same coefficients are valid over Q.
gap> QC := HomalgFieldOfRationals( )[C];;
gap> ReducedGroebnerBasis( QC, [ 2 * QC.x ] ) = [ QC.x ];
true
gap> IsZeroForMorphisms( ReductionOfMorphism( QC, QC.x, [ 2 * QC.x ] ) );
true
gap> Length( ReducedGroebnerBasis( QC, [ QC.x - QC.y, QC.x + QC.y ] ) );
2

# Positive characteristic fields also retain normalization.
gap> FC := HomalgRingOfIntegers( 5 )[C];;
gap> ReducedGroebnerBasis( FC, [ 2 * FC.x ] ) = [ FC.x ];
true
gap> STOP_TEST( "GroebnerBasisCoefficients.tst", 1 );
