# SPDX-License-Identifier: GPL-2.0-or-later
gap> LoadPackage( "FpLinearCategories", false );;
gap> START_TEST( "CornerActions.tst" );

# A noncentral rank-two idempotent in M_3. Check every entry of the
# restricted right regular representation against categorical composition.
gap> check_action := function ( k )
>     local C, A, X, basis, combine, e, corner, elements, i, j, es;
>     C := CategoryOfRows( k );
>     A := AlgebroidFromDataTables( DataTablesOfLinearCategory( C, [ ObjectConstructor( C, 3 ) ] ) );
>     X := A.X1;
>     basis := BasisOfExternalHom( A, X, X );
>     combine := row -> MorphismConstructor( A, X, row, X );
>     es := PrimitiveIdempotentsOfIdentityOrFail( X );
>     Assert( 0, Length( es ) = 3 and IsCompleteFamilyOfPrimitiveOrthogonalIdempotentsOrFail( X, es ) );
>     e := es[1] + es[2];
>     e := e + First( List( basis, f -> PreCompose( e, PreCompose( f, es[3] ) ) ),
>                     f -> not IsZeroForMorphisms( A, f ) );
>     corner := FP_LINEAR_CORNER_REPRESENTATION( A, e, basis, CoefficientsList, combine );
>     Assert( 0, Length( corner.rows ) = 4 );
>     elements := List( corner.rows, combine );
>     for i in [ 1 .. 4 ] do
>         for j in [ 1 .. 4 ] do
>             Assert( 0, corner.matrices[i][j] * corner.rows =
>                 CoefficientsList( PreCompose( elements[j], elements[i] ) ) );
>         od;
>     od;
> end;;
gap> check_action( HomalgFieldOfRationals( ) );
gap> check_action( HomalgRingOfIntegers( 2 ) );
gap> STOP_TEST( "CornerActions.tst", 1 );
