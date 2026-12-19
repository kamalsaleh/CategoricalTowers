# SPDX-License-Identifier: GPL-2.0-or-later
gap> LoadPackage( "FunctorCategories", false );;
gap> START_TEST( "PreSheafEndomorphismTables.tst" );

# Two copies of a simple give a noncommutative algebra, with a zero
# component at the other vertex. Check both coordinate dictionaries and
# the order of multiplication against composition of natural transformations.
gap> check_tables := function ( k )
>     local A, C, S, M, t, B, X, maps, embed, f, g;
>     A := AlgebroidFromDataTables( k[PathCategory( FinQuiver( "q(u,v)[a:u->v]" ) )] );
>     Assert( 0, IsAdmissibleAlgebroid( A ) );
>     C := PreSheaves( A );
>     S := SimpleObjects( C )[1];
>     M := DirectSum( C, [ S, S ] );
>     t := DataTablesOfLinearCategory( C, [ M ] );
>     B := AlgebroidFromDataTables( t );
>     X := B.X1;
>     maps := BasisOfExternalHom( B, X, X );
>     Assert( 0, Length( maps ) = 4 );
>     embed := f -> t[8].embedding_on_morphisms( M, f, M );
>     for f in maps do
>         Assert( 0, t[8].inverse_on_morphisms( 1, embed( f ), 1 ) = CoefficientsList( f ) );
>         for g in maps do
>             Assert( 0, IsCongruentForMorphisms( C, embed( PreCompose( B, f, g ) ),
>                 PreCompose( C, embed( f ), embed( g ) ) ) );
>         od;
>     od;
> end;;
gap> check_tables( HomalgFieldOfRationals( ) );
gap> check_tables( HomalgRingOfIntegers( 2 ) );
gap> STOP_TEST( "PreSheafEndomorphismTables.tst", 1 );
