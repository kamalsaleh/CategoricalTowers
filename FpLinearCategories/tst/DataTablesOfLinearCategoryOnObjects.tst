gap> # SPDX-License-Identifier: GPL-2.0-or-later
gap> LoadPackage( "FpLinearCategories", false );;
gap> START_TEST( "DataTablesOfLinearCategoryOnObjects.tst" );
gap> k := HomalgFieldOfRationals( );;
gap> C := CategoryOfRows( k );;
gap> objects := List( [ 2, 1, 0, 1 ], n -> ObjectConstructor( C, n ) );;
gap> tables := DataTablesOfLinearCategory( C, objects );;
gap> Length( tables );
8
gap> data := tables[8];;
gap> List( objects, data.inverse_on_objects );
[ 1, 2, 3, 2 ]
gap> A := AlgebroidFromDataTables( tables );;
gap> [ Length( tables ), Length( RecNames( data ) ) ];
[ 8, 4 ]
gap> List( [ 5 .. 8 ], n -> Length( CategoryDatum( AlgebroidFromDataTables( tables{[1..n]} ) ) ) );
[ 7, 7, 7, 7 ]
gap> embed := d -> f -> d.embedding_on_morphisms(
>     d.embedding_on_objects( Source( f ) ), f, d.embedding_on_objects( Range( f ) ) );;
gap> image := embed( data );;
gap> CategoryDatum( A ){[3..7]} = tables{[3..7]};
true
gap> IsAdmissibleAlgebroid( A );
false
gap> O := SetOfObjects( A );;
gap> List( O, X -> RankOfObject( data.embedding_on_objects( X ) ) );
[ 2, 1, 0, 1 ]
gap> Length( SetOfGeneratingMorphisms( A ) );
13
gap> ForAll( O, X -> IsEqualToIdentityMorphism( image( IdentityMorphism( A, X ) ) ) );
true

# In rank two the identity is the sum of two matrix units.
# Verify that each image basis spans the whole ambient hom.
gap> for obj1 in O do
>     for obj2 in O do
>         B := BasisOfExternalHom( A, obj1, obj2 );
>         d := RankOfObject( data.embedding_on_objects( obj1 ) ) * RankOfObject( data.embedding_on_objects( obj2 ) );
>         Assert( 0, Length( B ) = d );
>         if d > 0 then
>             rows := List( B, b -> CoefficientsOfMorphism( C, image( b ) ) );
>             Assert( 0, RowRankOfMatrix( HomalgMatrix( rows, d, d, k ) ) = d );
>         fi;
>         z := ZeroMorphism( A, obj1, obj2 );
>         Assert( 0, IsZeroForMorphisms( image( PreCompose( A, z, IdentityMorphism( A, obj2 ) ) ) ) );
>     od;
> od;
gap> for obj1 in O do
>     for f in Concatenation( List( O, obj2 -> BasisOfExternalHom( A, obj2, obj1 ) ) ) do
>         for g in Concatenation( List( O, obj2 -> BasisOfExternalHom( A, obj1, obj2 ) ) ) do
>             Assert( 0, IsCongruentForMorphisms( image( PreCompose( A, f, g ) ),
>                 PreCompose( C, image( f ), image( g ) ) ) );
>         od;
>     od;
> od;

# Reconstruct cells from the inverse data, including zero and repeated objects.
gap> vertex := X -> ObjectConstructor( A, data.inverse_on_objects( X ) );;
gap> lift := function ( i, f, j )
>     return MorphismConstructor( A, O[i], data.inverse_on_morphisms( i, f, j ), O[j] );
> end;;
gap> ForAll( objects, X -> IsEqualForObjects( C, data.embedding_on_objects( vertex( X ) ), X ) );
true
gap> for i in [ 1 .. 4 ] do
>     for j in [ 1 .. 4 ] do
>         for f in Concatenation( BasisOfExternalHom( A, O[i], O[j] ), [ ZeroMorphism( A, O[i], O[j] ) ] ) do
>             Assert( 0, IsCongruentForMorphisms( A, lift( i, image( f ), j ), f ) );
>         od;
>         for g in BasisOfExternalHom( C, objects[i], objects[j] ) do
>             Assert( 0, IsCongruentForMorphisms( C, image( lift( i, g, j ) ), g ) );
>         od;
>     od;
> od;
gap> f := 2 * IdentityMorphism( C, objects[1] ) - BasisOfExternalHom( C, objects[1], objects[1] )[2];;
gap> IsCongruentForMorphisms( C, image( lift( 1, f, 1 ) ), f );
true
gap> AC := AdditiveClosure( A );;
gap> S := ObjectConstructor( AC, [ O[1], O[3] ] );;
gap> e := IdentityMorphism( AC, S );;
gap> IsCongruentForMorphisms( PreCompose( AC, e, e ), e );
true
gap> SetOfObjects( AlgebroidFromDataTables( DataTablesOfLinearCategory( C, [] ) ) );
[  ]

# Repeated rank-two objects have different diagonal and off-diagonal bases.
# The inverse data are available before constructing either algebroid.
gap> M := 2 / C;;
gap> L := [ M, M ];;
gap> t := DataTablesOfLinearCategory( C, L );;
gap> d := t[8];;
gap> L[1] := 1 / C;;
gap> id := IdentityMorphism( C, M );;
gap> d.inverse_on_objects( M );
1
gap> diagonal := d.inverse_on_morphisms( 1, id, 1 );;
gap> off_diagonal := d.inverse_on_morphisms( 1, id, 2 );;
gap> [ diagonal, off_diagonal ];
[ [ 1, 0, 0, 0 ], [ 1, 0, 0, 1 ] ]
gap> for B in [ AlgebroidFromDataTables( t ), AlgebroidFromDataTables( t{[1..7]} ) ] do
>     Assert( 0, IsEqualForObjects( C, d.embedding_on_objects( B.X1 ), M ) );
>     h := MorphismConstructor( B, B.X1, off_diagonal, B.X2 );
>     Assert( 0, IsCongruentForMorphisms( C, embed( d )( h ), id ) );
>     Assert( 0, diagonal = MorphismDatum( B, IdentityMorphism( B, B.X1 ) ) );
> od;

# A composite must be discovered even when the intermediate vertex is absent.
gap> D := k[PathCategory( FinQuiver( "q(X,Y,Z)[a:X->Y,b:Y->Z]" ) )];;
gap> tables := DataTablesOfLinearCategory( D, [ D.X, D.Z ] );;
gap> A := AlgebroidFromDataTables( tables );;
gap> IsCongruentForMorphisms( embed( tables[8] )( A.g1 ), PreCompose( D.a, D.b ) );
true
gap> tables[8].inverse_on_morphisms( 1, PreCompose( D.a, D.b ), 2 ) = CoefficientsList( A.g1 );
true
gap> STOP_TEST( "DataTablesOfLinearCategoryOnObjects.tst", 1 );
