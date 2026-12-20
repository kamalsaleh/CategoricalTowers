# SPDX-License-Identifier: GPL-2.0-or-later
gap> LoadPackage( "FunctorCategories", false );;
gap> START_TEST( "TruncatedYonedaCategoryOfPreSheaves" );
gap> ReadPackage( "FunctorCategories", "examples/TruncatedYonedaCategory.g" );;
gap> YonedaExtDimensions( s, s );
[ 1, 1, 1, 1 ]
gap> not IsZeroForMorphisms( t3 ) and IsZeroForMorphisms( PreCompose( t3, t ) );
true
gap> PreCompose( t, t2 ) = t3 and PreCompose( f, f ) = id + t + t + t2;
true
gap> g := InverseForMorphisms( f );;
gap> IsIsomorphism( f ) and not IsIsomorphism( t ) and g = id - t + t2 - t3;
true
gap> PreCompose( f, g ) = id and PreCompose( g, f ) = id;
true
gap> List( [0..3], n -> YonedaComponent( g, n ) ) = [ id, -t, t2, -t3 ];
true
gap> IsZeroForMorphisms( ApplyFunctor( DegreeZeroYonedaProjection( Y ), t ) );
true
gap> List( MinimalSetOfDefiningRelationsOfAlgebroid( P ), r -> r[4] );
[ [ [ 0, 0, 0, 0 ] ] ]

# Off-diagonal degree-one maps on two copies of the simple.
gap> inc := List( [1,2], i -> InjectionOfCofactorOfDirectSum( [s,s], i ) );;
gap> pr := List( [1,2], i -> ProjectionInFactorOfDirectSum( [s,s], i ) );;
gap> a := PreCompose( PreCompose( pr[1], t ), inc[2] );;
gap> b := PreCompose( PreCompose( pr[2], t ), inc[1] );;
gap> PreCompose( a, b ) <> PreCompose( b, a );
true
gap> PreCompose( a+b, a+b ) = PreCompose( a, b ) + PreCompose( b, a );
true
gap> PreCompose( PreCompose( a, b ), a ) = PreCompose( a, PreCompose( b, a ) )
>    and not IsZeroForMorphisms( PreCompose( PreCompose( a, b ), a ) );
true

# A nonzero Yoneda product between distinct simples, and its truncation.
gap> ReadPackage( "FunctorCategories", "examples/AuslanderReitenAndExt.g" );;
gap> checkDegree := function( C, S, d )
>     local Y, L, a, b, p;
>     Y := TruncatedYonedaCategory( C, d );
>     L := List( S, x -> ObjectConstructor( Y, x ) );
>     a := HomogeneousYonedaMorphism( L[3], L[2], 1, v );
>     b := HomogeneousYonedaMorphism( L[2], L[1], 1, w );
>     p := PreCompose( a, b );
>     Assert( 0, IsZeroForMorphisms( p ) = (d = 1) );
>     if d = 2 then
>         Assert( 0, YonedaCoordinates( p ) = [ [], [], vw ] );
>         Assert( 0, Length( BasisOfRadicalOfExternalHom( L[3], L[1] ) ) = 1 );
>     fi;
> end;;
gap> checkDegree( C, S, 1 );
gap> checkDegree( C, S, 2 );

# The entire category on certified generators also has a Gabriel species.
gap> W := CategoryWithCertifiedAdditiveGeneratorsOrFail( C, 5 );;
gap> Y := TruncatedYonedaCategory( W, 1 );;
gap> Length( CertifiedAdditiveGenerators( Y ) );
5
gap> ArrowValuations( GabrielSpecies( Y ) );
[ [ 1, 1 ], [ 1, 1 ], [ 1, 1 ], [ 1, 1 ], [ 1, 1 ], [ 1, 1 ] ]

# The full subcategory on the two simples of the nonsplit B2 example.
gap> ReadPackage( "FunctorCategories", "examples/ValuedMeshesB2.g" );;
gap> checkSpecies := function( C, L )
>     local Y, V, B, Q;
>     Y := TruncatedYonedaCategory( C, 2 );
>     V := List( L{[1,4]}, x -> ObjectConstructor( Y, x ) );
>     Assert( 0, YonedaExtDimensions( V[2], V[1] ) = [0,2,0] );
>     B := AlgebroidFromDataTables( DataTablesOfLinearCategory( Y, V ) );
>     Q := GabrielSpecies( B );
>     Assert( 0, List( SetOfObjects( Q ), v -> Dimension( ResidueDivisionAlgebra( v ) ) ) = [2,1] );
>     Assert( 0, IndicesOfSources( Q ) = [2] and IndicesOfTargets( Q ) = [1] );
>     Assert( 0, ArrowValuations( Q ) = [ [2,1] ] );
> end;;
gap> checkSpecies( C, L );
gap> F := PreSheaves( triangle( HomalgRingOfIntegers( 2 ) ) );;
gap> checkSpecies( F, representatives( F ) );
gap> STOP_TEST( "TruncatedYonedaCategoryOfPreSheaves", 1 );
