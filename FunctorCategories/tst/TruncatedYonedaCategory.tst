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
gap> T.generated_in_degree_one and T.quadratic and T.relations = [] and T.truncation_degrees = [4];
true
gap> List( MinimalSetOfDefiningRelationsOfAlgebroid( T.presentation ), r -> r[4] );
[ [ [ 0, 0, 0, 0 ] ] ]

# The simple over k[x]/(x^3) has identical dimensions but different multiplication.
gap> YonedaExtDimensions( s3, s3 );
[ 1, 1, 1, 1, 1 ]
gap> [ R.generator_degrees, R.generated_in_degree_one, R.quadratic ];
[ [ 1, 2 ], false, false ]
gap> [ R.relation_degrees, R.truncation_degrees ];
[ [ 2, 3 ], [ 5, 6 ] ]
gap> List( R.relations, r -> r[4] );
[ [ [ 0, 0 ] ], [ [ 0, 1 ], [ 1, 0 ] ] ]
gap> IsZeroForMorphisms( PreCompose( u, u ) ) and PreCompose( u, v ) = PreCompose( v, u );
true
gap> not IsZeroForMorphisms( PreCompose( u, v ) ) and not IsZeroForMorphisms( PreCompose( v, v ) );
true
gap> Set( DegreesOfBasesElements( R.presentation )[1][1] );
[ 0, 1, 2, 3, 4 ]
gap> checkBound := function( d )
>     local Y, r;
>     Y := TruncatedYonedaCategory( C3, d );
>     r := GradedYonedaPresentation( Y, [ ObjectConstructor( Y, SimpleObjects( C3 )[1] ) ] );
>     Assert( 0, r.generated_in_degree_one = ( d < 2 ) and r.quadratic = ( d < 2 ) );
>     Assert( 0, r.relation_degrees = Filtered( [2,3], n -> n <= d ) );
> end;;
gap> Perform( [0,1,2,3], checkBound );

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
>     local Y, L, a, b, p, r;
>     Y := TruncatedYonedaCategory( C, d );
>     L := List( S, x -> ObjectConstructor( Y, x ) );
>     a := HomogeneousYonedaMorphism( L[3], L[2], 1, v );
>     b := HomogeneousYonedaMorphism( L[2], L[1], 1, w );
>     p := PreCompose( a, b );
>     Assert( 0, IsZeroForMorphisms( p ) = (d = 1) );
>     r := GradedYonedaPresentation( Y, L );
>     Assert( 0, r.quadratic and r.generator_degrees = [1,1] and r.relations = [] );
>     Assert( 0, Length( r.truncation_relations ) = 2-d );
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
