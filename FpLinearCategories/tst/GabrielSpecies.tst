# SPDX-License-Identifier: GPL-2.0-or-later
gap> LoadPackage( "FpLinearCategories", false );;
gap> START_TEST( "GabrielSpecies" );
gap> ReadPackage( "FpLinearCategories", "examples/GabrielSpecies.g" );;
gap> check := function( C )
>     local S, a, u, v, s, t, id;
>     S := GabrielSpecies( C );
>     Assert( 0, List( SetOfObjects( S ), x -> Dimension( ResidueDivisionAlgebra( x ) ) ) = [ 2, 1 ] );
>     Assert( 0, ArrowValuations( S ) = [ [ 1, 2 ] ] );
>     a := SetOfMorphisms( S )[1];
>     u := SpeciesRepresentative( Source( a ) );
>     v := SpeciesRepresentative( Range( a ) );
>     Assert( 0, Length( IrreducibleMorphismBasis( a ) ) = 2 );
>     Assert( 0, ComponentsOfMinimalRightAlmostSplitMorphism( C, v ) = IrreducibleMorphismBasis( a ){[1]} );
>     Assert( 0, ComponentsOfMinimalLeftAlmostSplitMorphism( C, u ) = IrreducibleMorphismBasis( a ) );
>     Assert( 0, ComponentsOfMinimalRightAlmostSplitMorphism( Opposite( u ) ) =
>         List( ComponentsOfMinimalLeftAlmostSplitMorphism( u ), Opposite ) );
>     s := SourceActionMatrices( a );
>     t := TargetActionMatrices( a );
>     id := One( CommutativeSemiringOfLinearCategory( C ) ) * IdentityMat( 2 );
>     Assert( 0, s[1] = id and IsZero( s[2]^2 + s[2] + id ) and t = [ id ] );
>     Assert( 0, ObjectList( Source( MinimalRightAlmostSplitMorphism( v ) ) ) = ObjectList( u ) );
>     Assert( 0, ObjectList( Range( MinimalLeftAlmostSplitMorphism( u ) ) ) = Concatenation( ObjectList( v ), ObjectList( v ) ) );
> end;;
gap> check( C );
gap> ArrowValuations( GabrielSpecies( Opposite( C ) ) );
[ [ 2, 1 ] ]
gap> check( AdditiveClosure( triangle( HomalgRingOfIntegers( 2 ) ) ) );
gap> GabrielQuiver( C );
Error, the ordinary Gabriel quiver requires split residues, use GabrielSpecies\
 instead

# Parallel arrows contribute one bimodule. Repeated vertices disappear.
gap> k := HomalgFieldOfRationals( );;
gap> A := AlgebroidFromDataTables( k[PathCategory( FinQuiver( "q(u,v)[a:u->v,b:u->v]" ) )] );;
gap> C := AdditiveClosure( A );;
gap> [ NumberOfMorphisms( GabrielQuiver( C ) ), ArrowValuations( GabrielSpecies( C ) ) ];
[ 2, [ [ 2, 2 ] ] ]
gap> B := AlgebroidFromDataTables( DataTablesOfLinearCategory( A, [ A.u, A.v, A.v ] ) );;
gap> ArrowValuations( GabrielSpecies( B ) );
[ [ 2, 2 ] ]

# Retain a chosen lift with a nonzero component in the radical square.
gap> m := [ [0,1,0], [0,0,1], [0,0,0] ];;
gap> R := AlgebroidFromDataTables( [ k, "q(t)[z:t->t]", [ [ [ [], [1], [1,1] ] ] ], [ [m] ], [ [m] ], true ] : FinalizeCategory := false );;
gap> AddBasisOfIrreducibleMorphisms( R, { cat, x, y } -> [ 2 * cat.z + PreCompose( cat.z, cat.z ) ] );;
gap> Finalize( R );;
gap> arrow := SetOfMorphisms( GabrielSpecies( R ) )[1];;
gap> IrreducibleMorphismBasis( arrow ) = [ 2 * R.z + PreCompose( R.z, R.z ) ];
true
gap> SourceActionMatrices( arrow ) = [ [ [ 1 ] ] ] and TargetActionMatrices( arrow ) = [ [ [ 1 ] ] ];
true
gap> STOP_TEST( "GabrielSpecies", 1 );
