# SPDX-License-Identifier: GPL-2.0-or-later
gap> LoadPackage( "FunctorCategories", false );;
gap> START_TEST( "GabrielSpeciesA3" );
gap> k := HomalgFieldOfRationals( );;
gap> A := AlgebroidFromDataTables( k[PathCategory( FinQuiver( "q(u,v,w)[a:u->v,b:v->w]" ) )] );;
gap> C := PreSheaves( A : check_admissibility := true );;
gap> W := CategoryWithCertifiedAdditiveGeneratorsOrFail( C, 6 );;
gap> S := GabrielSpecies( W );; Q := GabrielQuiver( W );;
gap> List( SetOfObjects( S ), SpeciesRepresentative ) = CertifiedAdditiveGenerators( W );
true
gap> [ NumberOfObjects( Q ), NumberOfMorphisms( Q ), Set( ArrowValuations( S ) ) ];
[ 6, 6, [ [ 1, 1 ] ] ]
gap> endpoints := q -> [ IndicesOfSources( q ), IndicesOfTargets( q ) ];;
gap> endpoints( Q ) = endpoints( GabrielQuiver( AuslanderAlgebra( W ) ) );
true
gap> ForAll( SetOfMorphisms( S ), a -> IrreducibleMorphismBasis( a ) =
>     BasisOfIrreducibleMorphisms( W, SpeciesRepresentative( Source( a ) ), SpeciesRepresentative( Range( a ) ) ) );
true
gap> STOP_TEST( "GabrielSpeciesA3", 1 );
