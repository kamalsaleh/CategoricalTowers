# SPDX-License-Identifier: GPL-2.0-or-later
gap> LoadPackage( "FunctorCategories", false );;
gap> START_TEST( "IntrinsicAuslanderAlgebra" );
gap> k := HomalgFieldOfRationals( );;

# The zero category has an empty transversal.
gap> A := AlgebroidFromDataTables( DataTablesOfLinearCategory( CategoryOfRows( k ), [ ] ) );;
gap> C := PreSheaves( A : FinalizeCategory := false );;
gap> AddAdditiveGenerators( C, cat -> [ ] );
gap> Finalize( C );;
gap> B := AuslanderAlgebra( C );;
gap> [ Dimension( B ), NumberOfObjects( GabrielQuiver( B ) ) ];
[ 0, 0 ]
gap> IsEmpty( SetOfDefiningLinearRelationsOfLinearCategory( MinimalPresentationOfAlgebroid( B ) ) );
true

# Obtain the transversal by decomposing redundant generators, without
# asserting finite type or using the AR search.
gap> A := AlgebroidFromDataTables( k[PathCategory( FinQuiver( "points(p,q)[]" ) )] );;
gap> C := PreSheaves( A : FinalizeCategory := false, check_admissibility := true );;
gap> AddAdditiveGenerators( C, function( cat )
> local p;
> p := IndecomposableProjectiveObjects( cat );
> return [ DirectSum( cat, [ p[1], p[2], p[1] ] ), p[2], p[1] ];
> end );
gap> Finalize( C );;
gap> B := AuslanderAlgebra( C );;
gap> [ Dimension( B ), NumberOfObjects( GabrielQuiver( B ) ), NumberOfMorphisms( GabrielQuiver( B ) ) ];
[ 2, 2, 0 ]
gap> IsEmpty( SetOfDefiningLinearRelationsOfLinearCategory( MinimalPresentationOfAlgebroid( B ) ) );
true

# For the dual numbers one length-two path is zero and the other
# generates the radical of the projective's endomorphism ring.
gap> T := k[PathCategory( FinQuiver( "dual(o)[x:o->o]" ) )];;
gap> A := AlgebroidFromDataTables( T / [ T.x^2 ] );;
gap> C := PreSheaves( A : FinalizeCategory := false );;
gap> SetIsOfFiniteRepresentationType( C, true );
gap> Finalize( C );;
gap> B := AuslanderAlgebra( C );;
gap> Q := GabrielQuiver( B );;
gap> P := MinimalPresentationOfAlgebroid( B );;
gap> [ Dimension( B ), Dimension( P ), NumberOfObjects( Q ), NumberOfMorphisms( Q ) ];
[ 5, 5, 2, 2 ]
gap> Q = AuslanderReitenQuiver( C, CertifiedAdditiveGenerators( C ) );
true
gap> arrows := SetOfGeneratingMorphisms( P );;
gap> F := RealizationFunctorOfMinimalPresentation( P );;
gap> G := InverseOfRealizationFunctorOfMinimalPresentation( P );;
gap> List( arrows, a -> ApplyFunctor( F, a ) ) = MinimalSetOfGeneratingMorphisms( B );
true
gap> cycles := [ PreCompose( P, arrows[1], arrows[2] ), PreCompose( P, arrows[2], arrows[1] ) ];;
gap> Number( cycles, IsZeroForMorphisms );
1
gap> ForAll( cycles, f -> ApplyFunctor( G, ApplyFunctor( F, f ) ) = f );
true
gap> relations := SetOfDefiningLinearRelationsOfLinearCategory( P );;
gap> evaluate := w -> Iterated( List( w, i -> arrows[i+1] ), { f, g } -> PreCompose( P, f, g ) );;
gap> ForAny( relations, r -> Length( r[4] ) = 1 and Length( r[4][1] ) = 2 and IsZeroForMorphisms( evaluate( r[4][1] ) ) );
true
gap> minimal := MinimalSetOfDefiningRelationsOfAlgebroid( P );;
gap> Length( minimal ) = 1 and List( minimal[1][4], Length ) = [ 2 ];
true
gap> STOP_TEST( "IntrinsicAuslanderAlgebra", 1 );
