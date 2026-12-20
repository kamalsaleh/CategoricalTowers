# SPDX-License-Identifier: GPL-2.0-or-later
gap> LoadPackage( "FunctorCategories", false );;
gap> START_TEST( "ValuedMeshesA3" );
gap> k := HomalgFieldOfRationals( );;
gap> A := AlgebroidFromDataTables( k[PathCategory( FinQuiver( "q(u,v,w)[a:u->v,b:v->w]" ) )] );;
gap> C := PreSheaves( A : check_admissibility := true );;
gap> W := CategoryWithCertifiedAdditiveGeneratorsOrFail( C, 6 );;
gap> L := CertifiedAdditiveGenerators( W );;
gap> S := AuslanderReitenSpecies( W, L );;
gap> meshes := ValuedMeshRelations( W );;
gap> Length( meshes ) = 3 and Set( ArrowValuations( S ) ) = [ [ 1, 1 ] ];
true
gap> endpoints := relations -> List( relations, m -> [ m.source, m.target ] );;
gap> endpoints( meshes ) = endpoints( MeshRelations( W, L ) );
true
gap> arrows := List( SetOfMorphisms( S ), IrreducibleMorphismBasis );;
gap> value := pair -> arrows[pair[1]][pair[2]];;
gap> ForAll( meshes, m -> IsZeroForMorphisms( W, Sum( List( m.terms,
>     t -> t[1] * PreCompose( W, value( t[2][1] ), value( t[2][2] ) ) ) ) ) );
true
gap> STOP_TEST( "ValuedMeshesA3", 1 );
