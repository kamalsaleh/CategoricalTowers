# SPDX-License-Identifier: GPL-2.0-or-later
gap> LoadPackage( "FunctorCategories", false );;
gap> START_TEST( "ValuedMeshesQuaternion" );
gap> ReadPackage( "FunctorCategories", "examples/QuaternionDualNumbers.g" );;

# The projective cover is the middle term of the mesh at the simple.
gap> L := [ S, Source( p ) ];;
gap> Q := AuslanderReitenSpecies( PB, L );;
gap> ArrowValuations( Q );
[ [ 1, 1 ], [ 1, 1 ] ]
gap> List( SetOfObjects( Q ), v -> [ Dimension( ResidueDivisionAlgebra( v ) ), IsCommutative( ResidueDivisionAlgebra( v ) ) ] );
[ [ 4, false ], [ 4, false ] ]
gap> List( SetOfMorphisms( Q ), a -> Length( IrreducibleMorphismBasis( a ) ) );
[ 4, 4 ]
gap> relations := ValuedMeshRelations( PB, L );;
gap> List( relations, m -> [ m.source, m.target, Length( m.components ) ] );
[ [ 1, 1, 1 ] ]
gap> pair := relations[1].components[1];;
gap> ForAny( BasisOfExternalHom( PB, Range( pair[1] ), Source( p ) ), IsIsomorphism );
true
gap> IsZeroForMorphisms( PreCompose( pair[1], pair[2] ) );
true
gap> STOP_TEST( "ValuedMeshesQuaternion", 1 );
