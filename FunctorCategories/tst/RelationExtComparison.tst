# SPDX-License-Identifier: GPL-2.0-or-later
gap> LoadPackage( "FunctorCategories", false );;
gap> START_TEST( "RelationExtComparison" );
gap> k := HomalgFieldOfRationals( );;

# Parallel arrows and a nonsymmetric change of relation basis.
gap> U := k[PathCategory( FinQuiver( "q(p,q,r)[a:p->q,b:p->q,c:q->r]" ) )];;
gap> A := AlgebroidFromDataTables( U / [ U.a*U.c + 2*(U.b*U.c), U.a*U.c - U.b*U.c ] );;
gap> C := PreSheaves( A : check_admissibility := true );;
gap> T := RelationExtComparison( C );;
gap> Q := QuadraticDualComparison( T );;
gap> Q.is_isomorphism and RankOfObject( Source( Q.comparison ) ) = 2;
true
gap> B := T.ext2[3][1];;
gap> [ Length( T.ext1[2][1].basis ), Length( B.basis ), Length( T.ext2[1][3].basis ) ];
[ 2, 2, 0 ]
gap> List( B.dual_basis, B.to_dual ) = [ [ One( k ), Zero( k ) ], [ Zero( k ), One( k ) ] ];
true
gap> ForAll( B.basis, f -> IsCongruentForMorphisms( C, f, B.from_dual( B.to_dual( f ) ) ) );
true
gap> products := List( [ 1, 2 ], a -> YonedaProductOfArrowClasses( C, a, 3 ) );;
gap> ForAll( [ 1, 2 ], a -> products[a].coordinates = List( T.relations,
> r -> r[3][Position( r[4], [ a-1, 2 ] )] ) );
true
gap> ForAll( products, p -> IsCongruentForMorphisms( C, p.representative, B.from_dual( p.coordinates ) ) );
true

# A cubic relation gives nonzero Ext^2 but zero square in Ext^1.
gap> U := k[PathCategory( FinQuiver( "loop(p)[x:p->p]" ) )];;
gap> A := AlgebroidFromDataTables( U / [ U.x^3 ] );;
gap> C := PreSheaves( A : check_admissibility := true );;
gap> T := RelationExtComparison( C );;
gap> Length( T.ext2[1][1].basis );
1
gap> Q := QuadraticDualComparison( T );;
gap> [ RankOfObject( Source( Q.comparison ) ), RankOfObject( Range( Q.comparison ) ), Q.is_isomorphism ];
[ 0, 1, false ]
gap> p := YonedaProductOfArrowClasses( C, 1, 1 );;
gap> p.coordinates = [ Zero( k ) ] and IsZeroForMorphisms( C, p.representative );
true
gap> simple := T.simples[1];;
gap> DimensionOfExt( C, simple, simple, 2 ) = 1 and YonedaProduct( C, [ simple, simple, simple ], 1, 1, [ One( k ) ], [ One( k ) ] ) = [ Zero( k ) ];
true

# A nonzero restriction from the projective represents the zero class.
gap> u := SyzygyEmbedding( C, simple );;
gap> not IsZeroForMorphisms( u ) and ExtCoefficientsOfProjectiveRepresentative( C, simple, Range( u ), 1, u ) = [];
true

# For the dual numbers the quadratic dual has no relations.
gap> A := AlgebroidFromDataTables( U / [ U.x^2 ] );;
gap> C := PreSheaves( A : check_admissibility := true );;
gap> Q := QuadraticDualComparison( RelationExtComparison( C ) );;
gap> Q.is_isomorphism and RankOfObject( Range( DegreeThreeProjectionOfQuadraticDual( Q ) ) ) = 1;
true

# No composable pairs and no relations.
gap> U := k[PathCategory( FinQuiver( "line(p,q)[x:p->q]" ) )];;
gap> C := PreSheaves( AlgebroidFromDataTables( U ) : check_admissibility := true );;
gap> Q := QuadraticDualComparison( RelationExtComparison( C ) );;
gap> Q.is_isomorphism and IsEmpty( Q.pairs );
true
gap> STOP_TEST( "RelationExtComparison", 1 );
