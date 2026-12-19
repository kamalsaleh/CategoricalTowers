# SPDX-License-Identifier: GPL-2.0-or-later
gap> START_TEST( "RationalKSPartial" );
gap> LoadPackage( "FunctorCategories", false );;
gap> k := HomalgFieldOfRationals( );;
gap> A := AlgebroidFromDataTables( k[PathCategory(
>     FinQuiver( "q(u,v)[a:u->v,b:u->v,c:u->v]" ) )] );;
gap> Assert( 0, IsAdmissibleAlgebroid( A ) );
gap> C := PreSheaves( A );;
gap> V := 8 / Target( C );;
gap> W := 1 / Target( C );;
gap> # Right multiplication by i and j in the row basis (1,i,j,ij).
gap> ri := [ [0,1,0,0], [-1,0,0,0], [0,0,0,-1], [0,0,1,0] ];;
gap> rj := [ [0,0,1,0], [0,0,0,1], [-1,0,0,0], [0,-1,0,0] ];;
gap> id4 := IdentityMat( 4 );;
gap> I8 := KroneckerProduct( IdentityMat( 2 ), ri );;
gap> J8 := KroneckerProduct( IdentityMat( 2 ), rj );;
gap> Z8 := KroneckerProduct( [ [0,1], [2,0] ], id4 );;
gap> # Conjugation by J8 recovers Z8 and I8 from I8 + Z8.
gap> Assert( 0, I8^2 = -IdentityMat( 8 ) and J8^2 = -IdentityMat( 8 ) );
gap> Assert( 0, I8*J8 = -J8*I8 and Z8^2 = 2*IdentityMat( 8 ) );
gap> Assert( 0, Z8*I8 = I8*Z8 and Z8*J8 = J8*Z8 );
gap> Assert( 0, J8^-1*(I8+Z8)*J8 = Z8-I8 );
gap> # These eight independent right multiplications generate the quaternion
gap> # algebra (-1,-1) over Q(sqrt(2)). Its norm is a sum of four squares,
gap> # hence anisotropic under a real embedding. The commutant is division.
gap> units := [ IdentityMat( 8 ), I8, J8, I8*J8 ];;
gap> Assert( 0, RankMat( List( Concatenation( units,
>     List( units, u -> Z8*u ) ), Flat ) ) = 8 );
gap> mat := m -> CategoryOfRowsMorphism( V, HomalgMatrix( m, 8, 8, k ), V );;
gap> M := CreatePreSheafByValues( C, [ V, V ],
>     [ IdentityMorphism( V ), mat( I8 + Z8 ), mat( J8 ) ] );;
gap> N := CreatePreSheafByValues( C, [ W, W ],
>     [ IdentityMorphism( W ), ZeroMorphism( W, W ), ZeroMorphism( W, W ) ] );;
gap> obj := DirectSum( C, [ M, N ] );;
gap> Assert( 0, ForAll( [ M, N, obj ], IsWellDefined ) );
gap> Assert( 0, List( [ M, N, obj ], Y -> Length( BasisOfExternalHom( C, Y, Y ) ) ) = [ 8, 1, 9 ] );
gap> for op in [ "IsLocalEndomorphismRing", "IsIndecomposableObject",
>             "PrimitiveIdempotentsOfIdentity", "IsPrimitiveIdempotentMorphism",
>             "KrullSchmidtDecompositionOfObject" ] do
>     Assert( 0, not CanCompute( C, op ) );
>     Assert( 0, CanCompute( C, Concatenation( op, "OrFail" ) ) );
> od;
gap> component := SimpleComponentsOfEndomorphismAlgebra( M )[1];;
gap> sig := SignatureOfRegularTraceForm( component );;
gap> indexM := SchurIndexOfSimpleComponent( component );;
gap> Print( [ sig, indexM ], "\n" );
[ [ 2, 6 ], 2 ]
gap> Assert( 0, sig = [ 2, 6 ] and indexM = 2 );
gap> Assert( 0, IsLocalEndomorphismRingOrFail( C, M ) = true );
gap> Assert( 0, IsIndecomposableObjectOrFail( C, M ) = true );
gap> Assert( 0, IsPrimitiveIdempotentMorphismOrFail( C, IdentityMorphism( C, M ) ) = true );
gap> dec := KrullSchmidtDecompositionOfObjectOrFail( C, obj );;
gap> Assert( 0, dec <> fail );
gap> inc := dec[1];;
gap> pr := dec[2];;
gap> summands := List( inc, Source );;
gap> Assert( 0, Length( inc ) = 2 and Length( pr ) = 2 );
gap> Assert( 0, ForAll( summands, x -> IsIndecomposableObjectOrFail( C, x ) = true ) );
gap> # Restrict the original projections and compare both composites.
gap> original := [ M, N ];;
gap> verify := function( i )
>     local j, f, g;
>     j := Position( [ 8, 1 ], DimensionOfExternalHom( C, summands[i], summands[i] ) );
>     f := PreCompose( C, inc[i], ProjectionInFactorOfDirectSum( C, original, j ) );
>     g := PreCompose( C, InjectionOfCofactorOfDirectSum( C, original, j ), pr[i] );
>     return IsCongruentForMorphisms( C, PreCompose( C, f, g ), IdentityMorphism( C, summands[i] ) )
>        and IsCongruentForMorphisms( C, PreCompose( C, g, f ), IdentityMorphism( C, original[j] ) );
> end;;
gap> Assert( 0, ForAll( [ 1, 2 ], verify ) );
gap> Assert( 0, ForAll( [ 1, 2 ], i -> IsCongruentForMorphisms( C,
>     PreCompose( C, inc[i], pr[i] ), IdentityMorphism( C, summands[i] ) ) ) );
gap> Assert( 0, ForAll( [ 1, 2 ], i -> IsZeroForMorphisms( C, PreCompose( C, inc[i], pr[3-i] ) ) ) );
gap> es := ListN( pr, inc, { p, i } -> PreCompose( C, p, i ) );;
gap> Assert( 0, IsCongruentForMorphisms( C, es[1] + es[2], IdentityMorphism( C, obj ) ) );
gap> Assert( 0, IsCompleteFamilyOfPrimitiveOrthogonalIdempotentsOrFail( C, obj, es ) = true );
gap> Print( SortedList( List( summands, x -> DimensionOfExternalHom( C, x, x ) ) ), "\n" );
[ 1, 8 ]

gap> # No real place of Q(sqrt(-7)) can certify this quaternion algebra.
gap> Zneg := KroneckerProduct( [ [0,1], [-7,0] ], id4 );;
gap> Mneg := CreatePreSheafByValues( C, [ V, V ],
>     [ IdentityMorphism( V ), mat( I8 + Zneg ), mat( J8 ) ] );;
gap> cneg := SimpleComponentsOfEndomorphismAlgebra( Mneg )[1];;
gap> [ SignatureOfRegularTraceForm( cneg ), SchurIndexOfSimpleComponent( cneg ) ];
[ [ 4, 4 ], fail ]
gap> [ IsLocalEndomorphismRingOrFail( C, Mneg ), IsIndecomposableObjectOrFail( C, Mneg ) ];
[ fail, fail ]
gap> unknown := DirectSum( C, [ Mneg, N ] );;
gap> PrimitiveIdempotentsOfIdentityOrFail( C, unknown );
fail
gap> KrullSchmidtDecompositionOfObjectOrFail( C, unknown );
fail
gap> Assert( 0, not HasIsLocalEndomorphismRing( Mneg ) and not HasIsIndecomposableObject( Mneg ) );
gap> Assert( 0, not HasPrimitiveIdempotentsOfIdentity( unknown ) and not HasKrullSchmidtDecompositionOfObject( unknown ) );
gap> STOP_TEST( "RationalKSPartial" );
