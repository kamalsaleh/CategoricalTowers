# SPDX-License-Identifier: GPL-2.0-or-later
k := HomalgFieldOfRationals( );;
A := AlgebroidFromDataTables( k[PathCategory(
    FinQuiver( "q(u,v)[a:u->v,b:u->v,c:u->v]" ) )] );;
Assert( 0, IsAdmissibleAlgebroid( A ) );
C := PreSheaves( A );;
V := 8 / Target( C );;
W := 1 / Target( C );;
# Right multiplication by i and j in the row basis (1,i,j,ij).
ri := [ [0,1,0,0], [-1,0,0,0], [0,0,0,-1], [0,0,1,0] ];;
rj := [ [0,0,1,0], [0,0,0,1], [-1,0,0,0], [0,-1,0,0] ];;
id4 := IdentityMat( 4 );;
I8 := KroneckerProduct( IdentityMat( 2 ), ri );;
J8 := KroneckerProduct( IdentityMat( 2 ), rj );;
Z8 := KroneckerProduct( [ [0,1], [2,0] ], id4 );;
# Conjugation by J8 recovers Z8 and I8 from I8 + Z8.
Assert( 0, I8^2 = -IdentityMat( 8 ) and J8^2 = -IdentityMat( 8 ) );
Assert( 0, I8*J8 = -J8*I8 and Z8^2 = 2*IdentityMat( 8 ) );
Assert( 0, Z8*I8 = I8*Z8 and Z8*J8 = J8*Z8 );
Assert( 0, J8^-1*(I8+Z8)*J8 = Z8-I8 );
# These eight independent right multiplications generate the quaternion
# algebra (-1,-1) over Q(sqrt(2)). Its norm is a sum of four squares,
# hence anisotropic under a real embedding. The commutant is division.
units := [ IdentityMat( 8 ), I8, J8, I8*J8 ];;
Assert( 0, RankMat( List( Concatenation( units,
    List( units, u -> Z8*u ) ), Flat ) ) = 8 );
mat := m -> CategoryOfRowsMorphism( V, HomalgMatrix( m, 8, 8, k ), V );;
M := CreatePreSheafByValues( C, [ V, V ],
    [ IdentityMorphism( V ), mat( I8 + Z8 ), mat( J8 ) ] );;
N := CreatePreSheafByValues( C, [ W, W ],
    [ IdentityMorphism( W ), ZeroMorphism( W, W ), ZeroMorphism( W, W ) ] );;
Zneg := KroneckerProduct( [ [0,1], [-7,0] ], id4 );;
Mneg := CreatePreSheafByValues( C, [ V, V ],
    [ IdentityMorphism( V ), mat( I8 + Zneg ), mat( J8 ) ] );;
