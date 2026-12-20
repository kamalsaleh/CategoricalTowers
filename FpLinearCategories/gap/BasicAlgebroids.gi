# SPDX-License-Identifier: GPL-2.0-or-later

# A noncommutative simple rational algebra of dimension four is a quaternion
# algebra. Two successive nonzero commutators x = [u,v], y = [x,w] have
# trace zero and anticommute. Their squares give the Hilbert symbol (a,b).
BindGlobal( "FP_LINEAR_IS_RATIONAL_QUATERNION_DIVISION_ALGEBRA",
  function ( Q, unit )
    local basis, commutator, x, y, scalar, a, b, p, m, n, sign;

    basis := Basis( Q );
    commutator := u -> List( basis, v -> u*v - v*u );
    x := First( Concatenation( List( basis, commutator ) ), z -> not IsZero( z ) );
    y := First( commutator( x ), z -> not IsZero( z ) );
    scalar := Basis( Subspace( Q, [ unit ] ) );
    a := Coefficients( scalar, x*x )[1];
    b := Coefficients( scalar, y*y )[1];
    if a = 0 or b = 0 then
        return false;
    fi;

    # Clear denominators modulo squares. By Hilbert reciprocity the only
    # ramified place cannot be 2, so the real and odd places suffice.
    a := NumeratorRat( a ) * DenominatorRat( a );
    b := NumeratorRat( b ) * DenominatorRat( b );
    if a < 0 and b < 0 then
        return true;
    fi;
    for p in Filtered( Set( FactorsInt( AbsInt( a*b ) ) ), p -> p > 2 ) do
        m := PValuation( a, p );
        n := PValuation( b, p );
        sign := (-1)^((p-1)/2*m*n) * Jacobi( a/p^m, p )^n * Jacobi( b/p^n, p )^m;
        if sign = -1 then
            return true;
        fi;
    od;
    return false;
end );

# The regular representation of End(X) is faithful. Its semisimple
# quotient must be a division ring, which may be a proper extension of k.
BindGlobal( "FP_LINEAR_IS_LOCAL_MATRIX_ALGEBRA",
  function ( matrices, F )
    local E, J, Q, m, K, answer;

    if Length( matrices ) = 1 then
        return true;
    elif IsIdenticalObj( F, Rationals ) and FP_LINEAR_HAVE_HECKE() then
        answer := FP_LINEAR_HECKE_REQUEST( "local", matrices );
        if not answer in [ "0", "1" ] then
            Error( "invalid locality result from Hecke" );
        fi;
        return answer = "1";
    fi;

    E := AlgebraWithOne( F, matrices, "basis" );
    J := RadicalOfAlgebra( E );
    if Dimension( E ) - Dimension( J ) = 1 then
        return true;
    fi;
    Q := ImagesSource( NaturalHomomorphismByIdeal( E, J ) );
    if not IsSimpleAlgebra( Q ) then
        return false;
    elif IsCommutative( Q ) then
        return true;
    elif IsFinite( F ) then
        # Every finite division ring is commutative.
        return false;
    elif Dimension( Q ) = 4 then
        return FP_LINEAR_IS_RATIONAL_QUATERNION_DIVISION_ALGEBRA( Q, One( Q ) );
    fi;

    # A singular element outside the radical certifies non-locality.
    for m in Concatenation( matrices, [ Sum( matrices ) ] ) do
        if RankMat( m ) < Length( matrices ) and not m in J then
            return false;
        fi;
    od;
    if IsIdenticalObj( F, Rationals ) and Dimension( Q ) mod 4 = 0 then
        K := Centre( Q );
        if Dimension( Q ) = 4 * Dimension( K ) and
           FP_LINEAR_REAL_QUATERNION_RAMIFICATION( rec( algebra := Q, center := K, degree := 2 ) ) then
            return true;
        fi;
    fi;
    return fail;
end );

# A primary decomposition of a multiplication matrix gives an idempotent
# in the algebra itself via Bezout, even in the presence of a radical.
BindGlobal( "FP_LINEAR_PRIMARY_PROJECTOR",
  function ( F, m )
    local factors, a, b;

    factors := Collected( Factors( PolynomialRing( F ), MinimalPolynomial( F, m ) ) );
    if Length( factors ) = 1 then
        return fail;
    fi;
    a := factors[1][1]^factors[1][2];
    b := Product( factors{[ 2 .. Length( factors ) ]}, pair -> pair[1]^pair[2] );
    return Value( a * GcdRepresentation( a, b )[1], m );
end );

# Success proves nonlocality. Failure only rules out these candidates.
BindGlobal( "FP_LINEAR_BASIS_PROJECTOR",
  function ( F, matrices )
    local m, p;

    for m in matrices do
        if not IsZero( m ) and not IsOne( m ) and m*m = m then
            return m;
        fi;
    od;
    for m in matrices do
        p := FP_LINEAR_PRIMARY_PROJECTOR( F, m );
        if p <> fail then
            return p;
        fi;
    od;
    return fail;
end );

# Search rational combinations by support size plus coefficient height.
# Ignore scalar shifts, common factors and the overall sign. Every
# nontrivial idempotent still occurs up to a nonzero affine change.
BindGlobal( "FP_LINEAR_SPARSE_PROJECTOR",
  function ( matrices, first, last )
    local basis, weight, count, height, values, support, coeffs, p;

    basis := Filtered( matrices, m -> not IsOne( m ) );
    weight := first;
    while weight <= last do
        for count in [ 2 .. Minimum( Length( basis ), weight - 1 ) ] do
            height := weight - count;
            values := Concatenation( [ 1 .. height ], [ -height .. -1 ] );
            for support in IteratorOfCombinations( [ 1 .. Length( basis ) ], count ) do
                for coeffs in IteratorOfCartesianProduct( ListWithIdenticalEntries( count, values ) ) do
                    if coeffs[1] > 0 and Maximum( List( coeffs, AbsInt ) ) = height and Gcd( coeffs ) = 1 then
                        p := FP_LINEAR_PRIMARY_PROJECTOR( Rationals,
                            Sum( ListN( coeffs, basis{support}, { c, m } -> c*m ) ) );
                        if p <> fail then
                            return p;
                        fi;
                    fi;
                od;
            od;
        od;
        weight := weight + 1;
    od;
    return fail;
end );

BindGlobal( "FP_LINEAR_SMALL_PROJECTOR",
  function ( F, matrices )
    local pair, p;

    if IsIdenticalObj( F, Rationals ) then
        return FP_LINEAR_SPARSE_PROJECTOR( matrices, 3, 4 );
    fi;
    for pair in IteratorOfCombinations( [ 1 .. Length( matrices ) ], 2 ) do
        p := FP_LINEAR_PRIMARY_PROJECTOR( F, matrices[pair[1]] + matrices[pair[2]] );
        if p <> fail then
            return p;
        fi;
    od;
    return fail;
end );

BindGlobal( "FP_LINEAR_LOCALITY_WITH_WITNESSES",
  function ( matrices, F )
    local test;

    if IsEmpty( matrices ) then
        return false;
    fi;
    test := FP_LINEAR_IS_LOCAL_MATRIX_ALGEBRA( matrices, F );
    if test = fail and ( FP_LINEAR_BASIS_PROJECTOR( F, matrices ) <> fail or
                          FP_LINEAR_SMALL_PROJECTOR( F, matrices ) <> fail ) then
        return false;
    fi;
    return test;
end );

BindGlobal( "FP_LINEAR_ENDOMORPHISM_FIELD",
  function ( A )
    local k;

    k := CommutativeSemiringOfLinearCategory( A );
    if not IsHomalgInternalRingRep( k ) or not IsFieldForHomalg( k ) or
       not ( IsFinite( k!.ring ) or IsIdenticalObj( k!.ring, Rationals ) ) then
        Error( "endomorphism computations require an internal finite field or the rationals" );
    fi;
    return k!.ring;
end );

BindGlobal( "FP_LINEAR_RIGHT_MULTIPLICATION_MATRICES",
  function ( A, basis )
    return List( basis, b -> List( basis, c ->
        CoefficientsOfMorphism( A, PreCompose( A, c, b ) ) ) );
end );

InstallMethod( IsBasicAlgebroid,
        [ IsFpAlgebroidFromDataTables ],
  function ( A )
    local F, bases, indices, i, j, f, g, h, test, undecided;

    if IsSplitBasicAlgebroid( A ) then
        return true;
    fi;
    bases := BasesElements( A );
    indices := [ 1 .. Length( bases ) ];
    if ForAny( indices, i -> IsEmpty( bases[i][i] ) ) then
        return false;
    fi;

    # In a local endomorphism algebra of dimension d the nonunits form
    # an ideal and their d-th powers vanish. Thus a non-nilpotent composite
    # rules out basicness. Conversely, for isomorphic vertices the identity
    # is a linear combination of these composites, so at least one must
    # be a unit if the endomorphism algebra is local.
    for i in indices do
        for j in [ i+1 .. Length( bases ) ] do
            for f in bases[i][j] do
                for g in bases[j][i] do
                    h := PreCompose( A, f, g );
                    if not IsZeroForMorphisms( A, h ) and
                       not IsZeroForMorphisms( A, PreComposeList( A,
                           ListWithIdenticalEntries( Length( bases[i][i] ), h ) ) ) then
                        return false;
                    fi;
                od;
            od;
        od;
    od;

    F := FP_LINEAR_ENDOMORPHISM_FIELD( A );
    undecided := false;
    for i in indices do
        if Length( bases[i][i] ) > 1 then
            test := FP_LINEAR_LOCALITY_WITH_WITNESSES( FP_LINEAR_RIGHT_MULTIPLICATION_MATRICES( A, bases[i][i] ), F );
            if test = false then
                return false;
            elif test = fail then
                undecided := true;
            fi;
        fi;
    od;
    if undecided then
        Error( "cannot decide whether a noncommutative simple rational factor is a division algebra" );
    fi;
    return true;
end );

# In a table algebroid the Hom structure already acts on coefficient
# rows in the external Hom basis. Its image is e Hom(X,Y) f.
BindGlobal( "FP_LINEAR_TABLE_ACTION",
  function ( A, e, f )
    return EntriesOfHomalgMatrixAsListList( UnderlyingMatrix(
        HomomorphismStructureOnMorphisms( A, e, f ) ) );
end );

# Take a basis of the image of the projection u -> e u f.
BindGlobal( "FP_LINEAR_TABLE_CORNER_BASIS",
  function ( A, e, f )
    local X, Y;
    X := Source( e );
    Y := Source( f );
    if IsEmpty( BasisOfExternalHom( A, X, Y ) ) then
        return [];
    fi;
    return List( BaseMat( FP_LINEAR_TABLE_ACTION( A, e, f ) ),
        row -> MorphismConstructor( A, X, row, Y ) );
end );

# Work inside e End(X) e. The regular action on this corner is faithful,
# and evaluating a projector at the corner unit recovers its coordinates.
BindGlobal( "FP_LINEAR_CORNER_REPRESENTATION",
  function ( A, e, basis, coordinates, combine )
    local rows, corner, matrices, unit, pivots, inverse, restrict;

    if IsFpAlgebroidFromDataTables( A ) then
        unit := IdentityMorphism( A, Source( e ) );
        rows := BaseMat( FP_LINEAR_TABLE_ACTION( A, e, e ) );
    else
        rows := BaseMat( List( basis, b -> coordinates( PreCompose( A, PreCompose( A, e, b ), e ) ) ) );
    fi;
    if IsEmpty( rows ) then
        return rec( rows := [], matrices := [] );
    fi;
    # Restrict to independent columns once instead of solving a linear
    # system for every product. BaseMat gives distinct leading positions.
    pivots := List( rows, r -> PositionProperty( r, x -> not IsZero( x ) ) );
    inverse := List( rows, r -> r{pivots} )^-1;
    corner := List( rows, combine );
    if IsFpAlgebroidFromDataTables( A ) then
        restrict := function ( b )
            local action;
            action := FP_LINEAR_TABLE_ACTION( A, unit, b );
            return rows * List( action, r -> r{pivots} ) * inverse;
        end;
        matrices := List( corner, restrict );
    else
        matrices := List( corner, b -> List( corner, c ->
            coordinates( PreCompose( A, c, b ) ){pivots} * inverse ) );
    fi;
    return rec( rows := rows, matrices := matrices );
end );

# For a primitive e, evaluate the radical of the regular representation
# at the corner unit e to recover a basis in the original endomorphism space.
InstallMethod( FP_LINEAR_SPLIT_CORNER_RADICAL_OR_FAIL,
        [ IsMorphismInFpAlgebroidFromDataTables ],
  function ( e )
    local A, k, X, basis, combine, corner, E, J, unit;

    A := CapCategory( e );
    k := CommutativeSemiringOfLinearCategory( A );
    X := Source( e );
    basis := BasisOfExternalHom( A, X, X );
    combine := row -> LinearCombinationOfMorphisms( A, X, row, basis, X );
    corner := FP_LINEAR_CORNER_REPRESENTATION( A, e, basis, CoefficientsList, combine );
    if Length( corner.rows ) = 1 then
        return [];
    fi;
    E := AlgebraWithOne( k!.ring, corner.matrices, "basis" );
    J := RadicalOfAlgebra( E );
    if Dimension( E ) - Dimension( J ) <> 1 then
        return fail;
    fi;
    unit := SolutionMat( corner.rows, CoefficientsList( e ) );
    return List( Basis( J ), m -> combine( unit * m * corner.rows ) );
end );

# These constructors need a certified family for each particular
# vertex, even when the category has no total decomposition algorithm.
BindGlobal( "FP_LINEAR_VERTEX_PROJECTORS", function ( X )
    local es;
    es := PrimitiveIdempotentsOfIdentityOrFail( X );
    if es = fail then
        Error( "could not certify a complete family of primitive vertex projectors" );
    fi;
    return es;
end );

# Every simple factor occurs in at least one vertex corner. Passing to
# primitive corners removes the matrix multiplicities and retains precisely
# the residue division algebras. Repeated summands do not affect this test.
InstallMethod( IsSplitAlgebroid,
        [ IsFpAlgebroidFromDataTables ],
  function ( A )
    local k, split_vertex;

    k := CommutativeSemiringOfLinearCategory( A );
    if not IsFieldForHomalg( k ) then
        Error( "the coefficient ring must be a field" );
    fi;
    if HasIsBasicAlgebroid( A ) and IsBasicAlgebroid( A ) then
        return IsSplitBasicAlgebroid( A );
    fi;
    if not IsHomalgInternalRingRep( k ) or
       not ( IsFinite( k!.ring ) or IsIdenticalObj( k!.ring, Rationals ) ) then
        if IsSplitBasicAlgebroid( A ) then
            return true;
        fi;
        Error( "testing nonbasic algebroids requires an internal finite field or the rationals" );
    fi;

    split_vertex := function ( X )
        if DimensionOfExternalHom( A, X, X ) <= 1 then
            return true;
        fi;
        return ForAll( FP_LINEAR_VERTEX_PROJECTORS( X ),
            e -> FP_LINEAR_SPLIT_CORNER_RADICAL_OR_FAIL( e ) <> fail );
    end;
    return ForAll( SetOfObjects( A ), split_vertex );
end );
