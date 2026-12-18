# SPDX-License-Identifier: GPL-2.0-or-later

# A noncommutative simple rational algebra of dimension four is a quaternion
# algebra. Two successive nonzero commutators x = [u,v], y = [x,w] have
# trace zero and anticommute. Their squares give the Hilbert symbol (a,b).
BindGlobal( "FP_LINEAR_IS_RATIONAL_QUATERNION_DIVISION_ALGEBRA",
  function ( Q )
    local basis, commutator, x, y, scalar, a, b, p, m, n, sign;

    basis := Basis( Q );
    commutator := u -> List( basis, v -> u*v - v*u );
    x := First( Concatenation( List( basis, commutator ) ), z -> not IsZero( z ) );
    y := First( commutator( x ), z -> not IsZero( z ) );
    scalar := Basis( Subspace( Q, [ One( Q ) ] ) );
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
    local E, J, Q, m;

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
        return FP_LINEAR_IS_RATIONAL_QUATERNION_DIVISION_ALGEBRA( Q );
    fi;

    # A singular element outside the radical certifies non-locality.
    for m in matrices do
        if RankMat( m ) < Length( matrices ) and not m in J then
            return false;
        fi;
    od;
    return fail;
end );

BindGlobal( "FP_LINEAR_HAS_LOCAL_ENDOMORPHISM_ALGEBRA",
  function ( A, basis, F )
    local matrices;

    matrices := List( basis, f -> List( basis, g -> CoefficientsList( PreCompose( A, g, f ) ) ) );
    return FP_LINEAR_IS_LOCAL_MATRIX_ALGEBRA( matrices, F );
end );

InstallMethod( IsBasicAlgebroid,
        [ IsFpAlgebroidFromDataTables ],
  function ( A )
    local k, F, bases, indices, i, j, f, g, h, test, undecided;

    if IsSplitBasicAlgebroid( A ) then
        return true;
    fi;
    k := CommutativeSemiringOfLinearCategory( A );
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

    if not IsHomalgInternalRingRep( k ) or not ( IsFinite( k!.ring ) or IsIdenticalObj( k!.ring, Rationals ) ) then
        Error( "testing nonsplit endomorphism algebras requires an internal finite field or the rationals" );
    fi;
    F := k!.ring;
    undecided := false;
    for i in indices do
        if Length( bases[i][i] ) > 1 then
            test := FP_LINEAR_HAS_LOCAL_ENDOMORPHISM_ALGEBRA( A, bases[i][i], F );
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

# Work inside e End(X) e. The regular action on this corner is faithful,
# and evaluating a projector at the corner unit recovers its coordinates.
BindGlobal( "FP_LINEAR_CORNER_REPRESENTATION",
  function ( A, e, basis, coordinates, combine )
    local rows, corner, matrices;

    rows := BaseMat( List( basis, b -> coordinates( PreCompose( A, PreCompose( A, e, b ), e ) ) ) );
    corner := List( rows, combine );
    matrices := List( corner, b -> List( corner, c ->
        SolutionMat( rows, coordinates( PreCompose( A, c, b ) ) ) ) );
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
        if Length( BasisOfExternalHom( A, X, X ) ) <= 1 then
            return true;
        fi;
        return ForAll( PrimitiveIdempotentsOfObject( X ),
            e -> FP_LINEAR_SPLIT_CORNER_RADICAL_OR_FAIL( e ) <> fail );
    end;
    return ForAll( SetOfObjects( A ), split_vertex );
end );
