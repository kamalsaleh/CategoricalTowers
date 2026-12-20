# SPDX-License-Identifier: GPL-2.0-or-later

BindGlobal( "QUOTIENT_BY_RADICAL_POWER", function( C, n )
    local denominator, contains, representatives, Q;

    if n < 1 then
        Error( "the radical exponent must be positive" );
    fi;
    if not CanCompute( C, "BasisOfComplementOfSubspaceOfExternalHom" ) or not CanCompute( C, "BasisOfExternalHom" )
        or not CanCompute( C, "CoefficientsOfMorphismModuloSubspace" ) then
        Error( "expected a Hom-finite category with rational or finite field coordinates" );
    fi;
    if n = 1 then
        if not CanCompute( C, "BasisOfRadicalOfExternalHom" ) or not CanCompute( C, "IsInRadical" ) then
            Error( "a basis of the categorical radical is required" );
        fi;
        contains := f -> IsInRadical( C, f );
        denominator := { x, y } -> BasisOfRadicalOfExternalHom( C, x, y );
    else
        if not CanCompute( C, "BasisOfRadicalPowerOfExternalHom" ) or not CanCompute( C, "IsInRadicalPower" ) then
            Error( "bases of radical powers are required" );
        fi;
        contains := f -> IsInRadicalPower( C, f, n );
        denominator := { x, y } -> BasisOfRadicalPowerOfExternalHom( C, x, y, n );
    fi;

    representatives := function( x, y, J )
        local basis;

        basis := BasisOfExternalHom( C, x, y );
        if IsEqualForObjects( C, x, y ) and not IsEmpty( basis ) then
            basis := Concatenation( [ IdentityMorphism( C, x ) ], basis );
        fi;
        return BasisOfComplementOfSubspaceOfExternalHom( C, x, y, J, basis );
    end;

    Q := QuotientCategory( rec(
        name := Concatenation( Name( C ), " modulo radical power ", String( n ) ),
        underlying_category := C,
        extra_properties := [ "IsHomFiniteLinearCategory" ],
        nr_arguments_of_congruence_func := 1,
        congruence_func := contains ) : FinalizeCategory := false );

    AddBasisOfExternalHom( Q, function( cat, a, b )
        local x, y;
        x := UnderlyingCell( a );
        y := UnderlyingCell( b );
        return List( representatives( x, y, denominator( x, y ) ),
            f -> MorphismConstructor( cat, a, f, b ) );
    end );
    AddCoefficientsOfMorphism( Q, function( cat, f )
        local g, x, y, J;
        g := UnderlyingCell( f );
        x := Source( g );
        y := Range( g );
        J := denominator( x, y );
        return CoefficientsOfMorphismModuloSubspace( C, g, J, representatives( x, y, J ) );
    end );
    if n = 1 then
        AddBasisOfRadicalOfExternalHom( Q, { cat, a, b } -> [ ] );
    fi;
    Finalize( Q );
    return Q;
end );

InstallMethod( SemisimpleQuotient, [ IsCapCategory ],
    C -> QUOTIENT_BY_RADICAL_POWER( C, 1 ) );

InstallMethodWithCache( RadicalPowerQuotient, [ IsCapCategory, IsInt ],
  function( C, n )
    if n = 1 then
        return SemisimpleQuotient( C );
    fi;
    return QUOTIENT_BY_RADICAL_POWER( C, n );
end );

BindGlobal( "PROJECTION_TO_RADICAL_QUOTIENT", function( C, Q )
    local F;

    F := CapFunctor( "Projection to a radical quotient", C, Q );
    AddObjectFunction( F, x -> ObjectConstructor( Q, x ) );
    AddMorphismFunction( F, { a, f, b } -> MorphismConstructor( Q, a, f, b ) );
    return F;
end );

InstallMethod( ProjectionOntoSemisimpleQuotient, [ IsCapCategory ],
    C -> PROJECTION_TO_RADICAL_QUOTIENT( C, SemisimpleQuotient( C ) ) );

InstallMethodWithCache( ProjectionOntoRadicalPowerQuotient, [ IsCapCategory, IsInt ],
  function( C, n )
    if n = 1 then
        return ProjectionOntoSemisimpleQuotient( C );
    fi;
    return PROJECTION_TO_RADICAL_QUOTIENT( C, RadicalPowerQuotient( C, n ) );
end );

# Keep the homogeneous lifts and the inverse change of basis together.
BindGlobal( "RADICAL_GRADED_HOM_DATA", function( G, a, b )
    local cache, hit, C, layers, basis, degrees, data;

    cache := GET_METHOD_CACHE( G, "RadicalGradedHomData", 2 );
    hit := CacheValue( cache, [ a, b ] );
    if not IsEmpty( hit ) then
        return hit[1];
    fi;
    C := AmbientCategory( G );
    layers := RadicalLayersOfExternalHom( C, ObjectDatum( a ), ObjectDatum( b ) );
    basis := Concatenation( layers );
    degrees := Concatenation( List( [ 1 .. Length( layers ) ],
        i -> ListWithIdenticalEntries( Length( layers[i] ), i - 1 ) ) );
    data := rec( lifts := basis, degrees := degrees,
        convert := CAP_INTERNAL_RADICAL_BASIS_CONVERTER( C, basis ) );
    SetCacheValue( cache, [ a, b ], data );
    return data;
end );

InstallMethod( DegreesOfGradedHomBasis, [ IsRadicalGradedObject, IsRadicalGradedObject ],
  function( a, b )
    if not IsIdenticalObj( CapCategory( a ), CapCategory( b ) ) then
        Error( "the objects must belong to the same graded category" );
    fi;
    return ShallowCopy( RADICAL_GRADED_HOM_DATA( CapCategory( a ), a, b ).degrees );
end );

BindGlobal( "RADICAL_GRADED_COMPONENT", function( hom, f, degree )
    local row;

    row := hom.convert( f );
    return List( [ 1 .. Length( row ) ], function( i )
        if hom.degrees[i] = degree then
            return row[i];
        fi;
        return Zero( row[i] );
    end );
end );

BindGlobal( "RADICAL_GRADED_COMPOSE", function( G, f, g )
    local C, a, b, c, left, right, hom, x, y, result, i, j, degree, product;

    C := AmbientCategory( G );
    a := Source( f );
    b := Range( f );
    c := Range( g );
    left := RADICAL_GRADED_HOM_DATA( G, a, b );
    right := RADICAL_GRADED_HOM_DATA( G, b, c );
    hom := RADICAL_GRADED_HOM_DATA( G, a, c );
    x := MorphismDatum( f );
    y := MorphismDatum( g );
    result := ListWithIdenticalEntries( Length( hom.lifts ), Zero( CommutativeSemiringOfLinearCategory( G ) ) );
    for i in PositionsProperty( x, r -> not IsZero( r ) ) do
        for j in PositionsProperty( y, r -> not IsZero( r ) ) do
            degree := left.degrees[i] + right.degrees[j];
            if degree in hom.degrees then
                product := PreCompose( C, left.lifts[i], right.lifts[j] );
                result := result + ( x[i] * y[j] ) * RADICAL_GRADED_COMPONENT( hom, product, degree );
            fi;
        od;
    od;
    return MorphismConstructor( G, a, result, c );
end );

InstallMethod( AssociatedGradedCategory, [ IsCapCategory ],
  function( C )
    local G, k, field, wrap, degree_zero, power;

    field := CAP_INTERNAL_RADICAL_FIELD( C );
    if field = fail or not ForAll( [ "RadicalLayersOfExternalHom", "CoefficientsOfMorphism",
        "PreCompose", "IdentityMorphism", "IsEqualForObjects" ], op -> CanCompute( C, op ) ) then
        Error( "expected computable radical layers over the rationals or a GAP finite field" );
    fi;
    k := CommutativeSemiringOfLinearCategory( C );
    G := CreateCapCategoryWithDataTypes( Concatenation( "Associated graded category of ", Name( C ) ),
        IsRadicalGradedCategory, IsRadicalGradedObject, IsRadicalGradedMorphism, IsCapCategoryTwoCell,
        CapJitDataTypeOfObjectOfCategory( C ), CapJitDataTypeOfListOf( CapJitDataTypeOfElementOfRing( k ) ), fail );
    SetAmbientCategory( G, C );
    SetIsHomFiniteLinearCategory( G, true );
    SetCommutativeSemiringOfLinearCategory( G, k );
    AddObjectConstructor( G, { cat, x } ->
        CreateCapCategoryObjectWithAttributes( cat, RadicalGradedObjectDatum, x ) );
    AddObjectDatum( G, { cat, x } -> RadicalGradedObjectDatum( x ) );
    AddMorphismConstructor( G, { cat, a, row, b } ->
        CreateCapCategoryMorphismWithAttributes( cat, a, b, RadicalGradedCoordinates, row ) );
    AddMorphismDatum( G, { cat, f } -> RadicalGradedCoordinates( f ) );
    AddIsEqualForObjects( G, { cat, a, b } -> IsEqualForObjects( C, ObjectDatum( a ), ObjectDatum( b ) ) );
    AddIsEqualForMorphisms( G, { cat, f, g } -> MorphismDatum( f ) = MorphismDatum( g ) );
    AddIsCongruentForMorphisms( G, { cat, f, g } -> MorphismDatum( f ) = MorphismDatum( g ) );
    if CanCompute( C, "IsWellDefinedForObjects" ) then
        AddIsWellDefinedForObjects( G, { cat, a } -> IsWellDefinedForObjects( C, ObjectDatum( a ) ) );
    fi;
    AddIsWellDefinedForMorphisms( G, { cat, f } ->
        Length( MorphismDatum( f ) ) = Length( DegreesOfGradedHomBasis( Source( f ), Range( f ) ) )
        and ForAll( MorphismDatum( f ), r -> r in field ) );

    wrap := x -> ObjectConstructor( G, x );
    degree_zero := { a, f, b } -> MorphismConstructor( G, a,
        RADICAL_GRADED_COMPONENT( RADICAL_GRADED_HOM_DATA( G, a, b ), f, 0 ), b );
    AddIdentityMorphism( G, { cat, a } -> degree_zero( a, IdentityMorphism( C, ObjectDatum( a ) ), a ) );
    AddPreCompose( G, RADICAL_GRADED_COMPOSE );
    AddZeroMorphism( G, { cat, a, b } -> MorphismConstructor( cat, a,
        ListWithIdenticalEntries( Length( DegreesOfGradedHomBasis( a, b ) ), Zero( k ) ), b ) );
    AddAdditionForMorphisms( G, { cat, f, g } -> MorphismConstructor( cat, Source( f ),
        MorphismDatum( f ) + MorphismDatum( g ), Range( f ) ) );
    AddAdditiveInverseForMorphisms( G, { cat, f } -> MorphismConstructor( cat, Source( f ),
        -MorphismDatum( f ), Range( f ) ) );
    AddMultiplyWithElementOfCommutativeSemiringForMorphisms( G, { cat, r, f } ->
        MorphismConstructor( cat, Source( f ), List( MorphismDatum( f ), x -> r * x ), Range( f ) ) );
    AddCoefficientsOfMorphism( G, { cat, f } -> MorphismDatum( f ) );
    AddBasisOfExternalHom( G, function( cat, a, b )
        local d;
        d := Length( DegreesOfGradedHomBasis( a, b ) );
        if d = 0 then
            return [ ];
        fi;
        return List( IdentityMat( d, field ), row -> MorphismConstructor( cat, a, row, b ) );
    end );

    # The positive part is nilpotent with semisimple quotient. Its n-th
    # power is precisely the sum of all homogeneous pieces of degree >= n.
    power := { cat, a, b, n } -> BasisOfExternalHom( cat, a, b ){
        PositionsProperty( DegreesOfGradedHomBasis( a, b ), i -> i >= n ) };
    AddBasisOfRadicalOfExternalHom( G, { cat, a, b } -> power( cat, a, b, 1 ) );
    AddBasisOfRadicalPowerOfExternalHom( G, power );
    AddBasisOfRadicalLayerOfExternalHom( G, { cat, a, b, n } -> BasisOfExternalHom( cat, a, b ){
        Positions( DegreesOfGradedHomBasis( a, b ), n ) } );

    if HasIsObjectFiniteCategory( C ) and IsObjectFiniteCategory( C ) then
        SetIsObjectFiniteCategory( G, true );
    fi;
    if CanCompute( C, "SetOfObjectsOfCategory" ) then
        AddSetOfObjectsOfCategory( G, cat -> List( SetOfObjectsOfCategory( C ), wrap ) );
    fi;
    if CanCompute( C, "AdditiveGenerators" ) then
        AddAdditiveGenerators( G, cat -> List( AdditiveGenerators( C ), wrap ) );
    fi;
    if HasIsAdditiveCategory( C ) and IsAdditiveCategory( C ) then
        SetIsAdditiveCategory( G, true );
        if CanCompute( C, "ZeroObject" ) then
            AddZeroObject( G, cat -> wrap( ZeroObject( C ) ) );
        fi;
        if CanCompute( C, "DirectSum" ) then
            AddDirectSum( G, { cat, objects } -> wrap( DirectSum( C, List( objects, ObjectDatum ) ) ) );
        fi;
        if CanCompute( C, "InjectionOfCofactorOfDirectSumWithGivenDirectSum" ) then
            AddInjectionOfCofactorOfDirectSumWithGivenDirectSum( G, { cat, objects, i, sum } ->
                degree_zero( objects[i], InjectionOfCofactorOfDirectSumWithGivenDirectSum(
                    C, List( objects, ObjectDatum ), i, ObjectDatum( sum ) ), sum ) );
        fi;
        if CanCompute( C, "ProjectionInFactorOfDirectSumWithGivenDirectSum" ) then
            AddProjectionInFactorOfDirectSumWithGivenDirectSum( G, { cat, objects, i, sum } ->
                degree_zero( sum, ProjectionInFactorOfDirectSumWithGivenDirectSum(
                    C, List( objects, ObjectDatum ), i, ObjectDatum( sum ) ), objects[i] ) );
        fi;
    fi;
    Finalize( G );
    return G;
end );

InstallMethod( SetOfObjects, [ IsRadicalGradedCategory ],
    G -> SetOfObjectsOfCategory( G ) );
