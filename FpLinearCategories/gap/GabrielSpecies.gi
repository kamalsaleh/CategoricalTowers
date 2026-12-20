# SPDX-License-Identifier: GPL-2.0-or-later

# Keep the data on the quiver so that reconstructing a vertex or arrow
# from its index always recovers the same lifts.
BindGlobal( "FP_LINEAR_GABRIEL_SPECIES", function ( C, objects, labels )
    local indices, residues, pairs, spaces, nonzero, S;

    if CAP_INTERNAL_RADICAL_FIELD( C ) = fail or not ForAll(
        [ "BasisOfRadicalLayerOfExternalHom", "BasisOfRadicalOfExternalHom",
          "BasisOfIrreducibleMorphisms", "BasisOfRadicalPowerOfExternalHom", "CoefficientsOfMorphism", "PreCompose" ],
        op -> CanCompute( C, op ) ) then
        Error( "the species requires computable radical layers and coordinates" );
    fi;
    indices := [ 1 .. Length( objects ) ];
    residues := List( objects, x -> BasisOfRadicalLayerOfExternalHom( C, x, x, 0 ) );
    if ForAny( residues, IsEmpty ) then
        Error( "a species vertex must have a nonzero residue algebra" );
    fi;
    pairs := Cartesian( indices, indices );
    spaces := List( pairs, p -> BasisOfIrreducibleMorphisms( C, objects[p[1]], objects[p[2]] ) );
    nonzero := PositionsProperty( spaces, space -> not IsEmpty( space ) );
    S := FP_LINEAR_QUIVER_FROM_EDGES( labels, pairs{nonzero} );
    SetFP_LINEAR_SPECIES_DATA( S, rec( objects := objects, residues := residues,
        spaces := spaces{nonzero} ) );
    return S;
end );

InstallMethod( GabrielSpecies, [ IsCapCategory ],
  function ( C )
    local objects;

    if not CanCompute( C, "CertifiedAdditiveGenerators" ) then
        Error( "certified additive generators are required for the Gabriel species" );
    fi;
    objects := CertifiedAdditiveGenerators( C );
    return FP_LINEAR_GABRIEL_SPECIES( C, objects,
        List( [ 1 .. Length( objects ) ], i -> Concatenation( "X", String( i ) ) ) );
end );

InstallMethod( GabrielSpecies, [ IsFpAlgebroidFromDataTables ],
  function ( A )
    local B;

    if IsSplitBasicAlgebroid( A ) then
        B := A;
    else
        B := BasicAlgebroid( A );
    fi;
    return FP_LINEAR_GABRIEL_SPECIES( B, SetOfObjects( B ), LabelsOfObjects( UnderlyingQuiver( B ) ) );
end );

InstallMethod( SpeciesRepresentative, [ IsFinQuiverObject ],
    v -> FP_LINEAR_SPECIES_DATA( CapCategory( v ) ).objects[ObjectIndex( v )] );

InstallMethod( ResidueBasisLifts, [ IsFinQuiverObject ],
    v -> FP_LINEAR_SPECIES_DATA( CapCategory( v ) ).residues[ObjectIndex( v )] );

InstallMethod( IrreducibleMorphismBasis, [ IsFinQuiverMorphism ],
    a -> FP_LINEAR_SPECIES_DATA( CapCategory( a ) ).spaces[MorphismIndex( a )] );

InstallMethod( ResidueDivisionAlgebraBasis, [ IsFinQuiverObject ],
  function ( v )
    local C, x, lifts, radical, matrices, D;

    if IsBound( FP_LINEAR_SPECIES_DATA( CapCategory( v ) ).model ) then
        return ResidueDivisionAlgebraBasis( SetOfObjects(
            FP_LINEAR_SPECIES_DATA( CapCategory( v ) ).model )[ObjectIndex( v )] );
    fi;
    x := SpeciesRepresentative( v );
    C := CapCategory( x );
    radical := BasisOfRadicalOfExternalHom( C, x, x );
    lifts := ResidueBasisLifts( v );
    matrices := List( lifts, d -> List( lifts, e ->
        CAP_INTERNAL_RADICAL_COORDINATES( C, PreCompose( C, e, d ), lifts, radical,
            "inconsistent residue basis" ) ) );
    D := AlgebraWithOne( CAP_INTERNAL_RADICAL_FIELD( C ), matrices, "basis" );
    return Basis( D, matrices );
end );

InstallMethod( ResidueDivisionAlgebra, [ IsFinQuiverObject ],
    v -> UnderlyingLeftModule( ResidueDivisionAlgebraBasis( v ) ) );

InstallMethod( ArrowValuations, [ IsFinQuiver ],
  function ( S )
    local valuation;

    valuation := function ( a )
        local d, pair;
        d := Length( IrreducibleMorphismBasis( a ) );
        pair := List( [ Source( a ), Range( a ) ], v -> d / Length( ResidueBasisLifts( v ) ) );
        if not ForAll( pair, IsPosInt ) then
            Error( "irreducible space has inconsistent residue dimensions" );
        fi;
        return pair;
    end;
    return List( SetOfMorphisms( S ), valuation );
end );

# Table algebroids disable operation caching. Compute the denominator
# once per action instead of recomputing J^2 for every product.
BindGlobal( "FP_LINEAR_SPECIES_ACTION", function ( a, at_source )
    local x, y, C, basis, lifts, square;

    if IsBound( FP_LINEAR_SPECIES_DATA( CapCategory( a ) ).model ) then
        a := SetOfMorphisms( FP_LINEAR_SPECIES_DATA( CapCategory( a ) ).model )[MorphismIndex( a )];
    fi;
    x := SpeciesRepresentative( Source( a ) );
    y := SpeciesRepresentative( Range( a ) );
    C := CapCategory( x );
    basis := IrreducibleMorphismBasis( a );
    if at_source then
        lifts := ResidueBasisLifts( Source( a ) );
    else
        lifts := ResidueBasisLifts( Range( a ) );
    fi;
    square := BasisOfRadicalPowerOfExternalHom( C, x, y, 2 );
    return CAP_INTERNAL_IRREDUCIBLE_ACTION_MATRICES( C, basis, lifts, at_source,
        f -> CAP_INTERNAL_RADICAL_COORDINATES( C, f, basis, square, "expected a radical morphism" ) );
end );

InstallMethod( SourceActionMatrices, [ IsFinQuiverMorphism ],
    a -> FP_LINEAR_SPECIES_ACTION( a, true ) );

InstallMethod( TargetActionMatrices, [ IsFinQuiverMorphism ],
    a -> FP_LINEAR_SPECIES_ACTION( a, false ) );

InstallMethod( GabrielQuiver, [ IsCapCategory ],
  function ( C )
    local S, arrows;

    S := GabrielSpecies( C );
    if ForAny( SetOfObjects( S ), v -> Length( ResidueBasisLifts( v ) ) <> 1 ) then
        Error( "the ordinary Gabriel quiver requires split residues, use GabrielSpecies instead" );
    fi;
    arrows := Concatenation( List( SetOfMorphisms( S ), a ->
        ListWithIdenticalEntries( Length( IrreducibleMorphismBasis( a ) ),
            [ ObjectIndex( Source( a ) ), ObjectIndex( Range( a ) ) ] ) ) );
    return FP_LINEAR_QUIVER_FROM_EDGES( LabelsOfObjects( S ), arrows );
end );
