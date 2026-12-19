# SPDX-License-Identifier: GPL-2.0-or-later

BindGlobal( "FC_AR_COVER", function ( C, M )
    if not IsIdenticalObj( C, CapCategory( M ) ) then
        Error( "the object must belong to the supplied presheaf category" );
    fi;
    if not CanCompute( C, "EpimorphismFromProjectiveCoverObject" ) then
        Error( "projective covers required; check IsAdmissibleAlgebroid( A ) before constructing PreSheaves( A )" );
    fi;
    return EpimorphismFromProjectiveCoverObject( C, M );
end );

BindGlobal( "FC_AR_PRESHEAVES", C ->
    IsPreSheafCategoryOfFpEnrichedCategory( C ) and IsFpAlgebroid( Source( C ) ) and
    HasIsAdmissibleAlgebroid( Source( C ) ) and IsAdmissibleAlgebroid( Source( C ) ) and
    HasIsHomFiniteLinearCategory( C ) and IsHomFiniteLinearCategory( C ) and
    ( IsCategoryOfRows( Target( C ) ) or IsMatrixCategory( Target( C ) ) ) );

# Use the actual pair of categories, also for non-default presheaf targets.
AddDerivationToCAP( AuslanderReitenTranslateOrFail,
    "Take the kernel of the Nakayama image of a minimal projective presentation",
    [ [ EpimorphismFromProjectiveCoverObject, 2 ], [ KernelEmbedding, 1 ],
      [ IsZeroForObjects, 1 ], [ PreCompose, 1 ], [ KernelObject, 1 ] ],
  function ( cat, M )
    local u, d, D;

    u := KernelEmbedding( cat, EpimorphismFromProjectiveCoverObject( cat, M ) );
    if IsZeroForObjects( cat, Source( u ) ) then
        return fail;
    fi;
    d := PreCompose( cat, EpimorphismFromProjectiveCoverObject( cat, Source( u ) ), u );
    D := AssociatedCategoryOfCoPreSheaves( cat );
    return KernelObject( cat, ApplyFunctor( NakayamaRightAdjoint( D, cat ),
        ApplyFunctor( IsbellLeftAdjoint( cat, D ), d ) ) );
end : CategoryFilter := FC_AR_PRESHEAVES );

AddDerivationToCAP( InverseAuslanderReitenTranslateOrFail,
    "Take the cokernel of the inverse Nakayama image of a minimal injective copresentation",
    [ [ MonomorphismIntoInjectiveEnvelopeObject, 2 ], [ CokernelProjection, 1 ],
      [ IsZeroForObjects, 1 ], [ PreCompose, 1 ], [ CokernelObject, 1 ] ],
  function ( cat, M )
    local p, d, D;

    p := CokernelProjection( cat, MonomorphismIntoInjectiveEnvelopeObject( cat, M ) );
    if IsZeroForObjects( cat, Range( p ) ) then
        return fail;
    fi;
    d := PreCompose( cat, p, MonomorphismIntoInjectiveEnvelopeObject( cat, Range( p ) ) );
    D := AssociatedCategoryOfCoPreSheaves( cat );
    return CokernelObject( cat, ApplyFunctor( IsbellRightAdjoint( D, cat ),
        ApplyFunctor( NakayamaLeftAdjoint( cat, D ), d ) ) );
end : CategoryFilter := FC_AR_PRESHEAVES );

InstallMethod( AuslanderReitenTranslate, [ IsPreSheafCategory, IsObjectInPreSheafCategory ],
    { C, M } -> AuslanderReitenTranslateOrFail( C, M ) );

# Representatives in Hom(Omega M,N) modulo maps extending to P_0.
BindGlobal( "FC_AR_EXT_REPRESENTATIVES", function ( C, u, N )
    local restrictions, image;

    restrictions := List( BasisOfExternalHom( C, Range( u ), N ), f -> PreCompose( C, u, f ) );
    image := FP_LINEAR_CATEGORY_COMPLEMENT( [], restrictions );
    return FP_LINEAR_CATEGORY_COMPLEMENT( image, BasisOfExternalHom( C, Source( u ), N ) );
end );

BindGlobal( "FC_AR_PUSHOUT", function ( C, p, u, f )
    local span;

    span := [ u, f ];
    return [ InjectionOfCofactorOfPushout( C, span, 2 ),
             UniversalMorphismFromPushout( C, span, Range( p ),
                 [ p, ZeroMorphism( C, Range( f ), Range( p ) ) ] ) ];
end );

InstallMethod( BasisOfExtOneByProjectiveCover,
        [ IsPreSheafCategory, IsObjectInPreSheafCategory, IsObjectInPreSheafCategory ],
  function ( C, M, N )
    local p, u;

    if not IsIdenticalObj( CapCategory( N ), C ) then
        Error( "the second object must belong to the supplied presheaf category" );
    fi;
    p := FC_AR_COVER( C, M );
    u := KernelEmbedding( C, p );
    return List( FC_AR_EXT_REPRESENTATIVES( C, u, N ), f -> FC_AR_PUSHOUT( C, p, u, f ) );
end );

# The two directions have the same Ext calculation once the endpoints
# are known. Work in the ambient category, including for nonsplit residues.
BindGlobal( "FC_AR_SOCLE_SEQUENCE", function ( cat, M, N )
    local p, u, radical, f, next;

    p := EpimorphismFromProjectiveCoverObject( cat, M );
    u := KernelEmbedding( cat, p );
    radical := BasisOfRadicalOfExternalHom( cat, N, N );

    # Follow nonzero radical multiples into the socle of Ext^1(M,N).
    # Nilpotence guarantees termination. Coliftability detects zero classes.
    f := First( BasisOfExternalHom( cat, Source( u ), N ), g -> not IsColiftable( cat, u, g ) );
    if f = fail then
        Error( "no nonzero extension class for the given translate" );
    fi;
    while true do
        next := First( radical, a -> not IsColiftable( cat, u, PreCompose( cat, f, a ) ) );
        if next = fail then
            return Immutable( FC_AR_PUSHOUT( cat, p, u, f ) );
        fi;
        f := PreCompose( cat, f, next );
    od;
end );

CAP_INTERNAL_ADD_REPLACEMENTS_FOR_METHOD_RECORD( rec(
    FC_AR_SOCLE_SEQUENCE := [
        [ "EpimorphismFromProjectiveCoverObject", 1 ], [ "KernelEmbedding", 1 ],
        [ "BasisOfRadicalOfExternalHom", 1 ], [ "BasisOfExternalHom", 1 ],
        [ "IsColiftable", 2 ], [ "PreCompose", 2 ], [ "InjectionOfCofactorOfPushout", 1 ],
        [ "UniversalMorphismFromPushout", 1 ], [ "ZeroMorphism", 1 ] ],
) );

AddDerivationToCAP( AlmostSplitSequenceEndingInOrFail,
    "Push out a projective cover along a socle class of the first extension space",
    [ [ AuslanderReitenTranslateOrFail, 1 ], [ IsIndecomposableObject, 1 ],
      [ EpimorphismFromProjectiveCoverObject, 1 ], [ KernelEmbedding, 1 ],
      [ BasisOfRadicalOfExternalHom, 1 ], [ BasisOfExternalHom, 1 ],
      [ IsColiftable, 2 ], [ PreCompose, 2 ], [ InjectionOfCofactorOfPushout, 1 ],
      [ UniversalMorphismFromPushout, 1 ], [ ZeroMorphism, 1 ] ],
  function ( cat, M )
    local N;

    if not IsIndecomposableObject( cat, M ) then
        Error( "expected an indecomposable presheaf" );
    fi;
    N := AuslanderReitenTranslateOrFail( cat, M );
    if N = fail then
        return fail;
    fi;
    return FC_AR_SOCLE_SEQUENCE( cat, M, N );
end : CategoryFilter := FC_AR_PRESHEAVES );

AddDerivationToCAP( AlmostSplitSequenceStartingInOrFail,
    "Push out a projective cover along a socle class of the first extension space",
    [ [ InverseAuslanderReitenTranslateOrFail, 1 ], [ IsIndecomposableObject, 1 ],
      [ EpimorphismFromProjectiveCoverObject, 1 ], [ KernelEmbedding, 1 ],
      [ BasisOfRadicalOfExternalHom, 1 ], [ BasisOfExternalHom, 1 ],
      [ IsColiftable, 2 ], [ PreCompose, 2 ], [ InjectionOfCofactorOfPushout, 1 ],
      [ UniversalMorphismFromPushout, 1 ], [ ZeroMorphism, 1 ] ],
  function ( cat, N )
    local M;

    if not IsIndecomposableObject( cat, N ) then
        Error( "expected an indecomposable presheaf" );
    fi;
    M := InverseAuslanderReitenTranslateOrFail( cat, N );
    if M = fail then
        return fail;
    fi;
    return FC_AR_SOCLE_SEQUENCE( cat, M, N );
end : CategoryFilter := FC_AR_PRESHEAVES );

InstallMethod( AlmostSplitSequenceEndingIn, [ IsPreSheafCategory, IsObjectInPreSheafCategory ],
    { C, M } -> AlmostSplitSequenceEndingInOrFail( C, M ) );

AddDerivationToCAP( MinimalRightAlmostSplitMorphism,
    "Use the almost split sequence or the radical inclusion of an indecomposable projective",
    [ [ AlmostSplitSequenceEndingInOrFail, 1 ] ],
  function ( cat, M )
    local pair;

    pair := AlmostSplitSequenceEndingInOrFail( cat, M );
    if pair = fail then
        return RadicalInclusionOfPreSheaf( cat, M );
    fi;
    return pair[2];
end : CategoryFilter := FC_AR_PRESHEAVES );

AddDerivationToCAP( MinimalLeftAlmostSplitMorphism,
    "Use the almost split sequence or divide an indecomposable injective by its socle",
    [ [ AlmostSplitSequenceStartingInOrFail, 1 ], [ IndecomposableProjectiveObjects, 2 ],
      [ CokernelObject, 2 ], [ BasisOfExternalHom, 2 ], [ CokernelProjection, 2 ] ],
  function ( cat, M )
    local pair, P, simple, maps;

    pair := AlmostSplitSequenceStartingInOrFail( cat, M );
    if pair <> fail then
        return pair[1];
    fi;

    # An indecomposable injective has simple essential socle. Any
    # nonzero map from a projective top into M has exactly this image.
    for P in IndecomposableProjectiveObjects( cat ) do
        simple := CokernelObject( cat, RadicalInclusionOfPreSheaf( cat, P ) );
        maps := BasisOfExternalHom( cat, simple, M );
        if not IsEmpty( maps ) then
            return CokernelProjection( cat, maps[1] );
        fi;
    od;
    Error( "the indecomposable injective has no known simple subobject" );
end : CategoryFilter := FC_AR_PRESHEAVES );

InstallMethod( DimensionOfExtByProjectiveCovers,
        [ IsPreSheafCategory, IsObjectInPreSheafCategory, IsObjectInPreSheafCategory, IsInt ],
  function ( C, M, N, n )
    local i, u;

    if not IsIdenticalObj( CapCategory( M ), C ) or not IsIdenticalObj( CapCategory( N ), C ) then
        Error( "both objects must belong to the supplied presheaf category" );
    fi;
    if n < 0 then
        Error( "the extension degree must be nonnegative" );
    fi;
    if n = 0 then
        return Length( BasisOfExternalHom( C, M, N ) );
    fi;
    for i in [ 1 .. n ] do
        u := KernelEmbedding( C, FC_AR_COVER( C, M ) );
        M := Source( u );
        if IsZeroForObjects( C, M ) then
            return 0;
        fi;
    od;
    return Length( FC_AR_EXT_REPRESENTATIVES( C, u, N ) );
end );

# A finite predecessor-closed set containing the injectives is complete.
# Otherwise a nonzero map from an omitted indecomposable to an injective
# factors through arbitrarily long radical paths inside that finite set.
BindGlobal( "FC_AR_DISCOVER", function ( C, limit )
    local dimension, insert, known, cursor, M, middle;

    if not CanCompute( C, "IndecomposableInjectiveObjects" ) then
        Error( "check admissibility before constructing the presheaf category" );
    fi;
    dimension := X -> List( SetOfObjects( Source( C ) ), a -> RankOfObject( X( a ) ) );
    insert := function ( state, X )
        local dims, same;
        dims := dimension( X );
        same := Positions( state.dimensions, dims );
        # Isomorphic indecomposables have an isomorphism in any Hom-basis.
        if ForAny( same, i -> ForAny( BasisOfExternalHom( C, X, state.objects[i] ), IsIsomorphism ) ) then
            return state;
        fi;
        return rec( objects := Concatenation( state.objects, [ X ] ),
                    dimensions := Concatenation( state.dimensions, [ dims ] ) );
    end;
    known := rec( objects := [], dimensions := [] );
    known := Iterated( Concatenation( [ known ], IndecomposableInjectiveObjects( C ) ), insert );
    cursor := 1;
    while cursor <= Length( known.objects ) do
        if Length( known.objects ) > limit then
            return fail;
        fi;
        M := known.objects[cursor];
        if AuslanderReitenTranslate( C, M ) = fail then
            middle := Source( RadicalInclusionOfPreSheaf( C, M ) );
        else
            middle := Source( AlmostSplitSequenceEndingIn( C, M )[2] );
        fi;
        if not IsZeroForObjects( C, middle ) then
            known := Iterated( Concatenation( [ known ], IndecomposableSummandsOfObject( middle ) ), insert );
        fi;
        cursor := cursor + 1;
    od;
    return known.objects;
end );

InstallMethod( IndecomposableObjectsByAuslanderReiten, [ IsPreSheafCategory, IsPosInt ],
    { C, limit } -> FC_AR_DISCOVER( C, limit ) );

InstallMethod( IndecomposableObjectsByAuslanderReiten, [ IsPreSheafCategory ],
    C -> FC_AR_DISCOVER( C, infinity ) );

InstallMethod( AuslanderReitenQuiver, [ IsPreSheafCategory ],
    C -> AuslanderReitenQuiver( C, IndecomposableObjectsByAuslanderReiten( C ) ) );

InstallMethod( ExtDataOfPeriodicSelfExtension,
        [ IsPreSheafCategory, IsMorphismInPreSheafCategory, IsMorphismInPreSheafCategory ],
  function ( C, u, p )
    local S, P, hom, ext, dimension;

    S := Source( u );
    P := Range( u );
    if not IsIdenticalObj( CapCategory( u ), C ) or not IsIdenticalObj( CapCategory( p ), C )
       or not IsEqualForObjects( C, P, Source( p ) ) or not IsEqualForObjects( C, S, Range( p ) )
       or not HasIsProjective( P ) or not IsProjective( P )
       or not IsMonomorphism( C, u ) or not IsEpimorphism( C, p )
       or not IsZeroForMorphisms( C, PreCompose( C, u, p ) )
       or not IsIsomorphism( C, KernelLift( C, p, u ) ) then
        return fail;
    fi;
    hom := BasisOfExternalHom( C, S, S );
    ext := FC_AR_EXT_REPRESENTATIVES( C, u, S );
    dimension := function ( n )
        if not IsInt( n ) or n < 0 then
            Error( "the extension degree must be a nonnegative integer" );
        elif n = 0 then
            return Length( hom );
        fi;
        return Length( ext );
    end;
    return rec( inclusion := u, projection := p,
                differential := PreCompose( C, p, u ), degree_zero := hom,
                positive := ext, dimension := dimension );
end );

InstallMethod( YonedaProductOfPeriodicExtensions,
        [ IsRecord, IsMorphismInPreSheafCategory, IsInt, IsMorphismInPreSheafCategory, IsInt ],
  function ( data, f, m, g, n )
    local u, p, C, S, i, lift;

    u := data.inclusion;
    p := data.projection;
    C := CapCategory( p );
    S := Range( p );
    if m < 0 or n < 0 or not ForAll( [ f, g ], a ->
        IsIdenticalObj( CapCategory( a ), C ) and IsEqualForObjects( C, Source( a ), S )
        and IsEqualForObjects( C, Range( a ), S ) ) then
        Error( "expected nonnegative degrees and endomorphisms of the periodic object" );
    fi;
    for i in [ 1 .. n ] do
        lift := Lift( C, PreCompose( C, p, f ), p );
        f := LiftAlongMonomorphism( C, u, PreCompose( C, u, lift ) );
    od;
    return PreCompose( C, f, g );
end );

InstallMethod( StableCategoryFromPeriodicGenerator, [ IsRecord ],
  function ( data )
    local C, incl, proj, simple, projective, inject, cover;

    if not IsBoundGlobal( "StableCategoryOfFrobeniusCategory" ) then
        Error( "load StableCategories to construct the stable quotient" );
    fi;
    C := CapCategory( data.projection );
    incl := data.inclusion;
    proj := data.projection;
    simple := Range( proj );
    projective := Source( proj );
    inject := function ( M )
        local maps;
        if IsEqualForObjects( C, M, simple ) then
            return incl;
        elif IsEqualForObjects( C, M, projective ) or IsZeroForObjects( C, M ) then
            return IdentityMorphism( C, M );
        fi;
        maps := BasisOfExternalHom( C, M, projective );
        return UniversalMorphismIntoDirectSum( C, List( maps, Range ), M, maps );
    end;
    cover := function ( M )
        local maps;
        if IsEqualForObjects( C, M, simple ) then
            return proj;
        elif IsEqualForObjects( C, M, projective ) or IsZeroForObjects( C, M ) then
            return IdentityMorphism( C, M );
        fi;
        maps := BasisOfExternalHom( C, projective, M );
        return UniversalMorphismFromDirectSum( C, List( maps, Source ), M, maps );
    end;
    return ValueGlobal( "StableCategoryOfFrobeniusCategory" )( C, inject, cover );
end );
