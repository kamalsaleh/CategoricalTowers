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

InstallMethodWithCache( AuslanderReitenTranslate, [ IsPreSheafCategory, IsObjectInPreSheafCategory ],
  function ( C, M )
    local A, u, d;

    A := Source( C );
    u := KernelEmbedding( C, FC_AR_COVER( C, M ) );
    if IsZeroForObjects( C, Source( u ) ) then
        return fail;
    fi;
    d := PreCompose( C, FC_AR_COVER( C, Source( u ) ), u );
    return KernelObject( C, ApplyFunctor( NakayamaRightAdjoint( A ),
        ApplyFunctor( IsbellLeftAdjoint( A ), d ) ) );
end );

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

InstallMethodWithCache( AlmostSplitSequenceEndingIn, [ IsPreSheafCategory, IsObjectInPreSheafCategory ],
  function ( C, M )
    local N, p, u, tables, B, radical, f, next;

    N := AuslanderReitenTranslate( C, M );
    if N = fail then
        return fail;
    fi;
    p := FC_AR_COVER( C, M );
    u := KernelEmbedding( C, p );
    if not IsIndecomposable( M ) then
        Error( "an almost split sequence must end in an indecomposable object" );
    fi;
    tables := DataTablesOfLinearCategory( C, [ N ] );
    B := AlgebroidFromDataTables( tables );
    if not IsSplitBasicAlgebroid( B ) then
        Error( "expected an indecomposable translate with split residue field" );
    fi;
    radical := List( RadicalOfLinearCategory( B ), a -> tables[8].embedding_on_morphisms( N, a, N ) );

    # Follow nonzero radical multiples into the socle of Ext^1(M,N).
    # Nilpotence guarantees termination. Coliftability detects zero classes.
    f := First( BasisOfExternalHom( C, Source( u ), N ), g -> not IsColiftable( C, u, g ) );
    if f = fail then
        Error( "no nonzero extension class for the given translate" );
    fi;
    while true do
        next := First( radical, a -> not IsColiftable( C, u, PreCompose( C, f, a ) ) );
        if next = fail then
            return Immutable( FC_AR_PUSHOUT( C, p, u, f ) );
        fi;
        f := PreCompose( C, f, next );
    od;
end );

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
