# SPDX-License-Identifier: GPL-2.0-or-later

# Use an immutable snapshot of the ordered list as the cache key.
InstallMethodWithCache( FP_LINEAR_AR_DATA, [ IsCapCategory, IsDenseList ],
  function ( C, L )
    local tables, B, Q, maps;

    tables := DataTablesOfLinearCategory( C, L );
    B := AlgebroidFromDataTables( tables );
    if not IsSplitBasicAlgebroid( B ) then
        Error( "expected pairwise non-isomorphic nonzero indecomposables with split residue fields" );
    fi;
    Q := GabrielQuiver( B );
    maps := List( MinimalSetOfGeneratingMorphisms( B ), a ->
        tables[8].embedding_on_morphisms( L[ObjectIndex( Source( a ) )], a, L[ObjectIndex( Range( a ) )] ) );
    return rec( algebra := B, quiver := Q, maps := maps, coordinates := tables[8] );
end );

BindGlobal( "FP_LINEAR_AR_INDEX", function ( C, data, X )
    local i;

    if not IsIdenticalObj( CapCategory( X ), C ) then
        Error( "the object must belong to the given category" );
    fi;
    i := data.coordinates.inverse_on_objects( X );
    if i = fail then
        Error( "the object must be a representative in the given list" );
    fi;
    return i;
end );

InstallMethod( AuslanderReitenQuiver, [ IsCapCategory, IsDenseList ],
    { C, L } -> FP_LINEAR_AR_DATA( C, Immutable( L ) ).quiver );

InstallMethod( IrreducibleMorphismsEndingIn, [ IsCapCategory, IsDenseList, IsCapCategoryObject ],
  function ( C, L, X )
    local data;

    data := FP_LINEAR_AR_DATA( C, Immutable( L ) );
    return data.maps{Positions( IndicesOfTargets( data.quiver ), FP_LINEAR_AR_INDEX( C, data, X ) )};
end );

InstallMethod( IrreducibleMorphismsStartingIn, [ IsCapCategory, IsDenseList, IsCapCategoryObject ],
  function ( C, L, X )
    local data;

    data := FP_LINEAR_AR_DATA( C, Immutable( L ) );
    return data.maps{Positions( IndicesOfSources( data.quiver ), FP_LINEAR_AR_INDEX( C, data, X ) )};
end );

InstallMethodWithCache( FP_LINEAR_AR_SEQUENCE, [ IsCapCategory, IsDenseList, IsPosInt ],
  function ( C, L, j )
    local incoming, p, u, X, iso;

    incoming := IrreducibleMorphismsEndingIn( C, L, L[j] );
    if IsEmpty( incoming ) then
        return fail;
    fi;
    p := UniversalMorphismFromDirectSum( C, List( incoming, Source ), L[j], incoming );
    if not IsEpimorphism( C, p ) then
        return fail;
    fi;
    u := KernelEmbedding( C, p );

    # For isomorphic indecomposables the non-isomorphisms form a proper
    # subspace, so some basis element must be an isomorphism.
    for X in L do
        iso := First( BasisOfExternalHom( C, X, Source( u ) ), f -> IsIsomorphism( C, f ) );
        if iso <> fail then
            return Immutable( [ PreCompose( C, iso, u ), p ] );
        fi;
    od;
    Error( "no representative of the kernel found; check completeness of the list" );
end );

InstallMethod( AlmostSplitSequenceEndingIn, [ IsAbelianCategory, IsDenseList, IsCapCategoryObject ],
  function ( C, L, X )
    local objects, data;

    objects := Immutable( L );
    data := FP_LINEAR_AR_DATA( C, objects );
    return FP_LINEAR_AR_SEQUENCE( C, objects, FP_LINEAR_AR_INDEX( C, data, X ) );
end );

InstallMethod( AuslanderReitenTranslate, [ IsAbelianCategory, IsDenseList, IsCapCategoryObject ],
  function ( C, L, X )
    local sequence;

    sequence := AlmostSplitSequenceEndingIn( C, L, X );
    if sequence = fail then
        return fail;
    fi;
    return Source( sequence[1] );
end );
