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
