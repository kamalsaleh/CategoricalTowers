# SPDX-License-Identifier: GPL-2.0-or-later
# FpLinearCategories: Finitely presented linear categories by generating quivers and relations
#
# Implementations
#

## The input is a linear category B and the lists of the (1-based) positions of those objects resp. generating morphisms of B
## which occur in the data tables of B. The objects and the generating morphisms which do not occur there must be zero.
## The output is the 7th entry of the data tables of B:
## the defining linear relations of B rewritten in terms of the remaining objects and generating morphisms,
## or `fail` if B cannot compute its defining linear relations.
## The identities of the removed objects and the words containing a removed generating morphism
## are zero and are dropped from the relations.
BindGlobal( "DEFINING_LINEAR_RELATIONS_FOR_DATA_TABLES_OF_LINEAR_CATEGORY",
  
  function ( B, support_objs, support_gmors )
    local relations;
    
    if not CanCompute( B, "SetOfDefiningLinearRelationsOfLinearCategory" ) then
        return fail;
    fi;
    
    relations := Filtered( SetOfDefiningLinearRelationsOfLinearCategory( B ),
                         r -> 1 + r[1] in support_objs and 1 + r[2] in support_objs );
    
    relations := List( relations,
                   function ( r )
                     local positions;
                     
                     positions := Filtered( [ 1 .. Length( r[4] ) ], i -> ForAll( r[4][i], j -> 1 + j in support_gmors ) );
                     
                     return NTuple( 4,
                                    -1 + SafePosition( support_objs, 1 + r[1] ),
                                    -1 + SafePosition( support_objs, 1 + r[2] ),
                                    r[3]{positions},
                                    List( r[4]{positions}, word -> List( word, j -> -1 + SafePosition( support_gmors, 1 + j ) ) ) );
                     
                   end );
    
    return Filtered( relations, r -> not IsEmpty( r[3] ) );
    
end );

##
BindGlobal( "DATA_TABLES_OF_CATEGORY_FOR_LINEAR_CLOSURE_OF_PATH_CATEGORY_OR_QUOTIENT_OF_PATH_CATEGORY",
  
  function ( kC )
    local C, q, objs, gmors, external_homs, is_admissible;
    
    if not HasRangeCategoryOfHomomorphismStructure( kC ) then
        Error( "the linear closure category passed to 'DataTablesOfLinearCategory' must be hom-finite!\n" );
    fi;
    
    C := UnderlyingCategory( kC );
    
    q := UnderlyingQuiver( C );
    
    objs := SetOfObjects( kC );
    
    gmors := SetOfGeneratingMorphisms( kC );
    
    external_homs :=  List( objs, s -> List( objs, t -> BasisOfExternalHom( kC, s, t ) ) );
    
    if HasIsAdmissibleAlgebroid( kC ) then
        is_admissible := IsAdmissibleAlgebroid( kC );
    else
        is_admissible := fail;
    fi;
    
    return NTuple( 7,
              #coefficients_ring,
              UnderlyingRing( kC ),
              #quiver
              q,
              #decomposition_indices_of_bases_elements
              List( external_homs,
                s -> List( s, hom_st -> List( hom_st, m -> MorphismIndices( CanonicalRepresentative( SupportMorphisms( m )[1] ) ) ) ) ),
              # hom_structure_objs_gmors
              List( objs,
                o -> List( gmors,
                  gm -> EntriesOfHomalgMatrixAsListList( UnderlyingMatrix( HomomorphismStructureOnMorphisms( kC, IdentityMorphism( kC, o ), gm ) ) ) ) ),
              #hom_structure_gmors_objs
              List( objs,
                o -> List( gmors,
                  gm -> EntriesOfHomalgMatrixAsListList( UnderlyingMatrix( HomomorphismStructureOnMorphisms( kC, gm, IdentityMorphism( kC, o ) ) ) ) ) ),
              is_admissible,
              #defining_linear_relations
              DEFINING_LINEAR_RELATIONS_FOR_DATA_TABLES_OF_LINEAR_CATEGORY( kC, [ 1 .. Length( objs ) ], [ 1 .. Length( gmors ) ] ) );
    
end );

##
BindGlobal( "DATA_TABLES_OF_CATEGORY_FOR_QUOTIENT_CATEGORY_OF_LINEAR_CLOSURE_OF_PATH_CATEGORY_OR_QUOTIENT_OF_PATH_CATEGORY",
  
  function ( quo_kC, keep_zero_objects, keep_zero_generating_morphisms )
    local kC, C, all_objs, support_objs, objs, all_gmors, support_gmors, gmors, q, is_admissible;
    
    if not HasRangeCategoryOfHomomorphismStructure( quo_kC ) then
        Error( "the quotient category passed to 'DataTablesOfLinearCategory' must be hom-finite!" );
    fi;
    
    if HasIsAdmissibleAlgebroid( quo_kC ) then
        is_admissible := IsAdmissibleAlgebroid( quo_kC );
    else
        is_admissible := fail;
    fi;
    
    all_objs := SetOfObjects( quo_kC );
    
    if keep_zero_objects then
        support_objs := [ 1 .. Length( all_objs ) ];
    else
        support_objs := PositionsProperty( all_objs, o -> not IsZero( o ) );
    fi;
    
    objs := all_objs{support_objs};
    
    q := UnderlyingQuiver( quo_kC );
    
    all_gmors := SetOfGeneratingMorphisms( quo_kC );
    
    if keep_zero_generating_morphisms then
        ## only the generating morphisms starting or ending at a removed object are removed
        support_gmors := Filtered( [ 1 .. Length( all_gmors ) ], j -> IndicesOfSources( q )[j] in support_objs and IndicesOfTargets( q )[j] in support_objs );
    else
        support_gmors := PositionsProperty( all_gmors, m -> not IsZero( m ) );
    fi;
    
    gmors := all_gmors{support_gmors};
    
    if Length( objs ) <> Length( all_objs ) or Length( gmors ) <> Length( all_gmors ) then
      
      q := FinQuiver(
              NTuple( 3,
                "q",
                NTuple( 3,
                  Length( support_objs ),
                  LabelsOfObjects( q ){support_objs},
                  LaTeXStringsOfObjects( q ){support_objs} ),
                NTuple( 5,
                  Length( support_gmors ),
                  List( IndicesOfSources( q ){support_gmors}, s -> SafePosition( support_objs, s ) ),
                  List( IndicesOfTargets( q ){support_gmors}, t -> SafePosition( support_objs, t ) ),
                  LabelsOfMorphisms( q ){support_gmors},
                  LaTeXStringsOfMorphisms( q ){support_gmors} ) ) );
      
    fi;
    
    return NTuple( 7,
              #coefficients_ring,
              CommutativeSemiringOfLinearCategory( quo_kC ),
              #quiver
              q,
              #decomposition_indices_of_bases_elements
              List( objs, s -> List( objs, t -> List( BasisOfExternalHom( quo_kC, s, t ), m ->
                List( MorphismIndices( CanonicalRepresentative( SupportMorphisms( CanonicalRepresentative( m ) )[1] ) ), index -> Position( support_gmors, index ) ) ) ) ),
              # hom_structure_objs_gmors
              List( objs, o -> List( gmors, gm ->
                EntriesOfHomalgMatrixAsListList( UnderlyingMatrix( HomomorphismStructureOnMorphisms( quo_kC, IdentityMorphism( quo_kC, o ), gm ) ) ) ) ),
              #hom_structure_gmors_objs
              List( objs, o -> List( gmors, gm ->
                EntriesOfHomalgMatrixAsListList( UnderlyingMatrix( HomomorphismStructureOnMorphisms( quo_kC, gm, IdentityMorphism( quo_kC, o ) ) ) ) ) ),
              is_admissible,
              #defining_linear_relations
              DEFINING_LINEAR_RELATIONS_FOR_DATA_TABLES_OF_LINEAR_CATEGORY( quo_kC, support_objs, support_gmors ) );
    
end );

##
BindGlobal( "DATA_TABLES_OF_CATEGORY_FOR_QUOTIENT_CATEGORY_OF_ALGEBROID_FROM_DATA_TABLES",
  
  function ( qA, keep_zero_objects, keep_zero_generating_morphisms )
    local A, all_objs, support_objs, objs, all_gmors, support_gmors, gmors, q, is_admissible;
    
    if not HasRangeCategoryOfHomomorphismStructure( qA ) then
        Error( "the quotient category passed to 'DataTablesOfLinearCategory' must be hom-finite!\n" );
    fi;
    
    if not IsCategoryOfRows( RangeCategoryOfHomomorphismStructure( qA ) ) then
        Error( "the range category of Hom-Structure must be a category of rows!\n" );
    fi;
    
    A := AmbientCategory( qA );
    
    if not IsFpAlgebroidFromDataTables( A ) then
        Error( "the ambient category of the passed category must be an algebroid from data-tables!\n" );
    fi;
    
    if HasIsAdmissibleAlgebroid( qA ) then
        is_admissible := IsAdmissibleAlgebroid( qA );
    else
        is_admissible := fail;
    fi;
    
    all_objs := List( SetOfObjects( A ), o -> ObjectConstructor( qA, o ) );
    
    if keep_zero_objects then
        support_objs := [ 1 .. Length( all_objs ) ];
    else
        support_objs := PositionsProperty( all_objs, o -> not IsZero( o ) );
    fi;
    
    objs := all_objs{support_objs};
    
    q := UnderlyingQuiver( A );
    
    all_gmors := List( SetOfGeneratingMorphisms( A ), m -> MorphismConstructor( qA, ObjectConstructor( qA, Source( m ) ), m, ObjectConstructor( qA, Target( m ) ) ) );
    
    if keep_zero_generating_morphisms then
        ## only the generating morphisms starting or ending at a removed object are removed
        support_gmors := Filtered( [ 1 .. Length( all_gmors ) ], j -> IndicesOfSources( q )[j] in support_objs and IndicesOfTargets( q )[j] in support_objs );
    else
        support_gmors := PositionsProperty( all_gmors, m -> not IsZero( m ) );
    fi;
    
    gmors := all_gmors{support_gmors};
    
    if Length( objs ) <> Length( all_objs ) or Length( gmors ) <> Length( all_gmors ) then
      
      q := FinQuiver(
              NTuple( 3,
                "q",
                NTuple( 3,
                  Length( support_objs ),
                  LabelsOfObjects( q ){support_objs},
                  LaTeXStringsOfObjects( q ){support_objs} ),
                NTuple( 5,
                  Length( support_gmors ),
                  List( IndicesOfSources( q ){support_gmors}, s -> SafePosition( support_objs, s ) ),
                  List( IndicesOfTargets( q ){support_gmors}, t -> SafePosition( support_objs, t ) ),
                  LabelsOfMorphisms( q ){support_gmors},
                  LaTeXStringsOfMorphisms( q ){support_gmors} ) ) );
      
    fi;
    
    return NTuple( 7,
              CommutativeSemiringOfLinearCategory( A ),
              q,
              List( objs, s -> List( objs, t -> List( BasisOfExternalHom( qA, s, t ), m ->
                List( DecompositionOfMorphismInFinitelyGeneratedLinearCategory( A, MorphismDatum( qA, m ) )[2][1], index -> SafePosition( support_gmors, 1 + index ) ) ) ) ),
              List( objs, o -> List( gmors, gm ->
                EntriesOfHomalgMatrixAsListList( UnderlyingMatrix( HomomorphismStructureOnMorphisms( qA, IdentityMorphism( qA, o ), gm ) ) ) ) ),
              List( objs, o -> List( gmors, gm ->
                EntriesOfHomalgMatrixAsListList( UnderlyingMatrix( HomomorphismStructureOnMorphisms( qA, gm, IdentityMorphism( qA, o ) ) ) ) ) ),
              is_admissible,
              DEFINING_LINEAR_RELATIONS_FOR_DATA_TABLES_OF_LINEAR_CATEGORY( qA, support_objs, support_gmors ) );
    
end );

##
InstallMethod( DataTablesOfLinearCategory,
          [ IsCapCategory ],
          
  FunctionWithNamedArguments(
  [
    [ "keep_zero_objects", false ],
    [ "keep_zero_generating_morphisms", false ],
  ],
  function ( CAP_NAMED_ARGUMENTS, kC )
    local C;
    
    if IsLinearClosure( kC ) then
        
        C := UnderlyingCategory( kC );
          
        if (IsPathCategory( C ) or IsQuotientOfPathCategory( C ))  then
          
          ## the objects and the generating morphisms of such a linear closure are never zero
          return CallFuncListAtRuntime( DATA_TABLES_OF_CATEGORY_FOR_LINEAR_CLOSURE_OF_PATH_CATEGORY_OR_QUOTIENT_OF_PATH_CATEGORY, [ kC ] );
          
        fi;
        
    elif IsQuotientCategory( kC ) then
        
        C := AmbientCategory( kC );
        
        if IsFpAlgebroidFromDataTables( C ) then
            
            return CallFuncListAtRuntime( DATA_TABLES_OF_CATEGORY_FOR_QUOTIENT_CATEGORY_OF_ALGEBROID_FROM_DATA_TABLES,
                           [ kC, CAP_NAMED_ARGUMENTS.keep_zero_objects, CAP_NAMED_ARGUMENTS.keep_zero_generating_morphisms ] );
            
        elif IsLinearClosure( C ) then
            
            if IsPathCategory( UnderlyingCategory( C ) ) or IsQuotientOfPathCategory( UnderlyingCategory( C ) ) then
                
                return CallFuncListAtRuntime( DATA_TABLES_OF_CATEGORY_FOR_QUOTIENT_CATEGORY_OF_LINEAR_CLOSURE_OF_PATH_CATEGORY_OR_QUOTIENT_OF_PATH_CATEGORY,
                               [ kC, CAP_NAMED_ARGUMENTS.keep_zero_objects, CAP_NAMED_ARGUMENTS.keep_zero_generating_morphisms ] );
                
            fi;
            
        fi;
        
    fi;
    
    TryNextMethod( );
    
end ) );

# Encode a family of Hom-bases, with the position of each identity marked
# by pivot. The product callback returns coordinates in the output basis.
BindGlobal( "FP_LINEAR_TABLES_FROM_BASES",
  function ( k, homs, product )
    local indices, keys, arrows, word, words, q, post, pre;

    indices := [ 1 .. Length( homs ) ];
    # Lexicographic triples (source, target, basis index) fix the arrow order.
    keys := Concatenation( List( indices, i -> Concatenation( List( indices, j ->
        List( Filtered( [ 1 .. Length( homs[i][j].basis ) ], r -> r <> homs[i][j].pivot ),
            r -> [ i, j, r ] ) ) ) ) );
    arrows := List( keys, t -> rec( source := t[1], target := t[2],
        morphism := homs[t[1]][t[2]].basis[t[3]] ) );
    word := function ( i, j, r )
        if r = homs[i][j].pivot then
            return [];
        fi;
        return [ PositionSorted( keys, [ i, j, r ] ) ];
    end;
    words := List( indices, i -> List( indices, j ->
        List( [ 1 .. Length( homs[i][j].basis ) ], r -> word( i, j, r ) ) ) );
    q := FinQuiver( [ "Q", [ Length( indices ), List( indices, i -> Concatenation( "X", String( i ) ) ) ],
        [ Length( arrows ), List( arrows, g -> g.source ), List( arrows, g -> g.target ),
          List( [ 1 .. Length( arrows ) ], h -> Concatenation( "g", String( h ) ) ) ] ] );

    post := List( indices, i -> List( arrows, g -> List( homs[i][g.source].basis,
        f -> product( i, f, g.morphism, g.target ) ) ) );
    pre := List( indices, j -> List( arrows, g -> List( homs[g.target][j].basis,
        f -> product( g.source, g.morphism, f, j ) ) ) );

    return NTuple( 7, k, q, words, post, pre, fail, fail );
end );

##
InstallMethod( DataTablesOfLinearCategory,
        [ IsCapCategory, IsDenseList ],

  function ( C, objects )
    local k, indices, hom, homs, coordinates, product, data, tables;

    if not ForAll( objects, X -> IsCapCategoryObject( X ) and IsIdenticalObj( CapCategory( X ), C ) ) then
        Error( "all entries must be objects of the given category" );
    fi;

    objects := ShallowCopy( objects );
    k := CommutativeSemiringOfLinearCategory( C );
    indices := [ 1 .. Length( objects ) ];

    # Keep the basis and the change of coordinates for each Hom together.
    hom := function ( i, j )
        local basis, id, u, p, inverse;

        basis := BasisOfExternalHom( C, objects[i], objects[j] );
        if i <> j or IsEmpty( basis ) then
            return rec( basis := basis, pivot := fail, convert := x -> x );
        fi;
        id := IdentityMorphism( C, objects[i] );
        u := CoefficientsOfMorphism( C, id );
        p := PositionProperty( u, c -> IsUnit( k, c ) );
        if p = fail then
            Error( "the identity at index ", i, " has no unit coordinate in the given basis" );
        fi;
        inverse := u[p]^-1;
        return rec(
            basis := List( [ 1 .. Length( basis ) ], function ( r )
                if r = p then
                    return id;
                fi;
                return basis[r];
            end ),
            pivot := p,
            convert := function ( x )
                local a;
                a := x[p] * inverse;
                return List( [ 1 .. Length( x ) ], function ( r )
                    if r = p then
                        return a;
                    fi;
                    return x[r] - a * u[r];
                end );
            end );
    end;
    homs := List( indices, i -> List( indices, j -> hom( i, j ) ) );
    coordinates := { i, f, j } -> homs[i][j].convert( CoefficientsOfMorphism( C, f ) );

    data := rec(
        embedding_on_objects := x -> objects[ObjectIndex( x )],
        embedding_on_morphisms := { s, f, t } -> LinearCombinationOfMorphisms( C, s,
            CoefficientsList( f ), homs[ObjectIndex( Source( f ) )][ObjectIndex( Range( f ) )].basis, t ),
        inverse_on_objects := X -> PositionProperty( objects, Y -> IsEqualForObjects( C, Y, X ) ),
        inverse_on_morphisms := coordinates );

    product := { i, f, g, j } -> coordinates( i, PreCompose( C, f, g ), j );
    tables := FP_LINEAR_TABLES_FOR_HOMS( C, homs, product );
    return NTuple( 8, k, tables[2], tables[3], tables[4], tables[5], fail, fail, data );

end );

InstallMethod( FP_LINEAR_TABLES_FOR_HOMS, [ IsCapCategory, IsDenseList, IsFunction ],
    { C, homs, product } -> FP_LINEAR_TABLES_FROM_BASES(
        CommutativeSemiringOfLinearCategory( C ), homs, product ) );
