# SPDX-License-Identifier: GPL-2.0-or-later
# LocalesForCAP: Locales, frames, coframes, meet semi-lattices of locally closed subsets, and Boolean algebras of constructible sets
#
# Implementations
#

##
AddDerivationToCAP( AreIsomorphicForObjectsIfIsHomSetInhabited,
        "AreIsomorphicForObjectsIfIsHomSetInhabited using IsEqualForObjectsIfIsHomSetInhabited",
        [ [ IsEqualForObjectsIfIsHomSetInhabited, 1 ] ],
        
  function( cat, A, B )
    
    return IsEqualForObjectsIfIsHomSetInhabited( cat, A, B );
    
end : CategoryFilter := IsPosetCategory );

##
AddDerivationToCAP( IsEqualForObjectsIfIsHomSetInhabited,
        "IsEqualForObjectsIfIsHomSetInhabited using AreIsomorphicForObjectsIfIsHomSetInhabited",
        [ [ AreIsomorphicForObjectsIfIsHomSetInhabited, 1 ] ],
        
  function( cat, A, B )
    
    return AreIsomorphicForObjectsIfIsHomSetInhabited( cat, A, B );
    
end : CategoryFilter := IsPosetCategory );

##
AddDerivationToCAP( IsEqualForObjects,
        "",
        [ [ IsHomSetInhabited, 1 ],
          [ AreIsomorphicForObjectsIfIsHomSetInhabited, 1 ] ],
        
  function( cat, A, B )
    
    return IsHomSetInhabited( cat, A, B ) and
           AreIsomorphicForObjectsIfIsHomSetInhabited( cat, A, B );
    
end : CategoryFilter := IsPosetCategory );

##
AddDerivationToCAP( DirectProduct,
        "",
        [ [ IsHomSetInhabited, 2 ] ],
        
  function( cat, L )
    
    return First( SortedList( L, { A, B } -> IsHomSetInhabited( cat, A, B ) ) );
    
end : CategoryFilter := cat -> HasIsTotalOrderCategory( cat ) and IsTotalOrderCategory( cat ) and not ( IsBound( cat!.supports_empty_limits ) and cat!.supports_empty_limits = true ) );

##
AddDerivationToCAP( Coproduct,
        "",
        [ [ IsHomSetInhabited, 2 ] ],
        
  function( cat, L )
    
    return Last( SortedList( L, { A, B } -> IsHomSetInhabited( cat, A, B ) ) );
    
end : CategoryFilter := cat -> HasIsTotalOrderCategory( cat ) and IsTotalOrderCategory( cat ) and not ( IsBound( cat!.supports_empty_limits ) and cat!.supports_empty_limits = true ) );

##
AddDerivationToCAP( SetOfGeneratingMorphismsOfCategory,
        "SetOfGeneratingMorphismsOfCategory using SetOfObjectsOfCategory, IsHomSetInhabited, and UniqueMorphism",
        [ [ SetOfObjectsOfCategory, 1 ],
          [ IsHomSetInhabited, 20 ],
          [ UniqueMorphism, 4 ] ],
        
  function( cat )
    local objects, l;
    
    objects := SetOfObjectsOfCategory( cat );
    l := Length( objects );
    
    # Compute the Hasse diagram: s → t is a covering relation iff s ≠ t,
    # Hom(s,t) is inhabited, and there is no u with s ≠ u ≠ t and
    # Hom(s,u), Hom(u,t) inhabited.  Transitivity of the order guarantees
    # that every redundant edge has such a length-2 witness, so checking
    # length-2 paths suffices (no deeper search needed).
    return Concatenation( List( [ 1 .. l ], s ->
                   List( Filtered( [ 1 .. l ], t ->
                           t <> s and
                           IsHomSetInhabited( cat, objects[s], objects[t] ) and
                           not ForAny( [ 1 .. l ], u ->
                                   u <> s and u <> t and
                                   IsHomSetInhabited( cat, objects[s], objects[u] ) and
                                   IsHomSetInhabited( cat, objects[u], objects[t] ) ) ),
                         t -> UniqueMorphism( cat, objects[s], objects[t] ) ) ) );
    
end : CategoryFilter := cat -> HasIsPosetCategory( cat ) and IsPosetCategory( cat ) and HasIsFiniteCategory( cat ) and IsFiniteCategory( cat ) );

##
AddDerivationToCAP( DecompositionOfMorphismInFinitelyGeneratedCategory,
        "DecompositionOfMorphismInFinitelyGeneratedCategory using SetOfGeneratingMorphismsOfCategory, IsEqualForObjects, and IsHomSetInhabited",
        [ [ SetOfGeneratingMorphismsOfCategory, 1 ],
          [ IsEqualForObjects, 10 ],
          [ IsHomSetInhabited, 4 ] ],
        
  function( cat, mor )
    local gmors, target, current, word, pos;
    
    gmors := SetOfGeneratingMorphismsOfCategory( cat );
    
    target := Target( mor );
    
    current := Source( mor );
    
    word := [ ];
    
    # Parallel morphisms in a poset are equal, so any chain of generating morphisms
    # from the source to the target of `mor` represents `mor`.
    # If `current` is strictly smaller than `target`, then the morphism from `current` to `target`
    # is a nonempty composite of generating morphisms, so there is a generating morphism
    # which starts in `current`, properly increases `current`, and ends below `target`.
    # The loop terminates since the poset is finite.
    while not IsEqualForObjects( cat, current, target ) do
        
        pos := PositionProperty( gmors, g ->
                       IsEqualForObjects( cat, Source( g ), current ) and
                       not IsEqualForObjects( cat, Target( g ), current ) and
                       IsHomSetInhabited( cat, Target( g ), target ) );
        
        if pos = fail then
            Error( "the generating morphisms do not generate the morphism `mor`\n" );
        fi;
        
        Add( word, -1 + pos );
        
        current := Target( gmors[pos] );
        
    od;
    
    return word;
    
end : CategoryFilter := cat -> HasIsPosetCategory( cat ) and IsPosetCategory( cat ) and HasIsFiniteCategory( cat ) and IsFiniteCategory( cat ) );

if IsPackageMarkedForLoading( "Digraphs", ">= 1.3.1" ) then

##
AddDerivationToCAP( SetOfGeneratingMorphismsOfCategory,
        "SetOfGeneratingMorphismsOfCategory using DigraphReflexiveTransitiveReduction",
        [ [ SetOfObjectsOfCategory, 1 ],
          [ IsHomSetInhabited, 1 ],
          [ UniqueMorphism, 4 ] ],
        
  function( cat )
    local objects, l, digraph;
    
    objects := SetOfObjectsOfCategory( cat );
    
    l := Length( objects );
    
    digraph := DigraphReflexiveTransitiveReduction( Digraph( objects, IsHomSetInhabited ) );
    
    return Concatenation( List( [ 1 .. l ], s ->
                   List( OutNeighborsOfVertex( digraph, s ), t ->
                         UniqueMorphism( cat, objects[s], objects[t] ) ) ) );
    
end : CategoryFilter := cat -> HasIsPosetCategory( cat ) and IsPosetCategory( cat ) and HasIsFiniteCategory( cat ) and IsFiniteCategory( cat ) );

fi;
