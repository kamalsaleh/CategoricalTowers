# SPDX-License-Identifier: GPL-2.0-or-later
# FpLinearCategories: Finitely presented linear categories by generating quivers and relations
#
# Implementations
#

##
InstallOtherMethod( Dimension,
        "for a linear category with finite objects and free external homs",
        [ IsCapCategory ],
        
  function( A )
    local objects;
    
    if not ( HasIsObjectFiniteCategory( A ) and IsObjectFiniteCategory( A ) and
              HasIsLinearCategoryOverCommutativeRingWithFinitelyGeneratedFreeExternalHoms( A ) and
              IsLinearCategoryOverCommutativeRingWithFinitelyGeneratedFreeExternalHoms( A ) ) then

        TryNextMethod( );
    fi;
    
    objects := SetOfObjects( A );
    
    return Sum( objects, s -> Sum( objects, t -> ObjectDatum( HomomorphismStructureOnObjects( s, t ) ) ) );
    
end );

####################################
#
# Deprecated legacy operations:
#
####################################

#= comment for Julia
## DecompositionOfMorphismInAlgebroid( mor ) returns the linear combination in the old format:
## a list of pairs, each consisting of a coefficient and a list of generating morphisms,
## where an identity morphism is represented by the list consisting of this identity morphism instead of the empty word
BindGlobal( "DecompositionOfMorphismInAlgebroid",
  function( mor )
    local gmors, dec;
    
    Print( "WARNING: DecompositionOfMorphismInAlgebroid is deprecated and will not be supported after 2027.12.04. Please use DecompositionOfMorphismInFinitelyGeneratedLinearCategory instead.\n" );
    
    gmors := SetOfGeneratingMorphisms( CapCategory( mor ) );
    
    dec := DecompositionOfMorphismInFinitelyGeneratedLinearCategory( mor );
    
    return ListN( dec[1], dec[2],
                  function( c, word )
                    
                    if IsEmpty( word ) then
                        return [ c, [ IdentityMorphism( Source( mor ) ) ] ];
                    else
                        return [ c, gmors{1 + word} ];
                    fi;
                    
                  end );
    
end );

## DecompositionIndicesOfMorphismInAlgebroid( mor ) returns the linear combination in the old format:
## a list of pairs, each consisting of a coefficient and a list of 1-based positions in SetOfGeneratingMorphisms( CapCategory( mor ) )
BindGlobal( "DecompositionIndicesOfMorphismInAlgebroid",
  function( mor )
    local dec;
    
    Print( "WARNING: DecompositionIndicesOfMorphismInAlgebroid is deprecated and will not be supported after 2027.12.04. Please use DecompositionOfMorphismInFinitelyGeneratedLinearCategory instead.\n" );
    
    dec := DecompositionOfMorphismInFinitelyGeneratedLinearCategory( mor );
    
    return ListN( dec[1], dec[2], { c, word } -> [ c, 1 + word ] );
    
end );
# =#
