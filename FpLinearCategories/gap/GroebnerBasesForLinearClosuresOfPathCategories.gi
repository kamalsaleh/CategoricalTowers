# SPDX-License-Identifier: GPL-2.0-or-later
# FpLinearCategories: Finitely presented linear categories by generating quivers and relations
#
# Implementations
#

# Invert in the specified coefficient ring, not merely in an ambient field.
BindGlobal( "FP_LINEAR_CATEGORIES_INVERSE_OF_UNIT_LEADING_COEFFICIENT",
  function ( kC, c )

    if not IsUnit( UnderlyingRing( kC ), c ) then
        Error( "Groebner basis: leading coefficient is not a unit in the underlying ring" );
    fi;

    return Inverse( c );

end );

##
BindGlobal( "FP_LINEAR_CATEGORIES_REDUCTION",
  function ( kC, f, G, with_certificate )
    local C, one, inverse_leading_coeffs_G, leading_morphs_G, leading_morphs_G_datum, leading_morphs_G_datum_i, position_of_leading_morphism, r, leading_coeff_f, leading_morph_f, leading_morph_f_datum, i, p, c_i, u_i, v_i, t, leading_term_f, original_indices, terms;
    
    C := UnderlyingCategory( kC );
    
    one := One( UnderlyingRing( kC ) );
    
    if with_certificate then
        original_indices := Filtered( [ 1 .. Length( G ) ], i -> not IsZeroForMorphisms( kC, G[i] ) );
        G := G{original_indices};
        terms := [];
    else
        G := Filtered( G, g -> not IsZeroForMorphisms( kC, g ) );
    fi;

    inverse_leading_coeffs_G := List( G, g -> FP_LINEAR_CATEGORIES_INVERSE_OF_UNIT_LEADING_COEFFICIENT( kC, CoefficientsList( g )[1] ) );
    leading_morphs_G := List( G, g -> SupportMorphisms( g )[1] );
    leading_morphs_G_datum := List( leading_morphs_G, m -> MorphismDatum( C, m ) );

    position_of_leading_morphism := function ( j )

        if IsEmpty( leading_morphs_G_datum[j][2] ) then
            # An identity divides a path at every occurrence of its vertex,
            # including the target and the intermediate vertices.
            return Position( Concatenation( [ ObjectIndex( Source( leading_morph_f ) ) ],
                                            IndicesOfTargets( UnderlyingQuiver( C ) ){leading_morph_f_datum[2]} ),
                             ObjectIndex( Source( leading_morphs_G[j] ) ) );
        fi;

        return PositionSublist( leading_morph_f_datum[2], leading_morphs_G_datum[j][2] );

    end;
    
    r := ZeroMorphism( kC, Source(f), Target(f) );
    
    while not IsZeroForMorphisms( kC, f ) do
        
        leading_coeff_f := CoefficientsList( f )[1];
        leading_morph_f := SupportMorphisms( f )[1];
        
        leading_morph_f_datum := MorphismDatum( C, leading_morph_f );
        
        i := PositionProperty( [ 1 .. Length( leading_morphs_G_datum ) ],
                     j -> position_of_leading_morphism( j ) <> fail );
        
        if i <> fail then
            
            leading_morphs_G_datum_i := leading_morphs_G_datum[i];
            
            p := position_of_leading_morphism( i );
            
            c_i := leading_coeff_f * inverse_leading_coeffs_G[i];
            
            u_i := MorphismConstructor( C,
                            ObjectDatum( kC, Source( f ) ),
                            Pair( p - 1, leading_morph_f_datum[2]{[ 1 .. p - 1 ]} ),
                            ObjectDatum( kC, Source( G[i] ) ) );
            
            u_i := MorphismConstructor( kC, Source( f ), Pair( [ one ], [ u_i ] ), Source( G[i] ) );
            
            v_i := MorphismConstructor( C,
                            ObjectDatum( kC, Target( G[i] ) ),
                            Pair( leading_morph_f_datum[1] - p - leading_morphs_G_datum_i[1] + 1,
                                  leading_morph_f_datum[2]{ [ p + First( leading_morphs_G_datum_i ) .. First( leading_morph_f_datum ) ] } ),
                            ObjectDatum( kC, Target( f ) ) );
            
            v_i := MorphismConstructor( kC, Target( G[i] ), Pair( [ one ], [ v_i ] ), Target( f ) );
            
            t := MultiplyWithElementOfCommutativeSemiringForMorphisms( kC, c_i, PreComposeList( kC, [ u_i, G[i], v_i ] ) );
            f := SubtractionForMorphisms( kC, f, t );
            if with_certificate then
                Add( terms, [ c_i, u_i, original_indices[i], v_i ] );
            fi;
            
        else
            
            leading_term_f := MorphismConstructor( kC,
                                    Source( f ),
                                    Pair( [ leading_coeff_f ], [ leading_morph_f ] ),
                                    Target( f ) );
            
            r := AdditionForMorphisms( kC, r, leading_term_f );
            f := SubtractionForMorphisms( kC, f, leading_term_f );
            
        fi;
        
    od;
    
    if with_certificate then
        return rec( remainder := r, terms := terms );
    fi;
    return r;

end );

InstallMethod( ReductionOfMorphism,
        [ IsLinearClosure, IsLinearClosureMorphism, IsDenseList ],
  function ( kC, f, G )
    return FP_LINEAR_CATEGORIES_REDUCTION( kC, f, G, false );
end );

InstallMethod( ReductionOfMorphismWithCertificate,
        [ IsLinearClosure, IsLinearClosureMorphism, IsDenseList ],
  function ( kC, f, G )
    return FP_LINEAR_CATEGORIES_REDUCTION( kC, f, G, true );
end );

##
BindGlobal( "FP_LINEAR_CATEGORIES_NEW_RELATION",
  function ( kC, g, h, overlap_coeffs, with_certificate )
    local one, leading_morph_g, leading_morph_h, l_leading_morph_g, r_leading_morph_g, l_leading_morph_h, r_leading_morph_h, leading_coeff_g, leading_coeff_h, relation;
    
    one := One( UnderlyingRing( kC ) );
    
    leading_morph_g := SupportMorphisms( g )[1];
    leading_morph_h := SupportMorphisms( h )[1];
    
    l_leading_morph_g := MorphismConstructor( kC, SetOfObjects( kC )[ObjectIndex( Source( overlap_coeffs[1][1] ) )], Pair( [ one ], [ overlap_coeffs[1][1] ] ), Source( g ) );
    r_leading_morph_g := MorphismConstructor( kC, Target( g ), Pair( [ one ], [ overlap_coeffs[1][2] ] ), SetOfObjects( kC )[ObjectIndex( Target( overlap_coeffs[1][2] ) )] );
    
    l_leading_morph_h := MorphismConstructor( kC, SetOfObjects( kC )[ObjectIndex( Source( overlap_coeffs[2][1] ) )], Pair( [ one ], [ overlap_coeffs[2][1] ] ), Source( h ) );
    r_leading_morph_h := MorphismConstructor( kC, Target( h ), Pair( [ one ], [ overlap_coeffs[2][2] ] ), SetOfObjects( kC )[ObjectIndex( Target( overlap_coeffs[2][2] ) )] );
    
    leading_coeff_g := FP_LINEAR_CATEGORIES_INVERSE_OF_UNIT_LEADING_COEFFICIENT( kC, CoefficientsList( g )[1] );
    leading_coeff_h := FP_LINEAR_CATEGORIES_INVERSE_OF_UNIT_LEADING_COEFFICIENT( kC, CoefficientsList( h )[1] );
    
    relation := SubtractionForMorphisms( kC,
                MultiplyWithElementOfCommutativeSemiringForMorphisms( kC, leading_coeff_g, PreComposeList( kC, [ l_leading_morph_g, g, r_leading_morph_g ] ) ),
                MultiplyWithElementOfCommutativeSemiringForMorphisms( kC, leading_coeff_h, PreComposeList( kC, [ l_leading_morph_h, h, r_leading_morph_h ] ) ) );
    
    if with_certificate then
        return rec( morphism := relation,
                    terms := [ [ leading_coeff_g, l_leading_morph_g, 1, r_leading_morph_g ],
                               [ -leading_coeff_h, l_leading_morph_h, 2, r_leading_morph_h ] ] );
    fi;
    return relation;
end );

InstallOtherMethod( NewRelation,
        [ IsLinearClosure, IsLinearClosureMorphism, IsLinearClosureMorphism, IsDenseList ],
  function ( kC, g, h, overlap_coeffs )
    return FP_LINEAR_CATEGORIES_NEW_RELATION( kC, g, h, overlap_coeffs, false );
end );

# Substitute witnesses for relations into a contextual linear combination.
BindGlobal( "FP_LINEAR_CATEGORIES_EXPAND_CERTIFICATE",
  function ( kC, terms, certificates )
    return Concatenation( List( terms, t -> List( certificates[t[3]], s ->
        [ t[1] * s[1], PreCompose( kC, t[2], s[2] ), s[3], PreCompose( kC, s[4], t[4] ) ] ) ) );
end );

# Both public operations use the same completion loop. Witnesses are optional.
BindGlobal( "FP_LINEAR_CATEGORIES_GROEBNER_BASIS",
  function ( kC, relations, with_certificates )
    local C, gb, certificates, original_indices, indices, rels, i, g, c,
          new_relations, entry, reduction, terms;

    C := UnderlyingCategory( kC );
    original_indices := Filtered( [ 1 .. Length( relations ) ],
                                 i -> not IsZeroForMorphisms( kC, relations[i] ) );
    gb := relations{original_indices};
    for g in gb do
        FP_LINEAR_CATEGORIES_INVERSE_OF_UNIT_LEADING_COEFFICIENT( kC, CoefficientsList( g )[1] );
    od;
    if with_certificates then
        certificates := List( original_indices, i ->
            [ [ One( UnderlyingRing( kC ) ), IdentityMorphism( kC, Source( relations[i] ) ),
                i, IdentityMorphism( kC, Target( relations[i] ) ) ] ] );
    fi;

    new_relations := function ( indices )
        local result, pair, overlap, entry;
        result := [];
        for pair in indices do
            for overlap in OverlappingCoefficients( C, SupportMorphisms( gb[pair[1]] )[1],
                                                       SupportMorphisms( gb[pair[2]] )[1] ) do
                entry := FP_LINEAR_CATEGORIES_NEW_RELATION( kC, gb[pair[1]], gb[pair[2]], overlap, with_certificates );
                if with_certificates then
                    entry.terms := FP_LINEAR_CATEGORIES_EXPAND_CERTIFICATE( kC, entry.terms, certificates{pair} );
                fi;
                Add( result, entry );
            od;
        od;
        return result;
    end;

    indices := UnorderedTuples( [ 1 .. Length( gb ) ], 2 );
    rels := new_relations( indices );
    i := 1;
    while i <= Length( rels ) do
        entry := rels[i];
        if with_certificates then
            g := entry.morphism;
        else
            g := entry;
        fi;
        if not IsZeroForMorphisms( kC, g ) then
            if with_certificates then
                reduction := ReductionOfMorphismWithCertificate( kC, g, gb );
                g := reduction.remainder;
            else
                g := ReductionOfMorphism( kC, g, gb );
            fi;
            if not IsZeroForMorphisms( kC, g ) then
                c := FP_LINEAR_CATEGORIES_INVERSE_OF_UNIT_LEADING_COEFFICIENT( kC, CoefficientsList( g )[1] );
                if with_certificates then
                    terms := FP_LINEAR_CATEGORIES_EXPAND_CERTIFICATE( kC, reduction.terms, certificates );
                    terms := Concatenation( entry.terms, List( terms, t -> [ -t[1], t[2], t[3], t[4] ] ) );
                    Add( certificates, List( terms, t -> [ c * t[1], t[2], t[3], t[4] ] ) );
                fi;
                Add( gb, c * g );
                Append( rels, new_relations( List( [ 1 .. Length( gb ) ], j -> [ j, Length( gb ) ] ) ) );
            fi;
        fi;
        i := i + 1;
    od;
    if with_certificates then
        return rec( basis := gb, certificates := certificates );
    fi;
    return gb;
end );

InstallMethod( GroebnerBasis, [ IsLinearClosure, IsDenseList ],
  function ( kC, relations )
    return FP_LINEAR_CATEGORIES_GROEBNER_BASIS( kC, relations, false );
end );

InstallMethod( GroebnerBasisWithCertificates, [ IsLinearClosure, IsDenseList ],
  function ( kC, relations )
    return FP_LINEAR_CATEGORIES_GROEBNER_BASIS( kC, relations, true );
end );

##
InstallMethod( ReducedGroebnerBasisWithGivenGroebnerBasis,
            [ IsLinearClosure, IsDenseList ],
  
  function ( kC, gb )
    local reduced_gb, i, r;
    
    reduced_gb := List( Filtered( gb, g -> not IsZeroForMorphisms( kC, g ) ),
                       g -> MultiplyWithElementOfCommutativeSemiringForMorphisms( kC, FP_LINEAR_CATEGORIES_INVERSE_OF_UNIT_LEADING_COEFFICIENT( kC, CoefficientsList( g )[1] ), g ) );
    
    i := 1;
    
    while i <= Length( reduced_gb ) do
      
      r := ReductionOfMorphism( kC, reduced_gb[i], reduced_gb{Concatenation( [ 1 .. i - 1 ], [ i + 1 .. Length( reduced_gb ) ] )} );
      
      if IsZeroForMorphisms( kC, r ) then
          
          Remove( reduced_gb, i );
          
      elif not IsEqualForMorphisms( kC, r, reduced_gb[i] ) then
          
          reduced_gb[i] := MultiplyWithElementOfCommutativeSemiringForMorphisms( kC, FP_LINEAR_CATEGORIES_INVERSE_OF_UNIT_LEADING_COEFFICIENT( kC, CoefficientsList( r )[1] ), r );
          
          i := 1;
          
      else
          
          i := i + 1;
          
      fi;
      
    od;
    
    return reduced_gb;
    
end );

##
InstallMethod( ReducedGroebnerBasis,
          [ IsLinearClosure, IsDenseList ],
  
  function ( kC, relations )
    
    return ReducedGroebnerBasisWithGivenGroebnerBasis( kC, GroebnerBasis( kC, relations ) );
    
end );

InstallMethod( EqualityCertificateForMorphisms,
        [ IsLinearClosure, IsLinearClosureMorphism, IsLinearClosureMorphism, IsDenseList ],
  function ( kC, f, g, relations )
    local data, reduction;
    if not IsEqualForObjects( kC, Source( f ), Source( g ) ) or
       not IsEqualForObjects( kC, Target( f ), Target( g ) ) then
        Error( "equality certificates require parallel morphisms" );
    fi;
    if IsEqualForMorphisms( kC, f, g ) then
        return rec( terms := [] );
    fi;
    data := GroebnerBasisWithCertificates( kC, relations );
    reduction := ReductionOfMorphismWithCertificate( kC, SubtractionForMorphisms( kC, f, g ), data.basis );
    if not IsZeroForMorphisms( kC, reduction.remainder ) then
        return fail;
    fi;
    return rec( terms := FP_LINEAR_CATEGORIES_EXPAND_CERTIFICATE( kC, reduction.terms, data.certificates ) );
end );

InstallMethod( VerifyEqualityCertificateForMorphisms,
        [ IsLinearClosure, IsLinearClosureMorphism, IsLinearClosureMorphism, IsDenseList, IsRecord ],
  function ( kC, f, g, relations, certificate )
    local sum, t, relation, C, valid_context;

    # A linear closure can store a path whose endpoints disagree with
    # those of the enclosing morphism. Check the path before composing.
    C := UnderlyingCategory( kC );
    valid_context := function ( h )
        local s, r;

        if not IsIdenticalObj( CapCategory( h ), kC ) or not IsWellDefinedForMorphisms( kC, h ) then
            return false;
        fi;
        s := ObjectDatum( kC, Source( h ) );
        r := ObjectDatum( kC, Target( h ) );
        return ForAll( SupportMorphisms( h ), p ->
            IsCapCategoryMorphism( p ) and IsIdenticalObj( CapCategory( p ), C ) and
            IsEqualForObjects( C, Source( p ), s ) and IsEqualForObjects( C, Target( p ), r ) and
            ( not IsPathCategory( C ) or
              ( MorphismLength( p ) = Length( MorphismIndices( p ) ) and
                ( MorphismLength( p ) > 0 or IsEqualForObjects( C, s, r ) ) and
                ForAll( MorphismIndices( p ), i -> IsPosInt( i ) and
                    i <= NumberOfMorphisms( UnderlyingQuiver( C ) ) ) ) ) and
            IsWellDefinedForMorphisms( C, p ) );
    end;

    if not IsEqualForObjects( kC, Source( f ), Source( g ) ) or
       not IsEqualForObjects( kC, Target( f ), Target( g ) ) or
       not IsBound( certificate.terms ) or not IsDenseList( certificate.terms ) then
        return false;
    fi;
    sum := ZeroMorphism( kC, Source( f ), Target( f ) );
    for t in certificate.terms do
        if not IsDenseList( t ) or Length( t ) <> 4 or
           not IsInt( t[3] ) or t[3] < 1 or t[3] > Length( relations ) or
           not IsLinearClosureMorphism( t[2] ) or not IsLinearClosureMorphism( t[4] ) or
           not t[1] in UnderlyingRing( kC ) then
            return false;
        fi;
        relation := relations[t[3]];
        if not valid_context( t[2] ) or not valid_context( t[4] ) or
           not IsEqualForObjects( kC, Source( t[2] ), Source( f ) ) or
           not IsEqualForObjects( kC, Target( t[2] ), Source( relation ) ) or
           not IsEqualForObjects( kC, Source( t[4] ), Target( relation ) ) or
           not IsEqualForObjects( kC, Target( t[4] ), Target( f ) ) then
            return false;
        fi;
        sum := AdditionForMorphisms( kC, sum,
            MultiplyWithElementOfCommutativeSemiringForMorphisms( kC, t[1], PreComposeList( kC, [ t[2], relation, t[4] ] ) ) );
    od;
    return IsEqualForMorphisms( kC, SubtractionForMorphisms( kC, f, g ), sum );
end );

InstallMethod( EqualityCertificateForMorphisms,
        [ IsQuotientCategoryOfLinearClosureOfPathCategory, IsMorphismInQuotientCategoryOfLinearClosureOfPathCategory, IsMorphismInQuotientCategoryOfLinearClosureOfPathCategory ],
  function ( Q, f, g )
    return EqualityCertificateForMorphisms( AmbientCategory( Q ), MorphismDatum( Q, f ), MorphismDatum( Q, g ), DefiningRelations( Q ) );
end );

InstallMethod( VerifyEqualityCertificateForMorphisms,
        [ IsQuotientCategoryOfLinearClosureOfPathCategory, IsMorphismInQuotientCategoryOfLinearClosureOfPathCategory, IsMorphismInQuotientCategoryOfLinearClosureOfPathCategory, IsRecord ],
  function ( Q, f, g, certificate )
    return VerifyEqualityCertificateForMorphisms( AmbientCategory( Q ), MorphismDatum( Q, f ), MorphismDatum( Q, g ), DefiningRelations( Q ), certificate );
end );
