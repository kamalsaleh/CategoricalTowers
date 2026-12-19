# SPDX-License-Identifier: GPL-2.0-or-later
# Both algebras are Frobenius. The unique indecomposable projective
# is also an injective cogenerator. Fix the given sequence at the simple.
LoadPackage( "StableCategories", false );;
LoadPackage( "FunctorCategories", false );;
ReadPackage( "FunctorCategories", "examples/QuaternionYoneda.g" );;

# w identifies the actual stable syzygy with the chosen simple.
# In degree two compare Omega(alpha_f) followed by alpha_g with
# Omega(w) followed by the periodic representative of the product.
stableCheck := function ( C, data, generators )
    local incl, proj, st, obj, w, alpha, shift, multiply, compare, pairs;
    incl := data.inclusion;
    proj := data.projection;
    st := StableCategoryFromPeriodicGenerator( data );
    obj := Range( proj ) / st;
    Assert( 0, IsZeroForMorphisms( st, IdentityMorphism( Source( proj ) ) / st ) );
    w := LiftAlongMonomorphism( C, incl, KernelEmbedding( C, proj ) ) / st;
    alpha := h -> PreCompose( st, w, h / st );
    shift := InverseShiftOfMorphism;
    multiply := { a, b } -> PreCompose( st, shift( alpha( a ) ), alpha( b ) );
    compare := pair -> IsCongruentForMorphisms( st, multiply( pair[1], pair[2] ),
        PreCompose( st, shift( w ), alpha( product( data, pair[1], pair[2] ) ) ) );
    pairs := Cartesian( generators, generators );
    Assert( 0, ForAll( pairs, pair -> not IsZeroForMorphisms( st, multiply( pair[1], pair[2] ) ) ) );
    return [ Length( BasisOfExternalHom( st, InverseShiftOfObject( obj ), obj ) ),
             Length( BasisOfExternalHom( st, ShiftOfObjectByInteger( obj, -2 ), obj ) ),
             ForAll( pairs, compare ) ];
end;;
stableB := stableCheck( PB, small, classes );;
stableA := stableCheck( PA, large, List( classes, transport ) );;
Assert( 0, stableB = [ 4, 4, true ] and stableA = stableB );
