# SPDX-License-Identifier: GPL-2.0-or-later
gap> LoadPackage( "FunctorCategories", false );;
gap> START_TEST( "QuaternionYoneda.tst" );
gap> ReadPackage( "FunctorCategories", "examples/QuaternionYoneda.g" );;
gap> RankMat( List( classes, h -> CoefficientsOfMorphism( PB, h ) ) );
4
gap> RankMat( List( classes, h -> CoefficientsOfMorphism( PA, transport( h ) ) ) );
4
gap> IsCongruentForMorphisms( PB, product( small, qi, qj ), qk ) and
>     IsCongruentForMorphisms( PB, product( small, qj, qi ), -qk );
true
gap> ForAll( classes{[2..4]}, h -> IsCongruentForMorphisms( PB, product( small, h, h ), -IdentityMorphism( S ) ) );
true
gap> ForAll( Cartesian( classes, classes ), compatible );
true
gap> IsCongruentForMorphisms( PB, YonedaProductOfPeriodicExtensions( small, qi, 0, qj, 2 ), qk );
true

# Retain both lifts and the induced maps on the periodic syzygies.
gap> steps := ListWithIdenticalEntries( 2, [ small.inclusion, small.projection ] );;
gap> cert := YonedaProductWithGivenProjectiveResolutionSteps( PB, qi, qj, steps, steps );;
gap> Length( cert ) = 5 and IsCongruentForMorphisms( PB, Last( cert ), qk );
true
gap> ForAll( [1,3], r -> IsCongruentForMorphisms( PB,
>     PreCompose( PB, cert[r], small.projection ),
>     PreCompose( PB, small.projection, Concatenation( [qi], cert )[r] ) ) and
>     IsCongruentForMorphisms( PB, PreCompose( PB, small.inclusion, cert[r] ),
>     PreCompose( PB, cert[r+1], small.inclusion ) ) );
true

# Compare the entire multiplication table with the Hamilton table.
gap> table := [ [ 1, 2, 3, 4 ], [ 2,-1, 4,-3 ], [ 3,-4,-1, 2 ], [ 4, 3,-2,-1 ] ];;
gap> ForAll( Cartesian( [1..4], [1..4] ), pair ->
>     IsCongruentForMorphisms( PB, product( small, classes[pair[1]], classes[pair[2]] ),
>         SignInt( table[pair[1]][pair[2]] ) * classes[AbsInt( table[pair[1]][pair[2]] )] ) );
true
gap> STOP_TEST( "QuaternionYoneda.tst", 1 );
