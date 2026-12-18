# SPDX-License-Identifier: GPL-2.0-or-later
#! @Chapter Algebroids from data tables
#! @Section Morita equivalence

#! @Description
#!  Return a basic algebroid Morita equivalent to <A>A</A>. Split each
#!  representable into indecomposable projectives and keep one representative
#!  of each isomorphism class. Zero objects contribute no summands.
#!  For each representative $e_i:X_i\to X_i$, take $P_i=(X_i,e_i)$
#!  in the idempotent completion of $A$. The new data tables describe
#!  the full subcategory on the $P_i$, with morphism spaces
#!  $B(i,j)\cong e_j\circ A(X_i,X_j)\circ e_i$.
#!  An already basic algebroid is returned unchanged.
#!  The decomposition uses internal finite fields or the rationals. It can
#!  be expensive if a splitting element has to be found by enumeration.
#!  An undecided locality test is never taken as evidence of primitivity.
#! @Arguments A
#! @Returns an algebroid from data tables
DeclareAttribute( "BasicAlgebroid", IsFpAlgebroidFromDataTables );

DeclareAttribute( "FP_LINEAR_MORITA_DATA", IsFpAlgebroidFromDataTables );

#! @Description
#!  Send each vertex of <A>A</A> to the formal direct sum of its indecomposable
#!  summands in the additive closure of <C>BasicAlgebroid( A )</C>.
#! @Arguments A
#! @Returns a CAP functor
DeclareAttribute( "FunctorToAdditiveClosureOfBasicAlgebroid", IsFpAlgebroidFromDataTables );

#! @Description
#!  Return the fully faithful functor from <C>BasicAlgebroid( A )</C>
#!  to <C>IdempotentCompletion( A )</C> sending each vertex to its
#!  chosen primitive summand. For an already basic algebroid this is
#!  the canonical embedding into its idempotent completion.
#! @Arguments A
#! @Returns a CAP functor
DeclareAttribute( "EmbeddingFunctorOfBasicAlgebroidIntoIdempotentCompletion", IsFpAlgebroidFromDataTables );
