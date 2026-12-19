# SPDX-License-Identifier: GPL-2.0-or-later
#! @Chapter Category of presheaves of a finitely presented (linear) category
#! @Section Attributes

#! @Description
#!  For $B=$<C>BasicAlgebroid( A )</C>, return the equivalence $F$ from
#!  <C>PreSheaves( A )</C> to <C>PreSheaves( B )</C>. At the vertex
#!  represented by a primitive idempotent $e$, the value of $F(M)$ is
#!  the image of $M(e)$. Natural transformations restrict to these images.
#!  The hypotheses on the field are those of <C>BasicAlgebroid</C>.
#! @Arguments A
#! @Returns a CAP functor
DeclareAttribute( "MoritaEquivalenceToPreSheavesOfBasicAlgebroid", IsFpAlgebroidFromDataTables );

#! @Description
#!  Return the quasi-inverse $G$ from <C>PreSheaves( BasicAlgebroid( A ) )</C>
#!  to <C>PreSheaves( A )</C>. Extend a presheaf to direct sums and
#!  precompose with <C>FunctorToAdditiveClosureOfBasicAlgebroid( A )</C>.
#!  Both functors use the default categories of rows and are identity
#!  functors when <C>BasicAlgebroid( A )</C> is identical to <A>A</A>.
#! @Arguments A
#! @Returns a CAP functor
DeclareAttribute( "MoritaEquivalenceFromPreSheavesOfBasicAlgebroid", IsFpAlgebroidFromDataTables );

#! @Description
#!  Return the natural isomorphism from the identity on
#!  <C>PreSheaves( A )</C> to $G F$ induced by the chosen decompositions.
#! @Arguments A
#! @Returns a CAP natural transformation
DeclareAttribute( "UnitOfMoritaEquivalenceOfPreSheaves", IsFpAlgebroidFromDataTables );

#! @Description
#!  Return the natural isomorphism from $F G$ to the identity on
#!  <C>PreSheaves( BasicAlgebroid( A ) )</C>.
#! @Arguments A
#! @Returns a CAP natural transformation
DeclareAttribute( "CounitOfMoritaEquivalenceOfPreSheaves", IsFpAlgebroidFromDataTables );

DeclareAttribute( "FUNCTOR_CATEGORIES_MORITA_DATA", IsFpAlgebroidFromDataTables );

#! @Description
#!  Return the forward and backward functors, unit and counit together
#!  with inverse maps on Hom spaces. For $h:F(M)\to F(N)$ use
#!  <C>inverse_on_forward_hom( M, h, N )</C> to recover $M\to N$.
#!  For $h:G(P)\to G(Q)$ use <C>inverse_on_backward_hom( P, h, Q )</C>.
#!  These maps also work when the endomorphism division algebras
#!  of the simple modules are noncommutative.
#! @Arguments A
#! @Returns a record
DeclareAttribute( "MoritaEquivalenceOfPreSheaves", IsFpAlgebroidFromDataTables );

#! @InsertChunk QuaternionPreSheaves

#! @Description
#!  Lift the presheaf equivalence and both natural isomorphisms to
#!  homotopy categories of cochain complexes. Load the optional package
#!  <Package>HomotopyCategories</Package> before calling this attribute.
#! @Arguments A
#! @Returns a record with forward, backward, unit and counit
DeclareAttribute( "MoritaEquivalenceOfPreSheavesByCochains", IsFpAlgebroidFromDataTables );
