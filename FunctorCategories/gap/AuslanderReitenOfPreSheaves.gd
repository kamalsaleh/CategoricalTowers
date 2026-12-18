# SPDX-License-Identifier: GPL-2.0-or-later
#! @Chapter Category of presheaves of a finitely presented (linear) category
#! @Section Auslander-Reiten theory and extensions

#! @Description
#!  Return representatives of a basis of $\operatorname{Ext}^1(M,N)$.
#!  Each pair $[i,p]$ gives a short exact sequence
#!  $0\to N\xrightarrow{i}E\xrightarrow{p}M\to 0$.
#!  Push out the projective cover sequence along representatives in
#!  $\operatorname{Hom}(\Omega M,N)$ modulo maps extending to $P_0$.
#! @Arguments C, M, N
#! @Returns a list of pairs of morphisms
DeclareOperation( "BasisOfExtOneByProjectiveCover",
    [ IsPreSheafCategory, IsObjectInPreSheafCategory, IsObjectInPreSheafCategory ] );

#! @Description
#!  Compute $\dim_k\operatorname{Ext}^n(M,N)$ by dimension shifting.
#!  Degree zero gives the dimension of the external Hom. Positive
#!  degrees use only the first <A>n</A> projective covers.
#! @Arguments C, M, N, n
#! @Returns a nonnegative integer
DeclareOperation( "DimensionOfExtByProjectiveCovers",
    [ IsPreSheafCategory, IsObjectInPreSheafCategory, IsObjectInPreSheafCategory, IsInt ] );

#! @InsertChunk AuslanderReitenAndExt
