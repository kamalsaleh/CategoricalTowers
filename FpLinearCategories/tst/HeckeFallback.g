# SPDX-License-Identifier: GPL-2.0-or-later
# Run in a fresh GAP process without Julia or without Hecke.
LoadPackage( "FpLinearCategories", false );;
Assert( 0, not FP_LINEAR_HECKE.attempted );
matrices := [ IdentityMat( 2 ), [ [ 0, 0 ], [ 0, 1 ] ] ];;
Assert( 0, FP_LINEAR_IS_LOCAL_MATRIX_ALGEBRA( matrices * One( GF( 3 ) ), GF( 3 ) ) = false );
Assert( 0, FP_LINEAR_IS_LOCAL_MATRIX_ALGEBRA( [ [ [ 1 ] ] ], Rationals ) = true );
Assert( 0, not FP_LINEAR_HECKE.attempted );
Assert( 0, FP_LINEAR_IS_LOCAL_MATRIX_ALGEBRA( matrices, Rationals : HeckeStartupTimeout := 1 ) = false );
Assert( 0, FP_LINEAR_HECKE.attempted and FP_LINEAR_HECKE.worker = fail );
Assert( 0, FP_LINEAR_IS_LOCAL_MATRIX_ALGEBRA( matrices, Rationals ) = false );
Print( "PASS native GAP fallback\n" );
