# SPDX-License-Identifier: GPL-2.0-or-later

InstallMethod( LoewyLength,
        [ IsFpAlgebroidFromDataTables ],
  function ( A )
    # Each table of positive powers includes its first zero layer.
    if IsEmpty( PowerOfRadicalOfLinearCategory( A, 0 ) ) then
        return 0;
    fi;
    if IsSplitBasicAlgebroid( A ) then
        return Length( FP_LINEAR_CATEGORY_RADICAL_POWERS_OR_FAIL( A ) );
    fi;
    if FP_LINEAR_USE_GENERAL_RADICAL( A ) then
        return Length( FP_LINEAR_GENERAL_RADICAL_POWERS( A ) );
    fi;
    return Length( FP_LINEAR_PRIMITIVE_RADICAL_POWERS( A ) );
end );
