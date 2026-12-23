# SPDX-License-Identifier: GPL-2.0-or-later
# LazyCategories: Construct an equivalent lazy category out of a CAP category
#
# Declarations
#

#! @Chapter Create lazy hulls of a category

####################################
#
#! @Section Info class
#
####################################

DeclareInfoClass( "InfoLazyCategory" );

####################################
#
#! @Section GAP categories
#
####################################

#! @Description
#!  The &GAP; category of a lazy category.
DeclareCategory( "IsLazyCategory",
        IsCapCategory );

#! @Description
#!  The &GAP; category of cells in a lazy category.
DeclareCategory( "IsCellInLazyCategory",
        IsCapCategoryCell );

#! @Description
#!  The &GAP; category of objects in a lazy category.
DeclareCategory( "IsObjectInLazyCategory",
        FilterIntersection( IsCapCategoryObject, IsCellInLazyCategory ) );

#! @Description
#!  The &GAP; category of morphisms in a lazy category.
DeclareCategory( "IsMorphismInLazyCategory",
        FilterIntersection( IsCapCategoryMorphism, IsCellInLazyCategory ) );

####################################
#
#! @Section Attributes
#
####################################

#!
DeclareAttribute( "UnderlyingCategory",
        IsLazyCategory );

#!
DeclareAttribute( "GenesisOfCell",
        IsCellInLazyCategory );

# Do not turn GenesisOfCellOperation into an attribute
# for InfoOfObject to stay readable
#!
DeclareOperation( "GenesisOfCellOperation",
        [ IsCellInLazyCategory ] );

# Do not turn GenesisOfCellArguments into an attribute
# for InfoOfObject to stay readable
#!
DeclareOperation( "GenesisOfCellArguments",
        [ IsCellInLazyCategory ] );

#!
DeclareAttribute( "ListOfEvaluationNodes",
        IsCellInLazyCategory );

#!
DeclareAttribute( "DigraphOfEvaluation",
        IsCellInLazyCategory );

#!
DeclareGlobalFunction( "_EvaluationOfCell" );

#!
DeclareAttribute( "EvaluatedCell",
        IsCellInLazyCategory );

####################################
#
#! @Section Constructors
#
####################################

DeclareOperation( "AsObjectInLazyCategory",
                  [ IsLazyCategory, IsCapCategoryObject ] );

DeclareOperation( "AsObjectInLazyCategory",
                  [ IsLazyCategory, IsString, IsList ] );

DeclareOperation( "AsMorphismInLazyCategory",
                  [ IsLazyCategory, IsCapCategoryMorphism ] );

DeclareOperation( "AsMorphismInLazyCategory",
                  [ IsObjectInLazyCategory, IsCapCategoryMorphism, IsObjectInLazyCategory ] );

DeclareOperation( "AsMorphismInLazyCategory",
                  [ IsObjectInLazyCategory, IsString, IsList, IsObjectInLazyCategory ] );

#= comment for Julia
#!
DeclareOperation( "\/",
                [ IsCapCategoryCell, IsLazyCategory ] );
# =#

#!
#! With <C>optimize := 0</C>, the optional <C>operation_basis</C> list of names
#! restricts forwarded operations. CAP can still derive other operations.
DeclareOperation( "LazyCategory",
                  [ IsCapCategory ] );

#!
DeclareOperation( "EmbeddingFunctorOfUnderlyingCategory",
                  [ IsCapCategory ] );

####################################
#
#! @Section Operations
#
####################################

# Use the attribute setter shared with QPA2 and AutoDoc in either load order.
#! @Description
#! A display label for a lazy cell. Use <C>SetLabel</C> to change it.
DeclareAttribute( "Label", IsCellInLazyCategory );

#!
DeclareOperation( "GetLabel",
                [ IsCapCategoryCell ] );

#!
DeclareOperation( "IsEqualForCells",
                  [ IsObject, IsObject ] );

#!
DeclareOperation( "Visualize",
                  [ IsCellInLazyCategory ] );

####################################
#
#! @Section Tools
#
####################################

DeclareGlobalFunction( "AreEqualForLazyCells" );

DeclareOperation( "PositionsOfParentsOfALazyCell",
        [ IsList, IsCellInLazyCategory ] );

DeclareOperation( "PositionsOfParentsOfALazyCell",
        [ IsList, IsList ] );
