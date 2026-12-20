# SPDX-License-Identifier: GPL-2.0-or-later
using Hecke, Random, Test
include(joinpath(@__DIR__, "..", "..", "julia", "Projectors.jl"))

# QuaternionMatrixUnits.tst in its original GAP basis.
function hamilton_matrices()
    u = identity_matrix(QQ,2)
    i = matrix(QQ,[0 1 0 0; -1 0 0 0; 0 0 0 -1; 0 0 1 0])
    j = matrix(QQ,[0 0 1 0; 0 0 0 1; -1 0 0 0; 0 -1 0 0])
    units = [u,matrix(QQ,[0 1;0 0]),matrix(QQ,[0 0;1 0]),matrix(QQ,[0 0;0 1])]
    return [kronecker_product(e,b) for e in units for b in (identity_matrix(QQ,4),i,j,i*j)]
end

function algebra(ms)
    n = length(ms)
    rows = matrix(QQ,n,length(ms[1]),reduce(vcat,[vec(Array(x)) for x in ms]))
    products = matrix(QQ,n*n,length(ms[1]),reduce(vcat,[vec(Array(x*y)) for x in ms for y in ms]))
    ok,coords = can_solve_with_solution(rows,products;side=:left)
    @assert ok
    return structure_constant_algebra(QQ,[coords[(i-1)*n+j,k] for i in 1:n,j in 1:n,k in 1:n])
end

@testset "Dense quaternion blocks" begin
    rng = MersenneTwister(20261219)
    ms = hamilton_matrices()
    for _ in 1:3
        P = matrix(QQ,[QQ(rand(rng,-5:5),rand(rng,1:5)) for i in 1:16,j in 1:16])
        A = algebra([sum(P[i,j]*ms[j] for j in 1:16) for i in 1:16])
        es = Projectors.family_or_nothing(A)
        @test length(es) == 2
        @test all(rank(representation_matrix(e)) == 8 for e in es)
        @test sum(es)==one(A) && iszero(es[1]*es[2]) && iszero(es[2]*es[1])
    end
end

@testset "A nonzero radical with non-idempotent representatives" begin
    I2 = identity_matrix(QQ,2)
    t = matrix(QQ,[0 1;0 0])
    ms = [kronecker_product(matrix(QQ,[Int(a==i && b==j) for a in 1:2,b in 1:2]),x)
          for i in 1:2 for j in 1:2 for x in (I2,t)]
    A = algebra(ms)
    J = radical(A)
    @test length(basis(J)) == 4
    Q,pi = quo(A,J)
    qs = Projectors.primitive_or_nothing(Q)
    @test length(qs) == 2
    reps = [pi\q + sum(basis(J)) for q in qs]
    @test any(x^2 != x for x in reps)
    es = Projectors.lift_representatives(A, reps)
    Projectors.check_family(A,es)
    @test all(q in pi.(es) for q in qs)
    @test length(Projectors.family_or_nothing(A)) == 2
end
