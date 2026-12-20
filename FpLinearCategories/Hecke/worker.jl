# SPDX-License-Identifier: GPL-2.0-or-later
# Check before import so an absent optional package exits quietly.
VERSION >= v"1.11" && Base.find_package("Hecke") !== nothing || exit(1)
using Hecke
v"0.41.4" <= pkgversion(Hecke) < v"0.42" || exit(1)
include("Projectors.jl")

function rational(s)
    a = split(s,'/')
    return QQ(parse(BigInt,a[1]),length(a)==1 ? 1 : parse(BigInt,a[2]))
end

# One line per request. GAP stores right multiplication by b_j in
# matrices[j], so the wire order is j, i, k. No evaluation of source.
function request(line)
    fields = split(line)
    op = fields[1]
    n = parse(Int,fields[2])
    @assert n > 0 && length(fields) == 2+n^3
    T = Array{QQFieldElem}(undef,n,n,n)
    pos = 2
    for j in 1:n, i in 1:n, k in 1:n
        T[i,j,k] = rational(fields[pos+=1])
    end
    A = structure_constant_algebra(QQ,T)
    if op == "index"
        return string(schur_index_over_center(A))
    elseif op == "local"
        return Projectors.local_ring(A) ? "1" : "0"
    end
    @assert op == "family"
    es = Projectors.family_or_nothing(A)
    es === nothing && return "miss"
    return join((string(numerator(c),"/",denominator(c)) for e in es for c in coefficients(e)), " ")
end

println("FPHecke1")
flush(stdout)
for line in eachline(stdin)
    try
        println(request(line))
    catch err
        showerror(stderr,err,catch_backtrace())
        println(stderr)
        println("error")
    end
    flush(stdout)
end
