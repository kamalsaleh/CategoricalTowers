# Optional Hecke backend for rational endomorphism algebras

If Hecke 0.41.4 or later in the 0.41 series is already installed in
Julia's version-specific default environment, you can use it directly.
This selects `@v#.#` even if JULIA_PROJECT is set. The caller manages
compatibility in this mode. Stop an existing worker before switching.

```gap
LoadPackage( "FunctorCategories" );;
StartHeckeForFpLinearCategories( "julia" : UseDefaultJuliaEnvironment := true );
```

Otherwise, use the dedicated environment. Run the following once from
the CategoricalTowers repository root. Julia resolves a local manifest
for the installed Julia version. Keep it locally to reproduce a run.

The project was tested with Julia 1.11.9 and Hecke 0.41.5 on Linux.
Julia and GAP must use the same Julia depot. The GAP package IO supplies
the pipes. The worker does not install dependencies or download code.

```sh
julia --project=FpLinearCategories/Hecke -e 'using Pkg; Pkg.instantiate()'
```

Start the worker before constructing the category in a fresh GAP process.
The argument can also be the full path to the Julia executable.

```gap
LoadPackage( "FpLinearCategories" );
StartHeckeForFpLinearCategories( "julia" );
# Construct objects and call the usual CAP operations here.
StopHeckeForFpLinearCategories();
```

Startup returns true on success and fail if the worker is unavailable.
Startup waits up to 60 seconds for the greeting. If it times out, run
`julia --startup-file=no --project=FpLinearCategories/Hecke -e 'using Pkg; Pkg.instantiate(); Pkg.precompile(); using Hecke'`
from the repository root to see compilation progress and errors. Retry with
`StartHeckeForFpLinearCategories( "julia" : HeckeStartupTimeout := 180 );`
if more time is needed. This timeout only applies to startup.

A single Julia process serves subsequent requests in this GAP session.
The first computation includes Julia compilation. Starting or stopping
the worker preserves cached attributes and existing CAP derivations.
Use a fresh session to compare backends on the same inputs.

## Scope

GAP supplies the multiplication table in the external Hom basis as exact
rationals. The worker uses Hecke for the Jacobson radical, semisimple
quotient, decomposition, Schur indices, linear algebra and polynomial CRT.
The operation SchurIndexOfSimpleComponent sends a simple algebra directly.
Locality asks whether the semisimple quotient is a single division ring.

For a simple block of degree d and index s, primitive idempotents have
regular rank dim(B)/(d/s). The search first compresses basis vectors into
the current corner. If necessary it applies LLL to the lattice generated
by all basis products, with the Frobenius metric of regular multiplication.
For a singular witness x in pBp of strictly smaller positive rank than p,
solve xyx=x and take xyp. This splits p into two nonzero orthogonal pieces.
The candidate list is bounded. An inconclusive search gives GAP the
opportunity to use its existing methods, which may take a long time.

Distinct integer labels on the quotient projectors give a single element
whose minimal polynomial has powers of distinct linear factors. CRT with
these powers lifts the family simultaneously. Julia verifies the images,
ranks and projector identities. GAP independently checks idempotency,
orthogonality and completeness in the regular representation, then converts
coefficient rows to morphisms. CAP retains responsibility for splitting
these morphisms. Empty objects and finite fields stay in GAP.

Starting this backend does not change CanCompute. Use
KrullSchmidtDecompositionOfObjectOrFail where only a partial method exists.
A worker exception or invalid response is reported as an error. A search
miss alone says nothing about indecomposability.

## Tests

```sh
julia --project=FpLinearCategories/Hecke FpLinearCategories/Hecke/runtests.jl
gap -q -A FunctorCategories/tst/Hecke.g
```

The optional GAP test needs FunctorCategories and Julia on PATH. It checks
the three-arrow example over Q with a quaternion division factor over
Q(sqrt(-7)), including both splitting identities. The ordinary GAP test
suites use the default backend and require no Julia.
