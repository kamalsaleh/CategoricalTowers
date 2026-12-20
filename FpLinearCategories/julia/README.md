# Optional Hecke backend for rational endomorphism algebras

No installation or startup command is needed to use the GAP methods.
Call `KrullSchmidtDecompositionOfObjectOrFail( C, X )` as usual.
For rational endomorphism algebras, GAP can additionally use Hecke
to certify cases that would otherwise return `fail`.

When a computation first needs the backend, GAP looks for `julia` on
PATH. It uses Julia's version-specific default environment (`@v#.#`)
with startup files disabled. This requires GAP's IO package, Julia 1.11
or later and Hecke 0.41.4 or later in the 0.41 series. Missing dependencies
or a startup timeout leave the GAP methods available. Discovery happens
once per session. Computations never install packages.

## Optional setup from GAP

If Julia is installed but Hecke is missing, run the following explicitly.
This can download packages and modifies Julia's default environment.
It asks Julia to preserve existing dependency versions. A conflict can
cause installation to fail. The command starts the worker on success.

```gap
LoadPackage( "FpLinearCategories" );;
InstallHeckeForFpLinearCategories();
```

To use only GAP, call `StopHeckeForFpLinearCategories();` before the
first computation. This also stops a running worker and disables further
automatic attempts. To retry after installation or a timeout, call
`StartHeckeForFpLinearCategories( "julia" );` explicitly. Startup returns
`true` or `fail`. It waits up to 60 seconds by default. Allow more time
with `StartHeckeForFpLinearCategories( "julia" : HeckeStartupTimeout := 180 );`.

## Development and CI

To use an isolated environment, instantiate it once from the repository root.
Keep the generated local manifest to reproduce the dependency versions.

```sh
julia --project=FpLinearCategories/julia -e 'using Pkg; Pkg.instantiate()'
```

Select that directory explicitly before computing. Stop any running
worker before switching environments. The executable can be an absolute path.

```gap
LoadPackage( "FpLinearCategories" );;
StartHeckeForFpLinearCategories( "julia" : JuliaProject := "FpLinearCategories/julia" );
```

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
julia --startup-file=no --project=@v#.# FpLinearCategories/tst/julia/runtests.jl
gap -q -A FunctorCategories/tst/Hecke.g
```

The optional GAP test needs FunctorCategories and Julia on PATH. It checks
the three-arrow example over Q with a quaternion division factor over
Q(sqrt(-7)), including both splitting identities. The ordinary GAP test
suites use the available methods and require no Julia.
In a fresh session without Julia or Hecke run
`gap -q -A FpLinearCategories/tst/HeckeFallback.g` to check native fallback.
