# JSP-000211 / Erdős Problem #240 — Lean 4 Formalization (Prime-Generated Integer Gaps / Tijdeman 1973 & Pólya 1918)

Clean-room, unconditional Lean 4 (`v4.36.0`) formalization of **JSP-000211** ([Erdős Problem #240](https://www.erdosproblems.com/240)), matching the verbatim definitions (`Erdos675.composedOf`, `Erdos240.a`) and target theorems from `FormalConjectures/ErdosProblems/240.lean`.

## Verified Target Theorems

| Theorem | Location | Description | Axioms |
| :--- | :--- | :--- | :--- |
| `Erdos240.erdos_240` | `JSP000211/Main.lean#L4022` | Tijdeman (1973) main theorem: existence of an infinite set of primes whose generated integers have gaps tending to infinity | `[propext, Classical.choice, Quot.sound]` |
| `Erdos240.erdos_240.variants.tijdeman_epsilon` | `JSP000211/Main.lean#L3877` | Tijdeman Theorem 7 (`ε`-quantitative gap growth) | `[propext, Classical.choice, Quot.sound]` |
| `Erdos240.erdos_240.variants.finite` | `JSP000211/Main.lean#L2923` | Pólya (1918): gaps tend to infinity for every finite nonempty set of primes | `[propext, Classical.choice, Quot.sound]` |
| `Erdos240.baker_rational_primes` | `JSP000211/Main.lean#L2763` | Self-contained real-variable Baker (1966) lower bound for linear forms in logarithms of rational primes | `[propext, Classical.choice, Quot.sound]` |

## Reproduction

Pinned to Lean `v4.36.0` (`lean-toolchain`) and Mathlib commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`:

```sh
lake exe cache get
lake build
lake env lean Check.lean
# On macOS (default 8 MB stack), run `ulimit -s 65520` first:
lake env leanchecker JSP000211.Main
```

## Attribution

- **Mathematical solvers**: R. Tijdeman (*On integers with many small prime factors*, Compositio Mathematica 26, 1973, 319–330) and G. Pólya (*Zur arithmetischen Untersuchung der Polynome*, Math. Z. 1, 1918, 143–148). Original problem posed by Paul Erdős (1961).
- **Lean 4 formalization author**: [`meishijin10086`](https://github.com/meishijin10086) (clean-room independent formalization developed with AI assistance from Google Gemini under the submitter's direction).

## License

Apache-2.0 (see [`LICENSE`](LICENSE)).

## Palomar Registry Layout (`palomar` branch)

This branch adds the Lean 4 `module` headers, `JSP000211Challenge.lean` (statement of record with deliberate `sorry` placeholders for Comparator), `JSP000211Solution.lean` (zero-`sorry` verified proof module), `comparator.json`, and `formalization.yaml`. All zero-`sorry` claims in this README refer specifically to the checked Solution proofs in `JSP000211/Main.lean` and `JSP000211Solution.lean`, whereas `JSP000211Challenge.lean` intentionally uses `sorry` as required by `leanprover/comparator`.
