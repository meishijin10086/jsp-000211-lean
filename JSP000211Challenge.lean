module

public import Mathlib

/-!
# JSP-000211 / Erdős Problem #240 — Statement of Record (`Challenge`)

Statement-of-record module for **Erdős Problem #240** (prime-generated integer gaps,
Tijdeman 1973 & Pólya 1918). Definitions (`Erdos675.composedOf`, `Erdos240.a`) and
the three problem theorems (`erdos_240`, `erdos_240.variants.tijdeman_epsilon`,
`erdos_240.variants.finite`) derive from `FormalConjectures/ErdosProblems/240.lean`
and `675.lean`, accompanied by the standalone real-variable Baker (1966) linear forms
in logarithms lower bound `Erdos240.baker_rational_primes`.

Each theorem body in this Challenge file is a deliberate `sorry` placeholder verified
against the zero-`sorry` `JSP000211Solution` module by Comparator.
-/

@[expose] public section

open Filter Asymptotics Finset Polynomial

namespace Erdos675

/-- `composedOf P` is the set of positive integers all of whose prime factors lie in `P`. It contains `1`. -/
def composedOf (P : Set ℕ) : Set ℕ :=
  {m : ℕ | 0 < m ∧ ∀ p : ℕ, p.Prime → p ∣ m → p ∈ P}

end Erdos675

namespace Erdos240

/-- `a P i` is the `i`-th smallest element of `Erdos675.composedOf P`, counting from index `0`. -/
noncomputable def a (P : Set ℕ) (i : ℕ) : ℕ :=
  Nat.nth (· ∈ Erdos675.composedOf P) i

theorem baker_rational_primes (n : ℕ) (hn : 2 ≤ n) :
    ∃ C : ℝ, ∃ E : ℕ, 0 < C ∧ 1 ≤ E ∧
      ∀ (p : Fin n → ℕ) (_hp_pr : ∀ j, (p j).Prime) (_hp_inj : Function.Injective p)
        (H : ℝ) (_hH : ∀ j, (p j : ℝ) ≤ H) (_hH2 : 2 ≤ H)
        (b : Fin n → ℤ) (B : ℝ) (_hB : ∀ j, |(b j : ℝ)| ≤ B) (_hB2 : 2 ≤ B),
        let Λ : ℝ := ∑ j : Fin n, (b j : ℝ) * Real.log (p j : ℝ)
        Λ ≠ 0 →
        Real.exp (-C * (Real.log H) ^ E * (Real.log B) ^ E) ≤ |Λ| := by
  sorry

theorem erdos_240.variants.finite {P : Set ℕ} (hP : P.Finite) (hne : P.Nonempty)
    (hpr : P ⊆ {p : ℕ | p.Prime}) :
    Tendsto (fun i ↦ a P (i + 1) - a P i) atTop atTop := by
  sorry

theorem erdos_240.variants.tijdeman_epsilon (ε : ℝ) (hε : 0 < ε) :
    ∃ P : Set ℕ, P.Infinite ∧ P ⊆ {p : ℕ | p.Prime} ∧
      (fun i ↦ (a P i : ℝ) ^ (1 - ε)) =O[atTop] (fun i ↦ ((a P (i + 1) - a P i : ℕ) : ℝ)) := by
  sorry

theorem erdos_240 :
    ∃ P : Set ℕ, P.Infinite ∧ P ⊆ {p : ℕ | p.Prime} ∧
      Tendsto (fun i ↦ a P (i + 1) - a P i) atTop atTop := by
  sorry

end Erdos240
