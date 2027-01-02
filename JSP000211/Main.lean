module

public import Mathlib

/-!
# JSP-000211 (Erdős Problem #240): Prime-Generated Integer Gaps (Tijdeman 1973 & Pólya 1918)

This file provides a 100% clean-room, unconditional Lean 4.36 formalization of:
1. Verbatim definitions from `FormalConjectures/ErdosProblems/675.lean` (`Erdos675.composedOf`)
   and `FormalConjectures/ErdosProblems/240.lean` (`Erdos240.a`).
2. Chebyshev's prime counting lower bound via `Nat.centralBinom`.
3. Siegel's Lemma for integer linear systems via pigeonhole.
4. Real-variable Hermite interpolation and iterated Rolle's theorem.
5. Baker's Theorem (1966) for linear forms in logarithms of rational primes (pure real-variable
   proof with explicit poly-logarithmic dependence on height `H` and coefficient bound `B`).
6. Pólya's Theorem (`Erdos240.erdos_240.variants.finite`).
7. Tijdeman's Theorem 7 (`Erdos240.erdos_240.variants.tijdeman_epsilon`) and the main theorem
   (`Erdos240.erdos_240`).

Zero `sorry`, zero `admit`, zero `native_decide`, strictly standard axioms.
-/

@[expose] public section

open Filter Asymptotics Finset Polynomial

/-! ## Section 1: Verbatim FormalConjectures Definitions -/

namespace Erdos675

/-- `composedOf P` is the set of positive integers all of whose prime factors lie in `P`
(a version of `Nat.factoredNumbers` for an arbitrary set `P`). It contains $1$. -/
def composedOf (P : Set ℕ) : Set ℕ :=
  {m : ℕ | 0 < m ∧ ∀ p : ℕ, p.Prime → p ∣ m → p ∈ P}

end Erdos675

namespace Erdos240

/-- `a P i` is the `i`-th smallest element of `Erdos675.composedOf P`, the positive integers all
of whose prime factors lie in `P`, counting from index `0`. So `a P 0 = 1`. -/
noncomputable def a (P : Set ℕ) (i : ℕ) : ℕ :=
  Nat.nth (· ∈ Erdos675.composedOf P) i

lemma one_mem_composedOf (P : Set ℕ) : 1 ∈ Erdos675.composedOf P :=
  ⟨Nat.one_pos, fun _ hp hdvd => absurd (Nat.dvd_one.mp hdvd) hp.ne_one⟩

lemma pow_mem_composedOf {P : Set ℕ} {p : ℕ} (hp : p.Prime) (hpP : p ∈ P) (k : ℕ) :
    p ^ k ∈ Erdos675.composedOf P := by
  refine ⟨pow_pos hp.pos k, fun q hq hdvd => ?_⟩
  have hqp : q ∣ p := hq.dvd_of_dvd_pow hdvd
  rcases (Nat.dvd_prime hp).mp hqp with h1 | rfl
  · exact absurd h1 hq.ne_one
  · exact hpP

lemma mul_mem_composedOf {P : Set ℕ} {x y : ℕ}
    (hx : x ∈ Erdos675.composedOf P) (hy : y ∈ Erdos675.composedOf P) :
    x * y ∈ Erdos675.composedOf P := by
  refine ⟨Nat.mul_pos hx.1 hy.1, fun q hq hdvd => ?_⟩
  rcases hq.dvd_mul.mp hdvd with h | h
  · exact hx.2 q hq h
  · exact hy.2 q hq h

lemma composedOf_infinite {P : Set ℕ} (hne : P.Nonempty) (hpr : P ⊆ {p : ℕ | p.Prime}) :
    (Erdos675.composedOf P).Infinite := by
  rcases hne with ⟨p, hpP⟩
  have hp : p.Prime := hpr hpP
  refine Set.Infinite.mono (s := Set.range (fun k : ℕ => p ^ k)) ?_ ?_
  · rintro _ ⟨k, rfl⟩
    exact pow_mem_composedOf hp hpP k
  · exact Set.infinite_range_of_injective (Nat.pow_right_injective hp.two_le)

lemma a_mem_composedOf {P : Set ℕ} (hne : P.Nonempty) (hpr : P ⊆ {p : ℕ | p.Prime}) (i : ℕ) :
    a P i ∈ Erdos675.composedOf P :=
  Nat.nth_mem_of_infinite (composedOf_infinite hne hpr) i

lemma a_strictMono {P : Set ℕ} (hne : P.Nonempty) (hpr : P ⊆ {p : ℕ | p.Prime}) :
    StrictMono (a P) :=
  Nat.nth_strictMono (composedOf_infinite hne hpr)

lemma a_tendsto_atTop {P : Set ℕ} (hne : P.Nonempty) (hpr : P ⊆ {p : ℕ | p.Prime}) :
    Tendsto (a P) atTop atTop :=
  (a_strictMono hne hpr).tendsto_atTop

/-! ## Section 2: Chebyshev Prime Counting Lower Bound -/

/-- Elementary Erdős–Chebyshev lower bound: for `n ≥ 4`, the number of primes in `[1, 2n]` is
at least `n / (2 * log (2n))`. -/
lemma card_primes_Icc_ge (n : ℕ) (hn : 4 ≤ n) :
    (n : ℝ) / (2 * Real.log (2 * n : ℝ)) ≤
      (((Finset.Icc 1 (2 * n)).filter Nat.Prime).card : ℝ) := by
  set Pset := (Finset.Icc 1 (2 * n)).filter Nat.Prime
  have h2n_pos : 0 < 2 * n := by omega
  have hcb_pos : 0 < Nat.centralBinom n := Nat.centralBinom_pos n
  have hcb_ne : Nat.centralBinom n ≠ 0 := hcb_pos.ne'
  -- Step 1: centralBinom n ≤ (2 * n) ^ Pset.card
  have hcb_le : Nat.centralBinom n ≤ (2 * n) ^ Pset.card := by
    have hprod := Nat.prod_factorization_pow_eq_self hcb_ne
    rw [← hprod, Finsupp.prod]
    have hsub : (Nat.centralBinom n).factorization.support ⊆ Pset := by
      intro p hp
      rw [Nat.support_factorization] at hp
      have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hp_dvd : p ∣ Nat.centralBinom n := Nat.dvd_of_mem_primeFactors hp
      have hp_le : p ≤ 2 * n := by
        have h1 := Nat.pow_factorization_choose_le (k := n) (p := p) h2n_pos
        have hpos_exp : 1 ≤ (Nat.centralBinom n).factorization p := by
          rw [Nat.centralBinom_eq_two_mul_choose] at *
          exact Nat.Prime.factorization_pos_of_dvd hp_pr hcb_ne hp_dvd
        calc p = p ^ 1 := (pow_one p).symm
          _ ≤ p ^ (Nat.centralBinom n).factorization p := Nat.pow_le_pow_right hp_pr.pos hpos_exp
          _ ≤ 2 * n := by rwa [Nat.centralBinom_eq_two_mul_choose]
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp_pr.one_le, hp_le⟩, hp_pr⟩
    calc ∏ p ∈ (Nat.centralBinom n).factorization.support,
            p ^ (Nat.centralBinom n).factorization p
        ≤ ∏ p ∈ (Nat.centralBinom n).factorization.support, (2 * n) := by
          apply Finset.prod_le_prod'
          intro p _
          rw [Nat.centralBinom_eq_two_mul_choose]
          exact Nat.pow_factorization_choose_le (k := n) (p := p) h2n_pos
      _ = (2 * n) ^ (Nat.centralBinom n).factorization.support.card := Finset.prod_const _
      _ ≤ (2 * n) ^ Pset.card := Nat.pow_le_pow_right h2n_pos (Finset.card_le_card hsub)
  -- Step 2: 4^n ≤ (2n + 1) * (2n)^Pset.card
  have h4_le : 4 ^ n ≤ (2 * n + 1) * (2 * n) ^ Pset.card :=
    le_trans (Nat.four_pow_le_two_mul_add_one_mul_centralBinom n)
      (Nat.mul_le_mul_left (2 * n + 1) hcb_le)
  -- Step 3: Take logs in ℝ
  have hlog2n_pos : 0 < Real.log (2 * n : ℝ) := by
    apply Real.log_pos
    have hnr : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * Real.log (2 * n : ℝ))]
  have h4_real : ((4 : ℝ) ^ n) ≤ (2 * (n : ℝ) + 1) * (2 * (n : ℝ)) ^ Pset.card := by
    exact_mod_cast h4_le
  have hlog_le : Real.log ((4 : ℝ) ^ n) ≤ Real.log ((2 * (n : ℝ) + 1) * (2 * (n : ℝ)) ^ Pset.card) :=
    Real.log_le_log (by positivity) h4_real
  rw [Real.log_pow, Real.log_mul (by positivity) (by positivity), Real.log_pow] at hlog_le
  -- Show n * log 4 - log (2n + 1) ≥ n / 2 (since log 4 > 1.38 and log(2n+1) ≤ 0.88 * n for n ≥ 4)
  have hlog4 : (1.3 : ℝ) ≤ Real.log 4 := by
    have h4eq : (4 : ℝ) = 2 ^ 2 := by norm_num
    rw [h4eq, Real.log_pow]
    have := Real.log_two_gt_d9
    linarith
  have hlog2n1 : Real.log (2 * (n : ℝ) + 1) ≤ (0.8 : ℝ) * (n : ℝ) := by
    -- log(2n+1) ≤ (2n+1)/4 - ... simpler: use Real.log_le_sub_one_of_pos on (2n+1)/4:
    -- log((2n+1)/4) ≤ (2n+1)/4 - 1, so log(2n+1) ≤ log 4 + (2n-3)/4
    have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (2 * (n : ℝ) + 1) / 4 by positivity)
    rw [Real.log_div (by positivity) (by positivity)] at h1
    have hlog4_lt : Real.log 4 < 1.4 := by
      have h4eq : (4 : ℝ) = 2 ^ 2 := by norm_num
      rw [h4eq, Real.log_pow]
      have := Real.log_two_lt_d9
      linarith
    have hn_r : (4 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hn_r : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have h_half : (0.5 : ℝ) * (n : ℝ) ≤ (Pset.card : ℝ) * Real.log (2 * (n : ℝ)) := by
    nlinarith
  linarith

/-! ## Section 3: Siegel's Lemma (Integer Matrix Pigeonhole) -/

/-- **Siegel's Lemma**: For an `R × N` integer matrix `A` with `2 * R ≤ N` and entries bounded by
`E ≥ 1`, there exists a nonzero vector `x : Fin N → ℤ` with `|x c| ≤ 2 * N * E` and
`∑ c, A r c * x c = 0` for all `r : Fin R`. -/
lemma siegel_lemma {R N : ℕ} (hRN : 2 * R ≤ N) (hN : 1 ≤ N)
    {E : ℕ} (hE : 1 ≤ E) (A : Fin R → Fin N → ℤ)
    (hA : ∀ r c, |A r c| ≤ (E : ℤ)) :
    ∃ x : Fin N → ℤ, x ≠ 0 ∧ (∀ c, |x c| ≤ (2 * N * E : ℤ)) ∧
      ∀ r, ∑ c : Fin N, A r c * x c = 0 := by
  classical
  set P : ℕ := 2 * N * E
  have hP_pos : 1 ≤ P := by
    have hNE : 1 ≤ N * E := Nat.mul_pos hN hE
    dsimp only [P]
    nlinarith
  set M : ℕ := N * E * P
  -- Map f : (Fin N → Fin (P + 1)) → (Fin R → Fin (2 * M + 1))
  let f : (Fin N → Fin (P + 1)) → (Fin R → Fin (2 * M + 1)) := fun y r =>
    ⟨((∑ c : Fin N, A r c * (y c : ℤ)) + (M : ℤ)).toNat, by
      have hsum_abs : |∑ c : Fin N, A r c * (y c : ℤ)| ≤ (M : ℤ) := by
        calc |∑ c : Fin N, A r c * (y c : ℤ)|
            ≤ ∑ c : Fin N, |A r c * (y c : ℤ)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _c : Fin N, ((E : ℤ) * (P : ℤ)) := by
            apply Finset.sum_le_sum
            intro c _
            rw [abs_mul]
            have hy_le : |(y c : ℤ)| ≤ (P : ℤ) := by
              rw [abs_of_nonneg (Nat.cast_nonneg _)]
              exact_mod_cast Nat.le_of_lt_succ (y c).isLt
            exact mul_le_mul (hA r c) hy_le (abs_nonneg _) (Nat.cast_nonneg _)
          _ = (M : ℤ) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            push_cast [M]; ring
      have hbounds := abs_le.mp hsum_abs
      omega⟩
  have hcard_lt' : Fintype.card (Fin R → Fin (2 * M + 1)) < Fintype.card (Fin N → Fin (P + 1)) := by
    simp only [Fintype.card_pi, Fintype.card_fin, Finset.prod_const, Finset.card_univ]
    by_cases hR0 : R = 0
    · subst hR0; simp only [pow_zero]
      exact one_lt_pow₀ (by omega) (by omega)
    · have hbase : 2 * M + 1 < (P + 1) ^ 2 := by
        have hM_eq : 2 * M = P * P := by dsimp only [M, P]; ring
        rw [hM_eq]; nlinarith
      calc (2 * M + 1) ^ R
          < ((P + 1) ^ 2) ^ R := Nat.pow_lt_pow_left hbase hR0
        _ = (P + 1) ^ (2 * R) := by rw [← pow_mul]
        _ ≤ (P + 1) ^ N := Nat.pow_le_pow_right (by omega) hRN
  rcases Fintype.exists_ne_map_eq_of_card_lt f hcard_lt' with ⟨y₁, y₂, hne, hfeq⟩
  refine ⟨fun c => (y₁ c : ℤ) - (y₂ c : ℤ), ?_, ?_, ?_⟩
  · intro h0
    apply hne
    funext c
    have hc : ((y₁ c).val : ℤ) - ((y₂ c).val : ℤ) = 0 := congrFun h0 c
    exact Fin.ext (by omega)
  · intro c
    have h1 : ((y₁ c).val : ℤ) ≤ (P : ℤ) := by exact_mod_cast Nat.le_of_lt_succ (y₁ c).isLt
    have h2 : ((y₂ c).val : ℤ) ≤ (P : ℤ) := by exact_mod_cast Nat.le_of_lt_succ (y₂ c).isLt
    dsimp only
    dsimp only [P] at h1 h2
    push_cast at h1 h2
    rw [abs_le]; constructor <;> omega
  · intro r
    have hr := congrArg (fun g => (g r).val) hfeq
    dsimp only [f] at hr
    have hsum_abs : ∀ y : Fin N → Fin (P + 1), |∑ c : Fin N, A r c * (y c : ℤ)| ≤ (M : ℤ) := by
      intro y
      calc |∑ c : Fin N, A r c * (y c : ℤ)|
          ≤ ∑ c : Fin N, |A r c * (y c : ℤ)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _c : Fin N, ((E : ℤ) * (P : ℤ)) := by
          apply Finset.sum_le_sum
          intro c _
          rw [abs_mul]
          have hy_le : |(y c : ℤ)| ≤ (P : ℤ) := by
            rw [abs_of_nonneg (Nat.cast_nonneg _)]
            exact_mod_cast Nat.le_of_lt_succ (y c).isLt
          exact mul_le_mul (hA r c) hy_le (abs_nonneg _) (Nat.cast_nonneg _)
        _ = (M : ℤ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast [M]; ring
    have hb1 := abs_le.mp (hsum_abs y₁)
    have hb2 := abs_le.mp (hsum_abs y₂)
    have heq_sum : ∑ c : Fin N, A r c * (y₁ c : ℤ) = ∑ c : Fin N, A r c * (y₂ c : ℤ) := by omega
    calc ∑ c : Fin N, A r c * ((y₁ c : ℤ) - (y₂ c : ℤ))
        = ∑ c : Fin N, (A r c * (y₁ c : ℤ) - A r c * (y₂ c : ℤ)) := by
          refine Finset.sum_congr rfl (fun c _ => mul_sub _ _ _)
      _ = (∑ c : Fin N, A r c * (y₁ c : ℤ)) - ∑ c : Fin N, A r c * (y₂ c : ℤ) :=
          Finset.sum_sub_distrib _ _
      _ = 0 := sub_eq_zero.mpr heq_sum

/-! ## Section 4: Real-Variable Hermite Interpolation & Iterated Rolle's Theorem -/

/-- A strictly ordered list of real points with positive vanishing multiplicities for `g`. -/
def HasMultiZeros (g : ℝ → ℝ) (a b : ℝ) (pts : List (ℝ × ℕ)) : Prop :=
  pts.Pairwise (fun p q => p.1 < q.1) ∧
  ∀ p ∈ pts, a ≤ p.1 ∧ p.1 ≤ b ∧ 1 ≤ p.2 ∧ ∀ k < p.2, iteratedDeriv k g p.1 = 0

/-- Sum of multiplicities in a list of `(point, multiplicity)` pairs. -/
def multiSum (pts : List (ℝ × ℕ)) : ℕ :=
  (pts.map Prod.snd).sum

/-- One step of Rolle's theorem on a multiplicity-weighted zero list: `deriv g` has a strictly
ordered zero list inside `[a, b]` of total multiplicity `multiSum pts - 1`. -/
lemma hasMultiZeros_deriv {g : ℝ → ℝ} (hg : ContDiff ℝ ⊤ g) {a b : ℝ}
    (pts : List (ℝ × ℕ)) (hpts : HasMultiZeros g a b pts) (hne : pts ≠ []) :
    ∃ pts' : List (ℝ × ℕ), HasMultiZeros (deriv g) a b pts' ∧
      multiSum pts' = multiSum pts - 1 ∧
      (∀ p ∈ pts', ∀ q ∈ pts, (∀ r ∈ pts, q.1 ≤ r.1) → q.1 ≤ p.1) := by
  induction pts with
  | nil => exact absurd rfl hne
  | cons p rest ih =>
    rcases hpts with ⟨hpair, hmem⟩
    have hp := hmem p (by simp)
    cases rest with
    | nil =>
      by_cases hp1 : p.2 = 1
      · refine ⟨[], ⟨List.Pairwise.nil, by simp⟩, ?_, by simp⟩
        simp [multiSum, hp1]
      · refine ⟨[(p.1, p.2 - 1)], ⟨by simp, ?_⟩, ?_, ?_⟩
        · intro q hq; simp at hq; subst hq
          refine ⟨hp.1, hp.2.1, by omega, fun k hk => ?_⟩
          rw [← iteratedDeriv_succ']
          exact hp.2.2.2 (k + 1) (by omega)
        · simp [multiSum]
        · intro x hx q hq hmin
          simp at hx hq; subst hx; subst hq; exact le_rfl
    | cons q tail =>
      have hpair_rest : (q :: tail).Pairwise (fun u v => u.1 < v.1) :=
        (List.pairwise_cons.mp hpair).2
      have hmem_rest : ∀ r ∈ (q :: tail), a ≤ r.1 ∧ r.1 ≤ b ∧ 1 ≤ r.2 ∧
          ∀ k < r.2, iteratedDeriv k g r.1 = 0 := fun r hr => hmem r (List.mem_cons_of_mem p hr)
      rcases ih ⟨hpair_rest, hmem_rest⟩ (List.cons_ne_nil q tail) with
        ⟨pts', hpts', hsum', hge_q⟩
      have hpq : p.1 < q.1 := (List.pairwise_cons.mp hpair).1 q (by simp)
      have hq_mem := hmem q (by simp)
      have hgp : g p.1 = 0 := by simpa using hp.2.2.2 0 hp.2.2.1
      have hgq : g q.1 = 0 := by simpa using hq_mem.2.2.2 0 hq_mem.2.2.1
      rcases exists_deriv_eq_zero hpq (hg.continuous.continuousOn) (hgp.trans hgq.symm) with
        ⟨u, ⟨hpu, huq⟩, hdu⟩
      have hq_min : ∀ r ∈ (q :: tail), q.1 ≤ r.1 := by
        intro r hr
        rcases List.mem_cons.mp hr with rfl | hrt
        · exact le_rfl
        · exact le_of_lt ((List.pairwise_cons.mp hpair_rest).1 r hrt)
      have hu_lt_pts' : ∀ r ∈ pts', u < r.1 := fun r hr => lt_of_lt_of_le huq (hge_q r hr q (by simp) hq_min)
      have hrest_sum_pos : 1 ≤ multiSum (q :: tail) := by
        simp only [multiSum, List.map_cons, List.sum_cons]
        have := hq_mem.2.2.1; omega
      by_cases hp1 : p.2 = 1
      · refine ⟨(u, 1) :: pts', ⟨?_, ?_⟩, ?_, ?_⟩
        · exact List.pairwise_cons.mpr ⟨hu_lt_pts', hpts'.1⟩
        · intro r hr
          rcases List.mem_cons.mp hr with rfl | hrt
          · refine ⟨le_trans hp.1 (le_of_lt hpu), le_trans (le_of_lt huq) hq_mem.2.1, le_rfl, ?_⟩
            intro k hk; have : k = 0 := by omega
            subst this; simpa using hdu
          · exact hpts'.2 r hrt
        · simp only [multiSum, List.map_cons, List.sum_cons] at hsum' ⊢
          omega
        · intro r hr s hs hsmin
          have hsp : s.1 ≤ p.1 := hsmin p (by simp)
          rcases List.mem_cons.mp hr with rfl | hrt
          · exact le_trans hsp (le_of_lt hpu)
          · exact le_trans hsp (le_trans (le_of_lt hpu) (le_of_lt (hu_lt_pts' r hrt)))
      · refine ⟨(p.1, p.2 - 1) :: (u, 1) :: pts', ⟨?_, ?_⟩, ?_, ?_⟩
        · refine List.pairwise_cons.mpr ⟨?_, List.pairwise_cons.mpr ⟨hu_lt_pts', hpts'.1⟩⟩
          intro r hr
          rcases List.mem_cons.mp hr with rfl | hrt
          · exact hpu
          · exact lt_trans hpu (hu_lt_pts' r hrt)
        · intro r hr
          rcases List.mem_cons.mp hr with rfl | hr1
          · refine ⟨hp.1, hp.2.1, by omega, fun k hk => ?_⟩
            rw [← iteratedDeriv_succ']
            exact hp.2.2.2 (k + 1) (by omega)
          · rcases List.mem_cons.mp hr1 with rfl | hrt
            · refine ⟨le_trans hp.1 (le_of_lt hpu), le_trans (le_of_lt huq) hq_mem.2.1, le_rfl, ?_⟩
              intro k hk; have : k = 0 := by omega
              subst this; simpa using hdu
            · exact hpts'.2 r hrt
        · simp only [multiSum, List.map_cons, List.sum_cons] at hsum' ⊢
          omega
        · intro r hr s hs hsmin
          have hsp : s.1 ≤ p.1 := hsmin p (by simp)
          rcases List.mem_cons.mp hr with rfl | hr1
          · exact hsp
          · rcases List.mem_cons.mp hr1 with rfl | hrt
            · exact le_trans hsp (le_of_lt hpu)
            · exact le_trans hsp (le_trans (le_of_lt hpu) (le_of_lt (hu_lt_pts' r hrt)))

/-- Iterated Rolle's theorem: if `g` is `C^∞` and has a multiplicity-weighted zero list in `[a, b]`
of total multiplicity `N + 1`, then `∃ ξ ∈ [a, b]` with `iteratedDeriv N g ξ = 0`. -/
lemma iterated_rolle_zero {g : ℝ → ℝ} (hg : ContDiff ℝ ⊤ g) {a b : ℝ} {N : ℕ}
    (pts : List (ℝ × ℕ)) (hpts : HasMultiZeros g a b pts) (hsum : multiSum pts = N + 1) :
    ∃ ξ ∈ Set.Icc a b, iteratedDeriv N g ξ = 0 := by
  induction N generalizing g pts with
  | zero =>
    cases pts with
    | nil => simp [multiSum] at hsum
    | cons p rest =>
      have hp := hpts.2 p (by simp)
      exact ⟨p.1, ⟨hp.1, hp.2.1⟩, hp.2.2.2 0 hp.2.2.1⟩
  | succ N ih =>
    have hne : pts ≠ [] := by intro h; subst h; simp [multiSum] at hsum
    rcases hasMultiZeros_deriv hg pts hpts hne with ⟨pts', hpts', hsum', _⟩
    have hg' : ContDiff ℝ ⊤ (deriv g) := (hg.of_le (by simp : (⊤ : WithTop ℕ∞) + 1 ≤ ⊤)).deriv'
    rcases ih hg' pts' hpts' (by omega) with ⟨ξ, hξ, hderiv⟩
    rw [← iteratedDeriv_succ'] at hderiv
    exact ⟨ξ, hξ, hderiv⟩

lemma poly_contDiff (P : Polynomial ℝ) : ContDiff ℝ ⊤ (fun t => P.eval t) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    have : (fun t => (p + q).eval t) = fun t => p.eval t + q.eval t := by ext t; simp
    rw [this]; exact hp.add hq
  | monomial n a =>
    have : (fun t => (Polynomial.monomial n a).eval t) = fun t => a * t ^ n := by ext t; simp
    rw [this]; exact contDiff_const.mul (contDiff_id.pow n)

lemma poly_coeff_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℝ) (d : ℕ) :
    (∑ i ∈ s, f i).coeff d = ∑ i ∈ s, (f i).coeff d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.coeff_add, ih]

lemma poly_eval_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℝ) (x : ℝ) :
    (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.eval_add, ih]

/-- Helper: `iteratedDeriv` of `Polynomial.eval` at `c` when `(X - C c) ^ J ∣ P` vanishes for `k < J`. -/
lemma iteratedDeriv_eval_eq_zero_of_pow_dvd {P : Polynomial ℝ} {c : ℝ} {J k : ℕ}
    (hdvd : (Polynomial.X - Polynomial.C c) ^ J ∣ P) (hk : k < J) :
    iteratedDeriv k (fun t => P.eval t) c = 0 := by
  have hiter : ∀ (m : ℕ) (Q : Polynomial ℝ),
      iteratedDeriv m (fun t => Q.eval t) = fun t => (Polynomial.derivative^[m] Q).eval t := by
    intro m
    induction m with
    | zero => intro Q; rfl
    | succ m ihm =>
      intro Q
      ext t
      rw [iteratedDeriv_succ, ihm, Function.iterate_succ_apply']
      exact (Polynomial.hasDerivAt _ t).deriv
  rw [hiter]
  -- Prove by induction on k that (X - C c)^(J - k) ∣ derivative^[k] P
  have hdvd_iter : ∀ m ≤ J, (Polynomial.X - Polynomial.C c) ^ (J - m) ∣
      (Polynomial.derivative^[m] P) := by
    intro m hm
    induction m with
    | zero => simpa using hdvd
    | succ m ihm =>
      rcases ihm (by omega) with ⟨Q, hQ⟩
      rw [Function.iterate_succ_apply', hQ, Polynomial.derivative_mul]
      have hJm : J - m = (J - (m + 1)) + 1 := by omega
      rw [hJm, Polynomial.derivative_pow, Polynomial.derivative_sub,
        Polynomial.derivative_X, Polynomial.derivative_C, sub_zero, mul_one]
      have h1 : (Polynomial.X - Polynomial.C c) ^ (J - (m + 1)) ∣
          ((J - (m + 1) + 1 : ℕ) : Polynomial ℝ) * (Polynomial.X - Polynomial.C c) ^ (J - (m + 1)) * Q :=
        ⟨((J - (m + 1) + 1 : ℕ) : Polynomial ℝ) * Q, by ring⟩
      have h2 : (Polynomial.X - Polynomial.C c) ^ (J - (m + 1)) ∣
          (Polynomial.X - Polynomial.C c) ^ (J - (m + 1) + 1) * Polynomial.derivative Q :=
        ⟨(Polynomial.X - Polynomial.C c) * Polynomial.derivative Q, by rw [pow_succ]; ring⟩
      exact dvd_add h1 h2
  rcases hdvd_iter k (le_of_lt hk) with ⟨Q, hQ⟩
  dsimp only
  rw [hQ, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C, sub_self, zero_pow (by omega), zero_mul]

/-- Truncation of a polynomial `P` to degree `< J`. -/
noncomputable def polyTrunc (J : ℕ) (P : Polynomial ℝ) : Polynomial ℝ :=
  ∑ r ∈ Finset.range J, Polynomial.C (P.coeff r) * Polynomial.X ^ r

lemma polyTrunc_natDegree_lt {J : ℕ} (hJ : 1 ≤ J) (P : Polynomial ℝ) :
    (polyTrunc J P).natDegree < J := by
  unfold polyTrunc
  have hle : (∑ r ∈ Finset.range J, Polynomial.C (P.coeff r) * Polynomial.X ^ r).natDegree ≤ J - 1 := by
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro r hr
    rw [Finset.mem_range] at hr
    calc (Polynomial.C (P.coeff r) * Polynomial.X ^ r).natDegree
        ≤ (Polynomial.C (P.coeff r)).natDegree + (Polynomial.X ^ r).natDegree :=
          Polynomial.natDegree_mul_le
      _ ≤ 0 + r := by simp [Polynomial.natDegree_X_pow]
      _ ≤ J - 1 := by omega
  omega

lemma X_pow_dvd_sub_polyTrunc (J : ℕ) (P : Polynomial ℝ) :
    Polynomial.X ^ J ∣ (P - polyTrunc J P) := by
  rw [Polynomial.X_pow_dvd_iff]
  intro d hd
  rw [Polynomial.coeff_sub]
  have hc : (polyTrunc J P).coeff d = P.coeff d := by
    unfold polyTrunc
    rw [poly_coeff_sum]
    rw [Finset.sum_eq_single d]
    · simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    · intro r _ hrd
      simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Ne.symm hrd]
    · intro hnd; exact absurd (Finset.mem_range.mpr hd) hnd
  rw [hc, sub_self]

/-- ℓ¹ coefficient norm of a polynomial. -/
noncomputable def polyL1 (P : Polynomial ℝ) : ℝ :=
  ∑ r ∈ P.support, |P.coeff r|

lemma polyL1_nonneg (P : Polynomial ℝ) : 0 ≤ polyL1 P :=
  Finset.sum_nonneg (fun _ _ => abs_nonneg _)

lemma polyL1_eq_sum_range {P : Polynomial ℝ} {M : ℕ} (hM : ∀ r, M ≤ r → P.coeff r = 0) :
    polyL1 P = ∑ r ∈ Finset.range M, |P.coeff r| := by
  unfold polyL1
  apply Finset.sum_subset
  · intro r hr
    rw [Polynomial.mem_support_iff] at hr
    rw [Finset.mem_range]
    by_contra hge; exact hr (hM r (not_lt.mp hge))
  · intro r _ hr
    rw [Polynomial.mem_support_iff, not_not] at hr
    simp [hr]

lemma polyL1_one : polyL1 (1 : Polynomial ℝ) = 1 := by
  rw [polyL1_eq_sum_range (M := 1) (fun r hr => by
    rw [Polynomial.coeff_one]; simp [show r ≠ 0 by omega])]
  simp

lemma real_prod_le_prod {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hga : f a ≤ g a := hfg a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, 0 ≤ f i := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hfgs : ∀ i ∈ s, f i ≤ g i := fun i hi => hfg i (Finset.mem_insert_of_mem hi)
    exact mul_le_mul hga (ih hfs hfgs) (Finset.prod_nonneg hfs) (le_trans hfa hga)

lemma polyL1_add_le (P Q : Polynomial ℝ) : polyL1 (P + Q) ≤ polyL1 P + polyL1 Q := by
  set M := max P.natDegree Q.natDegree + 2
  have hP : ∀ r, M ≤ r → P.coeff r = 0 := fun r hr =>
    Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  have hQ : ∀ r, M ≤ r → Q.coeff r = 0 := fun r hr =>
    Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  have hPQ : ∀ r, M ≤ r → (P + Q).coeff r = 0 := fun r hr => by
    rw [Polynomial.coeff_add, hP r hr, hQ r hr, add_zero]
  rw [polyL1_eq_sum_range hPQ, polyL1_eq_sum_range hP, polyL1_eq_sum_range hQ, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum; intro r _
  rw [Polynomial.coeff_add]; exact abs_add_le _ _

lemma polyL1_monomial_mul (n : ℕ) (a : ℝ) (Q : Polynomial ℝ) :
    polyL1 (Polynomial.monomial n a * Q) ≤ |a| * polyL1 Q := by
  have hrew : Polynomial.monomial n a * Q = Polynomial.C a * (Polynomial.X ^ n * Q) := by
    rw [← Polynomial.C_mul_X_pow_eq_monomial, mul_assoc]
  rw [hrew]
  set M := Q.natDegree + 2
  have hQ : ∀ r, M ≤ r → Q.coeff r = 0 := fun r hr =>
    Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  have hMQ : ∀ r, n + M ≤ r → (Polynomial.C a * (Polynomial.X ^ n * Q)).coeff r = 0 := fun r hr => by
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
    split_ifs with h
    · exact mul_eq_zero_of_right a (hQ (r - n) (by omega))
    · simp
  rw [polyL1_eq_sum_range hMQ, polyL1_eq_sum_range hQ, Finset.mul_sum]
  rw [Finset.sum_range_add]
  have hzero : ∑ i ∈ Finset.range n, |(Polynomial.C a * (Polynomial.X ^ n * Q)).coeff i| = 0 := by
    apply Finset.sum_eq_zero; intro i hi
    rw [Finset.mem_range] at hi
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul', if_neg (by omega), mul_zero, abs_zero]
  rw [hzero, zero_add]
  apply le_of_eq
  refine Finset.sum_congr rfl (fun r _ => ?_)
  rw [add_comm n r, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul, abs_mul]

lemma polyL1_mul_le (P Q : Polynomial ℝ) : polyL1 (P * Q) ≤ polyL1 P * polyL1 Q := by
  set M := P.natDegree + 1
  have hP_eq : P = ∑ r ∈ Finset.range M, Polynomial.monomial r (P.coeff r) := by
    ext d
    rw [poly_coeff_sum]
    by_cases hd : d < M
    · rw [Finset.sum_eq_single d]
      · simp [Polynomial.coeff_monomial]
      · intro r _ hrd; simp [Polynomial.coeff_monomial, hrd]
      · intro h; exact absurd (Finset.mem_range.mpr hd) h
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
      symm; apply Finset.sum_eq_zero; intro r hr
      rw [Finset.mem_range] at hr
      simp [Polynomial.coeff_monomial, show r ≠ d by omega]
  have hsum_le : ∀ (s : Finset ℕ) (f : ℕ → Polynomial ℝ),
      polyL1 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, polyL1 (f i) := by
    intro s f
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      unfold polyL1; simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact le_trans (polyL1_add_le _ _) (add_le_add_right ih _)
  calc polyL1 (P * Q)
      = polyL1 ((∑ r ∈ Finset.range M, Polynomial.monomial r (P.coeff r)) * Q) := by rw [← hP_eq]
    _ = polyL1 (∑ r ∈ Finset.range M, Polynomial.monomial r (P.coeff r) * Q) := by rw [Finset.sum_mul]
    _ ≤ ∑ r ∈ Finset.range M, polyL1 (Polynomial.monomial r (P.coeff r) * Q) := hsum_le _ _
    _ ≤ ∑ r ∈ Finset.range M, |P.coeff r| * polyL1 Q :=
        Finset.sum_le_sum (fun r _ => polyL1_monomial_mul r (P.coeff r) Q)
    _ = (∑ r ∈ Finset.range M, |P.coeff r|) * polyL1 Q := (Finset.sum_mul _ _ _).symm
    _ = polyL1 P * polyL1 Q := by
        rw [polyL1_eq_sum_range (M := M) (fun r hr => Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_of_succ_le hr))]

lemma polyL1_pow_le (P : Polynomial ℝ) (k : ℕ) : polyL1 (P ^ k) ≤ (polyL1 P) ^ k := by
  induction k with
  | zero => simp [polyL1_one]
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact le_trans (polyL1_mul_le _ _) (mul_le_mul_of_nonneg_right ih (polyL1_nonneg P))

lemma polyL1_prod_le {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℝ) :
    polyL1 (∏ i ∈ s, f i) ≤ ∏ i ∈ s, polyL1 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [polyL1_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact le_trans (polyL1_mul_le _ _) (mul_le_mul_of_nonneg_left ih (polyL1_nonneg _))

/-- Helper: `iteratedDeriv N` of a polynomial of degree `< N` is identically `0`. -/
lemma iteratedDeriv_poly_eq_zero_of_lt {P : Polynomial ℝ} {N : ℕ} (hdeg : P.natDegree < N) :
    ∀ x : ℝ, iteratedDeriv N (fun t => P.eval t) x = 0 := by
  have hiter : ∀ (m : ℕ) (Q : Polynomial ℝ), ∀ x : ℝ,
      iteratedDeriv m (fun t => Q.eval t) x = (Polynomial.derivative^[m] Q).eval x := by
    intro m
    induction m with
    | zero => intro Q x; rfl
    | succ m ihm =>
      intro Q x
      rw [iteratedDeriv_succ]
      have hfn : iteratedDeriv m (fun t => Q.eval t) = fun t => (Polynomial.derivative^[m] Q).eval t := by
        ext t; exact ihm Q t
      rw [hfn, Function.iterate_succ_apply']
      exact (Polynomial.hasDerivAt _ x).deriv
  intro x
  rw [hiter, Polynomial.iterate_derivative_eq_zero hdeg, Polynomial.eval_zero]

/-- Helper: `iteratedDeriv N` of a monic polynomial of degree `N` is identically `N!`. -/
lemma iteratedDeriv_monic_poly {P : Polynomial ℝ} {N : ℕ} (hM : P.Monic) (hdeg : P.natDegree = N) :
    ∀ x : ℝ, iteratedDeriv N (fun t => P.eval t) x = (N.factorial : ℝ) := by
  have hiter : ∀ (m : ℕ) (Q : Polynomial ℝ), ∀ x : ℝ,
      iteratedDeriv m (fun t => Q.eval t) x = (Polynomial.derivative^[m] Q).eval x := by
    intro m
    induction m with
    | zero => intro Q x; rfl
    | succ m ihm =>
      intro Q x
      rw [iteratedDeriv_succ]
      have hfn : iteratedDeriv m (fun t => Q.eval t) = fun t => (Polynomial.derivative^[m] Q).eval t := by
        ext t; exact ihm Q t
      rw [hfn, Function.iterate_succ_apply']
      exact (Polynomial.hasDerivAt _ x).deriv
  intro x
  rw [hiter]
  have hcoeff : Polynomial.derivative^[N] P = Polynomial.C ((N.factorial : ℝ) * P.coeff N) := by
    ext d
    rw [Polynomial.coeff_iterate_derivative, Polynomial.coeff_C]
    by_cases hd : d = 0
    · subst hd; simp [Nat.descFactorial_self, mul_comm]
    · simp only [hd, ↓reduceIte]
      have : P.coeff (d + N) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      simp [this]
  rw [hcoeff, Polynomial.eval_C, ← hdeg, Polynomial.coeff_natDegree, hM.leadingCoeff, mul_one]

/-- Explicit Hermite interpolation polynomial on `{1, ..., h}` of order `J` with an explicit
evaluation bound on `[1, h']`. -/
lemma hermite_poly_exists {h J : ℕ} (hh : 1 ≤ h) (hJ : 1 ≤ J)
    (v : Fin h → Fin J → ℝ) {δ : ℝ} (hδ : 0 ≤ δ) (hv : ∀ l k, |v l k| ≤ δ) :
    ∃ Q : Polynomial ℝ, Q.natDegree < h * J ∧
      (∀ (l : Fin h) (k : Fin J), iteratedDeriv k.1 (fun t => Q.eval t) ((l.1 : ℝ) + 1) = v l k) ∧
      (∀ (x : ℝ) (h' : ℕ), h ≤ h' → 1 ≤ x → x ≤ (h' : ℝ) →
        |Q.eval x| ≤ (h : ℝ) * (J : ℝ) * ((h' : ℝ) * (J : ℝ)) ^ (h * J) * δ) := by
  classical
  let c : Fin h → ℝ := fun l => (l.1 : ℝ) + 1
  let u : Fin h → Polynomial ℝ := fun l => Polynomial.X - Polynomial.C (c l)
  let W : Fin h → Polynomial ℝ := fun l =>
    ∏ j ∈ Finset.univ.erase l, (Polynomial.X - Polynomial.C (c j)) ^ J
  -- Truncated inverse of (c l - c j + X) mod X^J in the shifted variable X = u l
  let invLin0 : Fin h → Fin h → Polynomial ℝ := fun l j =>
    ∑ r ∈ Finset.range J, Polynomial.C ((-1 : ℝ) ^ r / (c l - c j) ^ (r + 1)) * Polynomial.X ^ r
  let U0 : Fin h → Polynomial ℝ := fun l =>
    ∏ j ∈ Finset.univ.erase l, (invLin0 l j) ^ J
  let T0 : Fin h → Polynomial ℝ := fun l =>
    ∑ k : Fin J, Polynomial.C (v l k / (k.1.factorial : ℝ)) * Polynomial.X ^ k.1
  let R0 : Fin h → Polynomial ℝ := fun l => polyTrunc J (U0 l * T0 l)
  let Q : Polynomial ℝ := ∑ l : Fin h, W l * (R0 l).comp (u l)
  -- 1. Degree bound: Q.natDegree < h * J
  have hdeg : Q.natDegree < h * J := by
    have hle : Q.natDegree ≤ h * J - 1 := by
      apply Polynomial.natDegree_sum_le_of_forall_le
      intro l _
      have hWdeg : (W l).natDegree ≤ (h - 1) * J := by
        calc (W l).natDegree
            ≤ ∑ j ∈ Finset.univ.erase l, ((Polynomial.X - Polynomial.C (c j)) ^ J).natDegree :=
              Polynomial.natDegree_prod_le _ _
          _ ≤ ∑ _j ∈ Finset.univ.erase l, J := by
              apply Finset.sum_le_sum; intro j _
              calc ((Polynomial.X - Polynomial.C (c j)) ^ J).natDegree
                  ≤ J * (Polynomial.X - Polynomial.C (c j)).natDegree := Polynomial.natDegree_pow_le
                _ = J := by simp [Polynomial.natDegree_X_sub_C]
          _ = (h - 1) * J := by
              rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ l),
                Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      have hRdeg : ((R0 l).comp (u l)).natDegree ≤ J - 1 := by
        rw [Polynomial.natDegree_comp]
        have hu1 : (u l).natDegree = 1 := Polynomial.natDegree_X_sub_C (c l)
        rw [hu1, mul_one]
        exact Nat.le_sub_one_of_lt (polyTrunc_natDegree_lt hJ _)
      calc (W l * (R0 l).comp (u l)).natDegree
          ≤ (W l).natDegree + ((R0 l).comp (u l)).natDegree := Polynomial.natDegree_mul_le
        _ ≤ (h - 1) * J + (J - 1) := Nat.add_le_add hWdeg hRdeg
        _ = h * J - 1 := by
            have : 1 ≤ h * J := Nat.mul_pos hh hJ
            have : (h - 1) * J + J = h * J := by
              cases h with | zero => omega | succ m => simp [add_mul]
            omega
    have : 1 ≤ h * J := Nat.mul_pos hh hJ
    omega
  -- 2. Interpolation property: (u l)^J ∣ (Q - (T0 l).comp (u l))
  have hinterp : ∀ (l : Fin h) (k : Fin J),
      iteratedDeriv k.1 (fun t => Q.eval t) (c l) = v l k := by
    intro l k
    -- First show (u l)^J ∣ (Q - (T0 l).comp (u l))
    have hdvd_Q : (u l) ^ J ∣ (Q - (T0 l).comp (u l)) := by
      have hsplit : Q = W l * (R0 l).comp (u l) +
          ∑ j ∈ Finset.univ.erase l, W j * (R0 j).comp (u j) :=
        (Finset.add_sum_erase _ _ (Finset.mem_univ l)).symm
      rw [hsplit, add_sub_right_comm]
      apply dvd_add
      · -- Show (u l)^J ∣ (W l * (R0 l).comp (u l) - (T0 l).comp (u l))
        have h1 : (u l) ^ J ∣ (W l * ((U0 l * T0 l).comp (u l)) - W l * (R0 l).comp (u l)) := by
          rw [← mul_sub, ← Polynomial.sub_comp]
          have htr := X_pow_dvd_sub_polyTrunc J (U0 l * T0 l)
          rcases htr with ⟨S, hS⟩
          refine ⟨W l * S.comp (u l), ?_⟩
          have hc := congrArg (fun P => P.comp (u l)) hS
          rw [Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.X_comp] at hc
          rw [hc]; ring
        have h2 : (u l) ^ J ∣ (W l * (U0 l).comp (u l) - 1) := by
          -- Factor product over j ≠ l: each (X - C (c j)) * (invLin0 l j).comp (u l) ≡ 1 mod (u l)^J
          have hlin : ∀ j ∈ Finset.univ.erase l,
              (u l) ^ J ∣ ((Polynomial.X - Polynomial.C (c j)) * (invLin0 l j).comp (u l) - 1) := by
            intro j hj
            have hne : j ≠ l := (Finset.mem_erase.mp hj).1
            have hd_ne : c l - c j ≠ 0 := by
              intro h0
              have : (l.1 : ℝ) = (j.1 : ℝ) := by dsimp only [c] at h0; linarith
              exact hne (Fin.ext (by exact_mod_cast this)).symm
            -- Compute (d + u_l) * ∑_{r<J} (-1)^r / d^{r+1} * u_l^r = 1 - (-u_l / d)^J
            have hdecomp : Polynomial.X - Polynomial.C (c j) =
                Polynomial.C (c l - c j) + u l := by
              dsimp only [u]; rw [Polynomial.C_sub]; ring
            have hcomp : (invLin0 l j).comp (u l) =
                ∑ r ∈ Finset.range J, Polynomial.C ((-1 : ℝ) ^ r / (c l - c j) ^ (r + 1)) * (u l) ^ r := by
              dsimp only [invLin0]
              rw [Polynomial.sum_comp]
              refine Finset.sum_congr rfl (fun r _ => ?_)
              rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp]
            rw [hdecomp, hcomp]
            have htele : (Polynomial.C (c l - c j) + u l) *
                (∑ r ∈ Finset.range J, Polynomial.C ((-1 : ℝ) ^ r / (c l - c j) ^ (r + 1)) * (u l) ^ r) =
                1 - Polynomial.C ((-1 : ℝ) ^ J / (c l - c j) ^ J) * (u l) ^ J := by
              rw [add_mul, Finset.mul_sum, Finset.mul_sum]
              have hA : ∑ r ∈ Finset.range J, Polynomial.C (c l - c j) *
                  (Polynomial.C ((-1 : ℝ) ^ r / (c l - c j) ^ (r + 1)) * (u l) ^ r) =
                  ∑ r ∈ Finset.range J, Polynomial.C ((-1 : ℝ) ^ r / (c l - c j) ^ r) * (u l) ^ r := by
                refine Finset.sum_congr rfl (fun r _ => ?_)
                rw [← mul_assoc, ← Polynomial.C_mul]
                congr 2; rw [pow_succ]; field_simp [hd_ne]
              have hB : ∑ r ∈ Finset.range J, u l *
                  (Polynomial.C ((-1 : ℝ) ^ r / (c l - c j) ^ (r + 1)) * (u l) ^ r) =
                  ∑ r ∈ Finset.range J, - (Polynomial.C ((-1 : ℝ) ^ (r + 1) / (c l - c j) ^ (r + 1)) * (u l) ^ (r + 1)) := by
                refine Finset.sum_congr rfl (fun r _ => ?_)
                rw [pow_succ (-1 : ℝ), pow_succ (u l)]
                have hneg : (-1 : ℝ) ^ r * -1 / (c l - c j) ^ (r + 1) =
                    -((-1 : ℝ) ^ r / (c l - c j) ^ (r + 1)) := by ring
                rw [hneg, Polynomial.C_neg]; ring
              rw [hA, hB, Finset.sum_neg_distrib, ← sub_eq_add_neg]
              let f : ℕ → Polynomial ℝ := fun r =>
                Polynomial.C ((-1 : ℝ) ^ r / (c l - c j) ^ r) * (u l) ^ r
              change (∑ r ∈ Finset.range J, f r) - ∑ r ∈ Finset.range J, f (r + 1) = 1 - f J
              have hts := Finset.sum_range_sub' f J
              have hf0 : f 0 = 1 := by simp [f]
              rw [hf0, Finset.sum_sub_distrib] at hts
              exact hts
            rw [htele, sub_sub_cancel_left]
            exact ⟨-Polynomial.C ((-1 : ℝ) ^ J / (c l - c j) ^ J), by ring⟩
          have hprod_eq : W l * (U0 l).comp (u l) =
              ∏ j ∈ Finset.univ.erase l,
                ((Polynomial.X - Polynomial.C (c j)) * (invLin0 l j).comp (u l)) ^ J := by
            dsimp only [W, U0]
            rw [Polynomial.prod_comp, ← Finset.prod_mul_distrib]
            refine Finset.prod_congr rfl (fun j _ => ?_)
            rw [Polynomial.pow_comp, mul_pow]
          rw [hprod_eq]
          -- Product of elements ≡ 1 mod (u l)^J is ≡ 1 mod (u l)^J
          have hprod_dvd : ∀ s : Finset (Fin h), s ⊆ Finset.univ.erase l →
              (u l) ^ J ∣ (∏ j ∈ s, ((Polynomial.X - Polynomial.C (c j)) * (invLin0 l j).comp (u l)) ^ J) - 1 := by
            intro s hs
            induction s using Finset.induction_on with
            | empty => simp
            | insert a s ha ih =>
              rw [Finset.prod_insert ha]
              have ha_mem : a ∈ Finset.univ.erase l := hs (Finset.mem_insert_self a s)
              have hs_sub : s ⊆ Finset.univ.erase l := fun x hx => hs (Finset.mem_insert_of_mem hx)
              have h1a := hlin a ha_mem
              have hpow : (u l) ^ J ∣ ((Polynomial.X - Polynomial.C (c a)) * (invLin0 l a).comp (u l)) ^ J - 1 := by
                have hfac : ∀ (x : Polynomial ℝ) (n : ℕ), x - 1 ∣ x ^ n - 1 := fun x n => by
                  simpa using sub_dvd_pow_sub_pow x 1 n
                exact dvd_trans h1a (hfac _ J)
              rcases hpow with ⟨A, hA⟩
              rcases ih hs_sub with ⟨B, hB⟩
              have hA' : ((Polynomial.X - Polynomial.C (c a)) * (invLin0 l a).comp (u l)) ^ J =
                  1 + (u l) ^ J * A := by rw [add_comm]; exact sub_eq_iff_eq_add.mp hA
              have hB' : ∏ j ∈ s, ((Polynomial.X - Polynomial.C (c j)) * (invLin0 l j).comp (u l)) ^ J =
                  1 + (u l) ^ J * B := by rw [add_comm]; exact sub_eq_iff_eq_add.mp hB
              rw [hA', hB']
              exact ⟨A + B + (u l) ^ J * A * B, by ring⟩
          exact hprod_dvd _ Subset.rfl
        have h3 : (u l) ^ J ∣ (W l * (U0 l * T0 l).comp (u l) - (T0 l).comp (u l)) := by
          rw [Polynomial.mul_comp]
          have : W l * ((U0 l).comp (u l) * (T0 l).comp (u l)) - (T0 l).comp (u l) =
              (W l * (U0 l).comp (u l) - 1) * (T0 l).comp (u l) := by ring
          rw [this]
          exact dvd_mul_of_dvd_left h2 _
        have h4 : W l * (R0 l).comp (u l) - (T0 l).comp (u l) =
            (W l * (U0 l * T0 l).comp (u l) - (T0 l).comp (u l)) -
            (W l * (U0 l * T0 l).comp (u l) - W l * (R0 l).comp (u l)) := by ring
        rw [h4]
        exact dvd_sub h3 h1
      · -- Every j ≠ l has (u l)^J ∣ W j
        apply Finset.dvd_sum
        intro j hj
        have hlj : l ∈ Finset.univ.erase j :=
          Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hj).1.symm, Finset.mem_univ l⟩
        exact dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem _ hlj) _
    have hzero := iteratedDeriv_eval_eq_zero_of_pow_dvd hdvd_Q k.isLt
    have hsub_fn : (fun t => (Q - (T0 l).comp (u l)).eval t) =
        (fun t => Q.eval t) - (fun t => ((T0 l).comp (u l)).eval t) := by
      ext t; simp [Polynomial.eval_sub]
    rw [hsub_fn, iteratedDeriv_sub ((poly_contDiff Q).contDiffAt.of_le le_top)
      ((poly_contDiff ((T0 l).comp (u l))).contDiffAt.of_le le_top)] at hzero
    have hQ_eq : iteratedDeriv k.1 (fun t => Q.eval t) (c l) =
        iteratedDeriv k.1 (fun t => ((T0 l).comp (u l)).eval t) (c l) := sub_eq_zero.mp hzero
    rw [hQ_eq]
    -- Evaluate k-th derivative of (T0 l).comp (u l) at c l
    have hcomp_eval : (fun t => ((T0 l).comp (u l)).eval t) =
        fun t => ∑ r : Fin J, (v l r / (r.1.factorial : ℝ)) * (t - c l) ^ r.1 := by
      ext t
      rw [Polynomial.eval_comp]
      dsimp only [T0, u]
      rw [poly_eval_sum]
      refine Finset.sum_congr rfl (fun r _ => by simp)
    rw [hcomp_eval]
    have hsum_deriv : iteratedDeriv k.1
        (fun t => ∑ r : Fin J, (v l r / (r.1.factorial : ℝ)) * (t - c l) ^ r.1) (c l) =
        ∑ r : Fin J, iteratedDeriv k.1 (fun t => (v l r / (r.1.factorial : ℝ)) * (t - c l) ^ r.1) (c l) := by
      have hfn : (fun t => ∑ r : Fin J, (v l r / (r.1.factorial : ℝ)) * (t - c l) ^ r.1) =
          ∑ r : Fin J, fun t => (v l r / (r.1.factorial : ℝ)) * (t - c l) ^ r.1 := by
        ext t; simp
      rw [hfn]
      exact iteratedDeriv_sum (fun r _ => (contDiff_const.mul ((contDiff_id.sub contDiff_const).pow r.1)).contDiffAt.of_le le_top)
    rw [hsum_deriv, Finset.sum_eq_single k]
    · rw [iteratedDeriv_const_mul_field]
      have hpow_d : iteratedDeriv k.1 (fun t => (t - c l) ^ k.1) (c l) = (k.1.factorial : ℝ) := by
        have hfn : (fun t : ℝ => (t - c l) ^ k.1) = fun t => ((Polynomial.X - Polynomial.C (c l)) ^ k.1).eval t := by
          ext t; simp
        rw [hfn]
        exact iteratedDeriv_monic_poly ((Polynomial.monic_X_sub_C (c l)).pow k.1)
          (by rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]) (c l)
      rw [hpow_d]
      have hfac_ne : (k.1.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k.1
      field_simp [hfac_ne]
    · intro r _ hrk
      rw [iteratedDeriv_const_mul_field]
      have hfn : (fun t : ℝ => (t - c l) ^ r.1) = fun t => ((Polynomial.X - Polynomial.C (c l)) ^ r.1).eval t := by
        ext t; simp
      rw [hfn]
      have hzero_r : iteratedDeriv k.1 (fun t => ((Polynomial.X - Polynomial.C (c l)) ^ r.1).eval t) (c l) = 0 := by
        by_cases hlt : r.1 < k.1
        · exact iteratedDeriv_poly_eq_zero_of_lt
            (by rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]; exact hlt) (c l)
        · have hgt : k.1 < r.1 := lt_of_le_of_ne (not_lt.mp hlt) (fun h => hrk (Fin.ext h.symm))
          exact iteratedDeriv_eval_eq_zero_of_pow_dvd dvd_rfl hgt
      rw [hzero_r, mul_zero]
    · intro h; exact absurd (Finset.mem_univ k) h
  -- 3. Evaluation bound on [1, h']
  have hbound : ∀ (x : ℝ) (h' : ℕ), h ≤ h' → 1 ≤ x → x ≤ (h' : ℝ) →
      |Q.eval x| ≤ (h : ℝ) * (J : ℝ) * ((h' : ℝ) * (J : ℝ)) ^ (h * J) * δ := by
    intro x h' hhh' hx1 hxh'
    have hh' : 1 ≤ h' := le_trans hh hhh'
    have hh'_r : (1 : ℝ) ≤ (h' : ℝ) := by exact_mod_cast hh'
    have hJ_r : (1 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ
    have hxc : ∀ j : Fin h, |x - c j| ≤ (h' : ℝ) := by
      intro j
      have hcj1 : (1 : ℝ) ≤ c j := by dsimp only [c]; have : (0 : ℝ) ≤ (j.1 : ℝ) := Nat.cast_nonneg _; linarith
      have hcjh' : c j ≤ (h' : ℝ) := by
        dsimp only [c]
        have : j.1 + 1 ≤ h' := le_trans (Nat.succ_le_of_lt j.isLt) hhh'
        exact_mod_cast this
      rw [abs_le]; constructor <;> linarith
    -- Bound polyL1 (invLin0 l j) ≤ J for j ≠ l
    have hL1_inv : ∀ l (j : Fin h), j ∈ Finset.univ.erase l → polyL1 (invLin0 l j) ≤ (J : ℝ) := by
      intro l j hj
      have hne : j ≠ l := (Finset.mem_erase.mp hj).1
      have hd_ge1 : (1 : ℝ) ≤ |c l - c j| := by
        dsimp only [c]
        have : l.1 ≠ j.1 := fun h => hne (Fin.ext h).symm
        rcases lt_or_gt_of_ne this with hlt | hgt
        · have : (l.1 : ℝ) + 1 ≤ (j.1 : ℝ) := by exact_mod_cast hlt
          rw [abs_of_neg (by linarith)]; linarith
        · have : (j.1 : ℝ) + 1 ≤ (l.1 : ℝ) := by exact_mod_cast hgt
          rw [abs_of_pos (by linarith)]; linarith
      rw [polyL1_eq_sum_range (M := J) (fun r hr => by
        dsimp only [invLin0]
        rw [poly_coeff_sum]
        apply Finset.sum_eq_zero; intro i hi
        rw [Finset.mem_range] at hi
        simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, show r ≠ i by omega])]
      calc ∑ r ∈ Finset.range J, |(invLin0 l j).coeff r|
          ≤ ∑ _r ∈ Finset.range J, (1 : ℝ) := by
            apply Finset.sum_le_sum; intro r hr
            rw [Finset.mem_range] at hr
            dsimp only [invLin0]
            rw [poly_coeff_sum, Finset.sum_eq_single r]
            · simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ↓reduceIte, mul_one,
                abs_div, abs_pow, abs_neg, abs_one, one_pow]
              exact div_le_one_of_le₀ (one_le_pow₀ hd_ge1) (by positivity)
            · intro i _ hir; simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Ne.symm hir]
            · intro h; exact absurd (Finset.mem_range.mpr hr) h
        _ = (J : ℝ) := by simp
    have hL1_U0 : ∀ l : Fin h, polyL1 (U0 l) ≤ (J : ℝ) ^ ((h - 1) * J) := by
      intro l
      calc polyL1 (U0 l)
          ≤ ∏ j ∈ Finset.univ.erase l, polyL1 ((invLin0 l j) ^ J) := polyL1_prod_le _ _
        _ ≤ ∏ _j ∈ Finset.univ.erase l, (J : ℝ) ^ J :=
            real_prod_le_prod _ (fun _ _ => polyL1_nonneg _) (fun j hj =>
              le_trans (polyL1_pow_le _ _) (pow_le_pow_left₀ (polyL1_nonneg _) (hL1_inv l j hj) J))
        _ = ((J : ℝ) ^ J) ^ (h - 1) := by
            rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ l),
              Finset.card_univ, Fintype.card_fin]
        _ = (J : ℝ) ^ ((h - 1) * J) := by rw [← pow_mul, mul_comm]
    have hL1_T0 : ∀ l : Fin h, polyL1 (T0 l) ≤ (J : ℝ) * δ := by
      intro l
      rw [polyL1_eq_sum_range (M := J) (fun r hr => by
        dsimp only [T0]
        rw [poly_coeff_sum]
        apply Finset.sum_eq_zero; intro k _
        simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, show r ≠ k.1 by omega])]
      calc ∑ r ∈ Finset.range J, |(T0 l).coeff r|
          ≤ ∑ _r ∈ Finset.range J, δ := by
            apply Finset.sum_le_sum; intro r hr
            rw [Finset.mem_range] at hr
            dsimp only [T0]
            rw [poly_coeff_sum, Finset.sum_eq_single ⟨r, hr⟩]
            · simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ↓reduceIte, mul_one, abs_div]
              have hfac : (1 : ℝ) ≤ (r.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos r
              rw [abs_of_pos (by positivity : (0 : ℝ) < (r.factorial : ℝ))]
              exact le_trans (div_le_self (abs_nonneg _) hfac) (hv l ⟨r, hr⟩)
            · intro k _ hkr
              have : r ≠ k.1 := fun h => hkr (Fin.ext h.symm)
              simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, this]
            · intro h; exact absurd (Finset.mem_univ _) h
        _ = (J : ℝ) * δ := by simp
    have hR0_eval : ∀ l : Fin h,
        |((R0 l).comp (u l)).eval x| ≤ (h' : ℝ) ^ J * (J : ℝ) ^ ((h - 1) * J) * ((J : ℝ) * δ) := by
      intro l
      rw [Polynomial.eval_comp]
      have hu_eval : (u l).eval x = x - c l := by simp [u]
      rw [hu_eval]
      dsimp only [R0, polyTrunc]
      rw [poly_eval_sum]
      calc |∑ r ∈ Finset.range J, (Polynomial.C ((U0 l * T0 l).coeff r) * Polynomial.X ^ r).eval (x - c l)|
          ≤ ∑ r ∈ Finset.range J, |(U0 l * T0 l).coeff r * (x - c l) ^ r| := by
            refine le_trans (Finset.abs_sum_le_sum_abs _ _) (le_of_eq ?_)
            refine Finset.sum_congr rfl (fun r _ => by simp)
        _ ≤ ∑ r ∈ Finset.range J, |(U0 l * T0 l).coeff r| * (h' : ℝ) ^ J := by
            apply Finset.sum_le_sum; intro r hr
            rw [Finset.mem_range] at hr
            rw [abs_mul, abs_pow]
            apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
            calc |x - c l| ^ r ≤ (h' : ℝ) ^ r := pow_le_pow_left₀ (abs_nonneg _) (hxc l) r
              _ ≤ (h' : ℝ) ^ J := pow_le_pow_right₀ hh'_r (le_of_lt hr)
        _ = (h' : ℝ) ^ J * ∑ r ∈ Finset.range J, |(U0 l * T0 l).coeff r| := by
            rw [← Finset.sum_mul, mul_comm]
        _ ≤ (h' : ℝ) ^ J * polyL1 (U0 l * T0 l) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            have hsub : (Finset.range J).filter (fun r => (U0 l * T0 l).coeff r ≠ 0) ⊆ (U0 l * T0 l).support := by
              intro r hr; rw [Finset.mem_filter] at hr; exact Polynomial.mem_support_iff.mpr hr.2
            calc ∑ r ∈ Finset.range J, |(U0 l * T0 l).coeff r|
                = ∑ r ∈ (Finset.range J).filter (fun r => (U0 l * T0 l).coeff r ≠ 0), |(U0 l * T0 l).coeff r| := by
                  symm; apply Finset.sum_filter_of_ne; intro r _ hne; exact abs_ne_zero.mp hne
              _ ≤ ∑ r ∈ (U0 l * T0 l).support, |(U0 l * T0 l).coeff r| := by
                  exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => abs_nonneg _)
        _ ≤ (h' : ℝ) ^ J * (polyL1 (U0 l) * polyL1 (T0 l)) := by
            exact mul_le_mul_of_nonneg_left (polyL1_mul_le _ _) (by positivity)
        _ ≤ (h' : ℝ) ^ J * ((J : ℝ) ^ ((h - 1) * J) * ((J : ℝ) * δ)) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact mul_le_mul (hL1_U0 l) (hL1_T0 l) (polyL1_nonneg _) (by positivity)
        _ = (h' : ℝ) ^ J * (J : ℝ) ^ ((h - 1) * J) * ((J : ℝ) * δ) := by ring
    have hW_eval : ∀ l : Fin h, |(W l).eval x| ≤ (h' : ℝ) ^ ((h - 1) * J) := by
      intro l
      dsimp only [W]
      rw [Polynomial.eval_prod, Finset.abs_prod]
      calc ∏ j ∈ Finset.univ.erase l, |((Polynomial.X - Polynomial.C (c j)) ^ J).eval x|
          = ∏ j ∈ Finset.univ.erase l, |x - c j| ^ J := by
            refine Finset.prod_congr rfl (fun j _ => by simp [abs_pow])
        _ ≤ ∏ _j ∈ Finset.univ.erase l, (h' : ℝ) ^ J :=
            real_prod_le_prod _ (fun _ _ => by positivity) (fun j _ =>
              pow_le_pow_left₀ (abs_nonneg _) (hxc j) J)
        _ = ((h' : ℝ) ^ J) ^ (h - 1) := by
            rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ l),
              Finset.card_univ, Fintype.card_fin]
        _ = (h' : ℝ) ^ ((h - 1) * J) := by rw [← pow_mul, mul_comm]
    dsimp only [Q]
    rw [poly_eval_sum]
    calc |∑ l : Fin h, (W l * (R0 l).comp (u l)).eval x|
        ≤ ∑ l : Fin h, |(W l).eval x| * |((R0 l).comp (u l)).eval x| := by
          refine le_trans (Finset.abs_sum_le_sum_abs _ _) (le_of_eq ?_)
          refine Finset.sum_congr rfl (fun l _ => by rw [Polynomial.eval_mul, abs_mul])
      _ ≤ ∑ _l : Fin h, ((J : ℝ) * ((h' : ℝ) * (J : ℝ)) ^ (h * J) * δ) := by
          apply Finset.sum_le_sum; intro l _
          have h1 := mul_le_mul (hW_eval l) (hR0_eval l) (abs_nonneg _) (by positivity)
          have hmul_exp : (h - 1) * J + J = h * J := by
            cases h with | zero => omega | succ m => simp [add_mul]
          have hpow_J : (J : ℝ) ^ ((h - 1) * J) ≤ (J : ℝ) ^ (h * J) :=
            pow_le_pow_right₀ hJ_r (Nat.mul_le_mul_right J (Nat.sub_le h 1))
          calc |(W l).eval x| * |((R0 l).comp (u l)).eval x|
              ≤ (h' : ℝ) ^ ((h - 1) * J) * ((h' : ℝ) ^ J * (J : ℝ) ^ ((h - 1) * J) * ((J : ℝ) * δ)) := h1
            _ = (J : ℝ) * ((h' : ℝ) ^ ((h - 1) * J + J) * (J : ℝ) ^ ((h - 1) * J)) * δ := by
                rw [pow_add]; ring
            _ = (J : ℝ) * ((h' : ℝ) ^ (h * J) * (J : ℝ) ^ ((h - 1) * J)) * δ := by rw [hmul_exp]
            _ ≤ (J : ℝ) * ((h' : ℝ) ^ (h * J) * (J : ℝ) ^ (h * J)) * δ := by
                apply mul_le_mul_of_nonneg_right _ hδ
                apply mul_le_mul_of_nonneg_left _ (by positivity)
                exact mul_le_mul_of_nonneg_left hpow_J (by positivity)
            _ = (J : ℝ) * ((h' : ℝ) * (J : ℝ)) ^ (h * J) * δ := by rw [mul_pow]
      _ = (h : ℝ) * (J : ℝ) * ((h' : ℝ) * (J : ℝ)) ^ (h * J) * δ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  exact ⟨Q, hdeg, hinterp, hbound⟩

/-- Insert a point `(x, 1)` into a strictly ordered list of `(point, mult)` pairs avoiding `x`. -/
lemma list_insert_sorted_multi (x : ℝ) (pts : List (ℝ × ℕ))
    (hpair : pts.Pairwise (fun p q => p.1 < q.1)) (hx : ∀ p ∈ pts, p.1 ≠ x) :
    ∃ pts' : List (ℝ × ℕ),
      pts'.Pairwise (fun p q => p.1 < q.1) ∧
      multiSum pts' = multiSum pts + 1 ∧
      (∀ p ∈ pts', p = (x, 1) ∨ p ∈ pts) := by
  induction pts with
  | nil =>
    refine ⟨[(x, 1)], by simp, by simp [multiSum], by simp⟩
  | cons a rest ih =>
    have hpair_rest := (List.pairwise_cons.mp hpair).2
    have ha_lt := (List.pairwise_cons.mp hpair).1
    have hax : a.1 ≠ x := hx a (by simp)
    rcases lt_or_gt_of_ne hax with halt | hagt
    · rcases ih hpair_rest (fun p hp => hx p (List.mem_cons_of_mem a hp)) with
        ⟨rest', hpair', hsum', hmem'⟩
      refine ⟨a :: rest', List.pairwise_cons.mpr ⟨?_, hpair'⟩, ?_, ?_⟩
      · intro p hp
        rcases hmem' p hp with rfl | hpr
        · exact halt
        · exact ha_lt p hpr
      · simp only [multiSum, List.map_cons, List.sum_cons] at hsum' ⊢; omega
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hpr
        · exact Or.inr (by simp)
        · rcases hmem' p hpr with rfl | hpr'
          · exact Or.inl rfl
          · exact Or.inr (List.mem_cons_of_mem a hpr')
    · refine ⟨(x, 1) :: a :: rest, List.pairwise_cons.mpr ⟨?_, hpair⟩, ?_, ?_⟩
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hpr
        · exact hagt
        · exact lt_trans hagt (ha_lt p hpr)
      · simp only [multiSum, List.map_cons, List.sum_cons]; omega
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hpr
        · exact Or.inl rfl
        · exact Or.inr hpr

lemma iteratedDeriv_sub_smooth {f g : ℝ → ℝ} (hf : ContDiff ℝ ⊤ f) (hg : ContDiff ℝ ⊤ g)
    (n : ℕ) :
    ∀ x : ℝ, iteratedDeriv n (fun t => f t - g t) x = iteratedDeriv n f x - iteratedDeriv n g x := by
  induction n generalizing f g with
  | zero => intro x; simp [iteratedDeriv_zero]
  | succ n ih =>
    intro x
    rw [iteratedDeriv_succ', iteratedDeriv_succ', iteratedDeriv_succ']
    have hderiv : deriv (fun t => f t - g t) = fun t => deriv f t - deriv g t := by
      ext t
      exact deriv_sub (hf.differentiable (by simp) t) (hg.differentiable (by simp) t)
    rw [hderiv]
    have hf' : ContDiff ℝ ⊤ (deriv f) := (hf.of_le (by simp : (⊤ : WithTop ℕ∞) + 1 ≤ ⊤)).deriv'
    have hg' : ContDiff ℝ ⊤ (deriv g) := (hg.of_le (by simp : (⊤ : WithTop ℕ∞) + 1 ≤ ⊤)).deriv'
    exact ih hf' hg' x

/-- **Real-Variable Hermite–Rolle Extrapolation Bound**:
If `f` is `C^∞`, `|f^{(k)}(l)| ≤ δ` for `l ∈ {1, ..., h}` and `k < J`, and `|f^{(hJ)}(ξ)| ≤ M`
on `[1, h']` (with `h ≤ h'`), then for every `x ∈ [1, h']`,
`|f(x)| ≤ (h'^{hJ} / (hJ)!) * M + h * J * (h' * J)^{hJ} * δ`. -/
lemma hermite_rolle_bound {f : ℝ → ℝ} (hf : ContDiff ℝ ⊤ f)
    {h J h' : ℕ} (hh : 1 ≤ h) (hJ : 1 ≤ J) (hhh' : h ≤ h')
    {δ M : ℝ} (hδ : 0 ≤ δ) (hM : 0 ≤ M)
    (hsmall : ∀ (l : Fin h) (k : Fin J), |iteratedDeriv k.1 f ((l.1 : ℝ) + 1)| ≤ δ)
    (hderiv : ∀ ξ ∈ Set.Icc (1 : ℝ) (h' : ℝ), |iteratedDeriv (h * J) f ξ| ≤ M)
    {x : ℝ} (hx1 : 1 ≤ x) (hxh' : x ≤ (h' : ℝ)) :
    |f x| ≤ ((h' : ℝ) ^ (h * J) / ((h * J).factorial : ℝ)) * M +
      (h : ℝ) * (J : ℝ) * ((h' : ℝ) * (J : ℝ)) ^ (h * J) * δ := by
  classical
  rcases hermite_poly_exists hh hJ (fun l k => iteratedDeriv k.1 f ((l.1 : ℝ) + 1)) hδ hsmall with
    ⟨Q, hQdeg, hQinterp, hQbound⟩
  have hQx := hQbound x h' hhh' hx1 hxh'
  set r : ℝ → ℝ := fun t => f t - Q.eval t
  have hr_smooth : ContDiff ℝ ⊤ r := hf.sub (poly_contDiff Q)
  by_cases hmem_x : ∃ l : Fin h, (l.1 : ℝ) + 1 = x
  · rcases hmem_x with ⟨l, rfl⟩
    have h0 : r ((l.1 : ℝ) + 1) = 0 := by
      have h := hQinterp l ⟨0, hJ⟩
      simp only [iteratedDeriv_zero] at h
      dsimp only [r]; linarith
    have hfx : f ((l.1 : ℝ) + 1) = Q.eval ((l.1 : ℝ) + 1) := sub_eq_zero.mp h0
    rw [hfx]
    have hfirst_nonneg : 0 ≤ ((h' : ℝ) ^ (h * J) / ((h * J).factorial : ℝ)) * M := by positivity
    linarith
  · push_neg at hmem_x
    obtain ⟨PW, hPW_def⟩ : ∃ PW : Polynomial ℝ, PW = ∏ l : Fin h, (Polynomial.X - Polynomial.C ((l.1 : ℝ) + 1)) ^ J := ⟨_, rfl⟩
    have hPW_monic : PW.Monic := by
      rw [hPW_def]
      apply Polynomial.monic_prod_of_monic
      intro l _
      exact (Polynomial.monic_X_sub_C _).pow J
    have hPW_deg : PW.natDegree = h * J := by
      rw [hPW_def, Polynomial.natDegree_prod_of_monic _ _ (fun l _ => (Polynomial.monic_X_sub_C _).pow J)]
      have hterm : ∀ l : Fin h, ((Polynomial.X - Polynomial.C ((l.1 : ℝ) + 1)) ^ J).natDegree = J := by
        intro l
        rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
      simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have hPW_x_ne : PW.eval x ≠ 0 := by
      rw [hPW_def]
      rw [Polynomial.eval_prod]
      apply Finset.prod_ne_zero_iff.mpr
      intro l _
      rw [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      exact pow_ne_zero J (sub_ne_zero.mpr (hmem_x l).symm)
    set c0 : ℝ := r x / PW.eval x
    set g : ℝ → ℝ := fun t => r t - c0 * PW.eval t
    have hg_smooth : ContDiff ℝ ⊤ g := hr_smooth.sub (contDiff_const.mul (poly_contDiff PW))
    -- Build sorted list of base points [(1, J), ..., (h, J)]
    let basePts : List (ℝ × ℕ) := (List.range h).map (fun i : ℕ => ((i : ℝ) + 1, J))
    have hbase_pair : basePts.Pairwise (fun p q => p.1 < q.1) := by
      dsimp only [basePts]
      rw [List.pairwise_map]
      exact List.pairwise_lt_range.imp (fun {i j} hij => by dsimp only; exact_mod_cast Nat.add_lt_add_right hij 1)
    have hbase_sum : multiSum basePts = h * J := by
      dsimp only [multiSum, basePts]
      rw [List.map_map]
      have hfn : (Prod.snd ∘ fun i : ℕ => ((i : ℝ) + 1, J)) = fun _ => J := rfl
      rw [hfn, List.map_const', List.length_range, List.sum_replicate, smul_eq_mul]
    have hbase_ne : ∀ p ∈ basePts, p.1 ≠ x := by
      intro p hp
      rcases List.mem_map.mp hp with ⟨i, hi, rfl⟩
      rw [List.mem_range] at hi
      exact hmem_x ⟨i, hi⟩
    rcases list_insert_sorted_multi x basePts hbase_pair hbase_ne with
      ⟨pts, hpts_pair, hpts_sum, hpts_mem⟩
    have hpts_zeros : HasMultiZeros g 1 (h' : ℝ) pts := by
      refine ⟨hpts_pair, fun p hp => ?_⟩
      rcases hpts_mem p hp with rfl | hp_base
      · refine ⟨hx1, hxh', le_rfl, fun k hk => ?_⟩
        have : k = 0 := by omega
        subst this
        simp only [iteratedDeriv_zero, g, c0]
        field_simp [hPW_x_ne]
        ring
      · rcases List.mem_map.mp hp_base with ⟨i, hi, rfl⟩
        rw [List.mem_range] at hi
        have hi1 : (1 : ℝ) ≤ (i : ℝ) + 1 := by have : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg _; linarith
        have hih' : (i : ℝ) + 1 ≤ (h' : ℝ) := by
          have : i + 1 ≤ h' := le_trans (Nat.succ_le_of_lt hi) hhh'
          exact_mod_cast this
        refine ⟨hi1, hih', hJ, fun k hk => ?_⟩
        dsimp only [g]
        rw [iteratedDeriv_sub_smooth (f := r) (g := fun t => c0 * PW.eval t) hr_smooth (contDiff_const.mul (poly_contDiff PW))]
        have hr_zero : iteratedDeriv k r ((i : ℝ) + 1) = 0 := by
          dsimp only [r]
          rw [iteratedDeriv_sub_smooth (f := f) (g := fun t => Q.eval t) hf (poly_contDiff Q), hQinterp ⟨i, hi⟩ ⟨k, hk⟩, sub_self]
        have hPW_zero : iteratedDeriv k (fun t => c0 * PW.eval t) ((i : ℝ) + 1) = 0 := by
          rw [iteratedDeriv_const_mul_field]
          have hdvd : (Polynomial.X - Polynomial.C ((i : ℝ) + 1)) ^ J ∣ PW := by
            rw [hPW_def, ← Finset.mul_prod_erase _ _ (Finset.mem_univ (⟨i, hi⟩ : Fin h))]
            exact dvd_mul_right _ _
          rw [iteratedDeriv_eval_eq_zero_of_pow_dvd hdvd hk, mul_zero]
        rw [hr_zero, hPW_zero, sub_self]
    rcases iterated_rolle_zero (N := h * J) hg_smooth pts hpts_zeros (by omega) with ⟨ξ, hξ, hg_deriv⟩
    dsimp only [g] at hg_deriv
    rw [iteratedDeriv_sub_smooth (f := r) (g := fun t => c0 * PW.eval t) hr_smooth (contDiff_const.mul (poly_contDiff PW)),
      iteratedDeriv_const_mul_field] at hg_deriv
    have hr_deriv : iteratedDeriv (h * J) r ξ = iteratedDeriv (h * J) f ξ := by
      dsimp only [r]
      rw [iteratedDeriv_sub_smooth (f := f) (g := fun t => Q.eval t) hf (poly_contDiff Q), iteratedDeriv_poly_eq_zero_of_lt hQdeg ξ, sub_zero]
    rw [hr_deriv, iteratedDeriv_monic_poly hPW_monic hPW_deg ξ] at hg_deriv
    have hfac_pos : (0 : ℝ) < ((h * J).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (h * J)
    have hc0_eq : c0 = iteratedDeriv (h * J) f ξ / ((h * J).factorial : ℝ) := by
      have : c0 * ((h * J).factorial : ℝ) = iteratedDeriv (h * J) f ξ := by linarith
      field_simp [hfac_pos.ne']
      linarith
    have hr_x_eq : r x = c0 * PW.eval x := by
      dsimp only [c0]; field_simp [hPW_x_ne]
    have hPW_x_le : |PW.eval x| ≤ (h' : ℝ) ^ (h * J) := by
      rw [hPW_def]
      rw [Polynomial.eval_prod, Finset.abs_prod]
      calc ∏ l : Fin h, |((Polynomial.X - Polynomial.C ((l.1 : ℝ) + 1)) ^ J).eval x|
          = ∏ l : Fin h, |x - ((l.1 : ℝ) + 1)| ^ J := by
            refine Finset.prod_congr rfl (fun l _ => by simp [abs_pow])
        _ ≤ ∏ _l : Fin h, (h' : ℝ) ^ J :=
            real_prod_le_prod _ (fun _ _ => by positivity) (fun l _ => by
              have h1 : (1 : ℝ) ≤ (l.1 : ℝ) + 1 := by have : (0 : ℝ) ≤ (l.1 : ℝ) := Nat.cast_nonneg _; linarith
              have h2 : (l.1 : ℝ) + 1 ≤ (h' : ℝ) := by
                have : l.1 + 1 ≤ h' := le_trans (Nat.succ_le_of_lt l.isLt) hhh'
                exact_mod_cast this
              have habs : |x - ((l.1 : ℝ) + 1)| ≤ (h' : ℝ) := by rw [abs_le]; constructor <;> linarith
              exact pow_le_pow_left₀ (abs_nonneg _) habs J)
        _ = ((h' : ℝ) ^ J) ^ h := by simp
        _ = (h' : ℝ) ^ (h * J) := by rw [← pow_mul, mul_comm]
    have hrx_le : |r x| ≤ ((h' : ℝ) ^ (h * J) / ((h * J).factorial : ℝ)) * M := by
      rw [hr_x_eq, hc0_eq, abs_mul, abs_div, abs_of_pos hfac_pos]
      calc |iteratedDeriv (h * J) f ξ| / ((h * J).factorial : ℝ) * |PW.eval x|
          ≤ M / ((h * J).factorial : ℝ) * (h' : ℝ) ^ (h * J) := by
            apply mul_le_mul (div_le_div_of_nonneg_right (hderiv ξ hξ) (le_of_lt hfac_pos))
              hPW_x_le (abs_nonneg _) (by positivity)
        _ = ((h' : ℝ) ^ (h * J) / ((h * J).factorial : ℝ)) * M := by ring
    calc |f x| = |r x + Q.eval x| := by dsimp only [r]; ring_nf
      _ ≤ |r x| + |Q.eval x| := abs_add_le _ _
      _ ≤ ((h' : ℝ) ^ (h * J) / ((h * J).factorial : ℝ)) * M +
          (h : ℝ) * (J : ℝ) * ((h' : ℝ) * (J : ℝ)) ^ (h * J) * δ := add_le_add hrx_le hQx

/-! ## Section 5: Baker's Theorem (1966) for Rational Primes (Real-Variable Proof) -/

lemma factorial_inv_le_three_div_pow (k : ℕ) (hk : 1 ≤ k) :
    (1 : ℝ) / (k.factorial : ℝ) ≤ (3 / (k : ℝ)) ^ k := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have hterm_le : (k : ℝ) ^ k / (k.factorial : ℝ) ≤ Real.exp (k : ℝ) := by
    have hsum := Real.sum_le_exp_of_nonneg (le_of_lt hk_pos) (k + 1)
    have hmem : k ∈ Finset.range (k + 1) := Finset.mem_range.mpr (Nat.lt_succ_self k)
    have hle := Finset.single_le_sum (f := fun i => (k : ℝ) ^ i / (i.factorial : ℝ))
      (fun i _ => by positivity) hmem
    exact le_trans hle hsum
  have hexp_le : Real.exp (k : ℝ) ≤ (3 : ℝ) ^ k := by
    have h1 : Real.exp 1 ≤ 3 := le_trans (le_of_lt Real.exp_one_lt_d9) (by norm_num)
    calc Real.exp (k : ℝ) = Real.exp ((k : ℕ) * (1 : ℝ)) := by simp
      _ = (Real.exp 1) ^ k := Real.exp_nat_mul 1 k
      _ ≤ 3 ^ k := pow_le_pow_left₀ (le_of_lt (Real.exp_pos 1)) h1 k
  have hcomb : (k : ℝ) ^ k / (k.factorial : ℝ) ≤ (3 : ℝ) ^ k := le_trans hterm_le hexp_le
  rw [div_pow, div_le_div_iff₀ hfac_pos (pow_pos hk_pos k)]
  rw [div_le_iff₀ hfac_pos] at hcomb
  nlinarith

lemma abs_exp_sub_one_le_two_mul {t : ℝ} (ht : |t| ≤ 1) :
    |Real.exp t - 1| ≤ 2 * |t| :=
  Real.abs_exp_sub_one_le ht

lemma iteratedDeriv_exp_mul (a : ℝ) (k : ℕ) (x : ℝ) :
    iteratedDeriv k (fun t => Real.exp (a * t)) x = a ^ k * Real.exp (a * x) := by
  induction k generalizing x with
  | zero => simp [iteratedDeriv_zero]
  | succ k ih =>
    rw [iteratedDeriv_succ']
    have hderiv : deriv (fun t => Real.exp (a * t)) = fun t => a * Real.exp (a * t) := by
      ext t
      have hd : HasDerivAt (fun s => a * s) a t := by simpa using (hasDerivAt_id t).const_mul a
      have he : HasDerivAt (fun s => Real.exp (a * s)) (Real.exp (a * t) * a) t := hd.exp
      rw [he.deriv, mul_comm]
    rw [hderiv, iteratedDeriv_const_mul_field, ih x, pow_succ']
    ring

lemma iteratedDeriv_sum_smooth {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, ContDiff ℝ ⊤ (f i)) (k : ℕ) (x : ℝ) :
    iteratedDeriv k (fun t => ∑ i ∈ s, f i t) x = ∑ i ∈ s, iteratedDeriv k (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [iteratedDeriv_const_zero]
  | insert a s ha ih =>
    have hfa : ContDiff ℝ ⊤ (f a) := hf a (Finset.mem_insert_self a s)
    have hfs : ContDiff ℝ ⊤ (fun t => ∑ i ∈ s, f i t) :=
      ContDiff.sum (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have hfn : (fun t => ∑ i ∈ insert a s, f i t) = fun t => f a t + ∑ i ∈ s, f i t := by
      ext t; exact Finset.sum_insert ha
    rw [hfn, Finset.sum_insert ha]
    have hadd : ∀ (g₁ g₂ : ℝ → ℝ), ContDiff ℝ ⊤ g₁ → ContDiff ℝ ⊤ g₂ →
        ∀ m y, iteratedDeriv m (fun t => g₁ t + g₂ t) y = iteratedDeriv m g₁ y + iteratedDeriv m g₂ y := by
      intro g₁ g₂ hg₁ hg₂ m
      induction m generalizing g₁ g₂ with
      | zero => intro y; simp [iteratedDeriv_zero]
      | succ m ihm =>
        intro y
        rw [iteratedDeriv_succ', iteratedDeriv_succ', iteratedDeriv_succ']
        have hd : deriv (fun t => g₁ t + g₂ t) = fun t => deriv g₁ t + deriv g₂ t := by
          ext t; exact deriv_add (hg₁.differentiable (by simp) t) (hg₂.differentiable (by simp) t)
        rw [hd]
        exact ihm (deriv g₁) (deriv g₂)
          ((hg₁.of_le (by simp : (⊤ : WithTop ℕ∞) + 1 ≤ ⊤)).deriv')
          ((hg₂.of_le (by simp : (⊤ : WithTop ℕ∞) + 1 ≤ ⊤)).deriv') y
    rw [hadd _ _ hfa hfs k x, ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

lemma vandermonde_eq_zero_of_sum_pow_eq_zero {N : ℕ} (v w : Fin N → ℝ)
    (hv : Function.Injective v)
    (hsum : ∀ k : Fin N, ∑ i : Fin N, w i * (v i) ^ k.1 = 0) :
    w = 0 := by
  let M : Matrix (Fin N) (Fin N) ℝ := (Matrix.vandermonde v).transpose
  have hdet : M.det ≠ 0 := by
    rw [Matrix.det_transpose, Matrix.det_vandermonde]
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    apply Finset.prod_ne_zero_iff.mpr
    intro j hj
    rw [Finset.mem_Ioi] at hj
    exact sub_ne_zero.mpr (fun h => ne_of_gt hj (hv h))
  have hMw : M.mulVec w = 0 := by
    ext k
    simp only [M, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.vandermonde_apply,
      Pi.zero_apply]
    have hk := hsum k
    rw [← hk]
    refine Finset.sum_congr rfl (fun i _ => mul_comm _ _)
  have hinv := congrArg (M⁻¹.mulVec ·) hMw
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet),
    Matrix.one_mulVec, Matrix.mulVec_zero] at hinv
  exact hinv

lemma prod_prime_pow_injective {n : ℕ} (p : Fin n → ℕ)
    (hp_pr : ∀ j, (p j).Prime) (hp_inj : Function.Injective p) :
    Function.Injective (fun (e : Fin n → ℕ) => ∏ j : Fin n, (p j) ^ (e j)) := by
  intro e₁ e₂ heq
  funext j
  have hpos : ∀ e : Fin n → ℕ, ∀ i ∈ (Finset.univ : Finset (Fin n)), (p i) ^ (e i) ≠ 0 :=
    fun e i _ => pow_ne_zero _ (hp_pr i).ne_zero
  have hfac : ∀ e : Fin n → ℕ, (∏ i : Fin n, (p i) ^ (e i)).factorization (p j) = e j := by
    intro e
    rw [Nat.factorization_prod (hpos e)]
    have hsum_apply : ∀ (s : Finset (Fin n)) (f : Fin n → ℕ →₀ ℕ) (x : ℕ),
        (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
      intro s f x
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Finsupp.add_apply, ih]
    rw [hsum_apply]
    simp only [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single j]
    · rw [(hp_pr j).factorization_self, mul_one]
    · intro i _ hij
      have hne : p j ≠ p i := fun h => hij (hp_inj h).symm
      rw [(hp_pr i).factorization, Finsupp.single_apply, ite_eq_right_iff.mpr (fun h => absurd h hne.symm), mul_zero]
    · intro h; exact absurd (Finset.mem_univ j) h
  rw [← hfac e₁, ← hfac e₂]
  exact congrArg (fun m => m.factorization (p j)) heq

/-- Derivative expansion of the real-variable Baker auxiliary function `F_m(x)`. -/
lemma baker_aux_deriv_expand {d N_idx : ℕ} (q : Fin d → ℕ)
    (coeff : Fin N_idx → ℝ) (lin : Fin N_idx → Fin d → ℝ) :
    let θ : Fin N_idx → ℝ := fun idx => ∑ j : Fin d, lin idx j * Real.log (q j : ℝ)
    let F : (Fin d → ℕ) → ℝ → ℝ := fun m x =>
      ∑ idx : Fin N_idx, coeff idx * (∏ j : Fin d, (lin idx j) ^ (m j)) * Real.exp (θ idx * x)
    ∀ (k : ℕ) (m : Fin d → ℕ) (x : ℝ),
      iteratedDeriv k (F m) x =
        ∑ f : Fin k → Fin d,
          (∏ i : Fin k, Real.log (q (f i) : ℝ)) *
          F (fun j => m j + (Finset.univ.filter (fun i : Fin k => f i = j)).card) x := by
  classical
  intro θ F k
  have hF_smooth : ∀ m, ContDiff ℝ ⊤ (F m) := fun m =>
    ContDiff.sum (fun idx _ =>
      contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)))
  have hF_deriv : ∀ m x, deriv (F m) x =
      ∑ j : Fin d, Real.log (q j : ℝ) * F (Function.update m j (m j + 1)) x := by
    intro m x
    have h1 : iteratedDeriv 1 (F m) x =
        ∑ idx : Fin N_idx, coeff idx * (∏ j : Fin d, (lin idx j) ^ (m j)) *
          (θ idx * Real.exp (θ idx * x)) := by
      dsimp only [F]
      have hsm : ∀ idx ∈ (Finset.univ : Finset (Fin N_idx)), ContDiff ℝ ⊤
          (fun t : ℝ => coeff idx * (∏ j : Fin d, (lin idx j) ^ (m j)) * Real.exp (θ idx * t)) :=
        fun idx _ => contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))
      rw [iteratedDeriv_sum_smooth _ _ hsm 1 x]
      refine Finset.sum_congr rfl (fun idx _ => ?_)
      rw [iteratedDeriv_const_mul_field, iteratedDeriv_exp_mul, pow_one]
    rw [iteratedDeriv_one] at h1
    rw [h1]
    have h2 : ∀ idx : Fin N_idx,
        coeff idx * (∏ j : Fin d, (lin idx j) ^ (m j)) * (θ idx * Real.exp (θ idx * x)) =
        ∑ j : Fin d, Real.log (q j : ℝ) *
          (coeff idx * (∏ i : Fin d, (lin idx i) ^ (Function.update m j (m j + 1) i)) *
            Real.exp (θ idx * x)) := by
      intro idx
      dsimp only [θ]
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      have hprod : ∏ i : Fin d, (lin idx i) ^ (Function.update m j (m j + 1) i) =
          lin idx j * ∏ i : Fin d, (lin idx i) ^ (m i) := by
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
          ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
        rw [Function.update_self, pow_succ']
        have herase : ∏ i ∈ Finset.univ.erase j, (lin idx i) ^ (Function.update m j (m j + 1) i) =
            ∏ i ∈ Finset.univ.erase j, (lin idx i) ^ (m i) := by
          refine Finset.prod_congr rfl (fun i hi => ?_)
          rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]
        rw [herase]; ring
      rw [hprod]; ring
    simp_rw [h2]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    dsimp only [F]
    rw [Finset.mul_sum]
  induction k with
  | zero =>
    intro m x
    rw [iteratedDeriv_zero]
    have huniq : (Finset.univ : Finset (Fin 0 → Fin d)) = {Fin.elim0} := by
      ext f; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; funext i; exact i.elim0
    rw [huniq, Finset.sum_singleton]
    simp
  | succ k ih =>
    intro m x
    rw [iteratedDeriv_succ']
    have hderiv_eq : deriv (F m) = fun t =>
        ∑ j : Fin d, Real.log (q j : ℝ) * F (Function.update m j (m j + 1)) t := by
      ext t; exact hF_deriv m t
    rw [hderiv_eq]
    rw [iteratedDeriv_sum_smooth _ _ (fun j _ => contDiff_const.mul (hF_smooth _)) k x]
    have hstep : ∀ j : Fin d,
        iteratedDeriv k (fun t => Real.log (q j : ℝ) * F (Function.update m j (m j + 1)) t) x =
        ∑ f : Fin k → Fin d,
          (Real.log (q j : ℝ) * ∏ i : Fin k, Real.log (q (f i) : ℝ)) *
          F (fun j₀ => Function.update m j (m j + 1) j₀ +
            (Finset.univ.filter (fun i : Fin k => f i = j₀)).card) x := by
      intro j
      rw [iteratedDeriv_const_mul_field, ih (Function.update m j (m j + 1)) x, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun f _ => by ring)
    simp_rw [hstep]
    let e : (Fin d × (Fin k → Fin d)) ≃ (Fin (k + 1) → Fin d) :=
      { toFun := fun p => Fin.cons (α := fun _ => Fin d) p.1 p.2
        invFun := fun g => (g 0, fun i => g i.succ)
        left_inv := fun ⟨j, f⟩ => by ext <;> simp
        right_inv := fun g => by
          ext i
          cases i using Fin.cases with
          | zero => simp
          | succ i => simp }
    rw [← Fintype.sum_prod_type']
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl (fun ⟨j, f⟩ _ => ?_)
    dsimp only [e, Equiv.coe_fn_mk]
    have hprod_cons : ∏ i : Fin (k + 1), Real.log (q (Fin.cons (α := fun _ => Fin d) j f i) : ℝ) =
        Real.log (q j : ℝ) * ∏ i : Fin k, Real.log (q (f i) : ℝ) := by
      rw [Fin.prod_univ_succ]; simp
    have hcard_cons : (fun j₀ => Function.update m j (m j + 1) j₀ +
          (Finset.univ.filter (fun i : Fin k => f i = j₀)).card) =
        (fun j₀ => m j₀ + (Finset.univ.filter (fun i : Fin (k + 1) => Fin.cons (α := fun _ => Fin d) j f i = j₀)).card) := by
      funext j₀
      have hsplit : (Finset.univ.filter (fun i : Fin (k + 1) => Fin.cons (α := fun _ => Fin d) j f i = j₀)).card =
          (if j = j₀ then 1 else 0) + (Finset.univ.filter (fun i : Fin k => f i = j₀)).card := by
        rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ]
        simp
      rw [hsplit]
      by_cases hj : j₀ = j
      · subst hj; simp [Function.update_self]; omega
      · rw [Function.update_of_ne hj, ite_eq_right_iff.mpr (fun h => absurd h (Ne.symm hj)), zero_add]
    rw [hprod_cons, hcard_cons]

set_option maxHeartbeats 2000000 in
/-- Baker's Theorem (1966) for rational primes (normalized case with `b ⟨n - 1, _⟩ ≥ 1`). -/
lemma baker_rational_primes_normalized (n : ℕ) (hn : 2 ≤ n) :
    ∃ C : ℝ, ∃ E : ℕ, 0 < C ∧ 1 ≤ E ∧
      ∀ (p : Fin n → ℕ) (_hp_pr : ∀ j, (p j).Prime) (_hp_inj : Function.Injective p)
        (H : ℝ) (_hH : ∀ j, (p j : ℝ) ≤ H) (_hH2 : 2 ≤ H)
        (b : Fin n → ℤ) (B : ℝ) (_hB : ∀ j, |(b j : ℝ)| ≤ B) (_hB2 : 2 ≤ B)
        (_hb_last : 1 ≤ b ⟨n - 1, by omega⟩),
        let Λ : ℝ := ∑ j : Fin n, (b j : ℝ) * Real.log (p j : ℝ)
        Real.exp (-C * (Real.log H) ^ E * (Real.log B) ^ E) ≤ |Λ| := by
  classical
  set d : ℕ := n - 1
  have hd : 1 ≤ d := by omega
  have hdn : d + 1 = n := by omega
  set a_exp : ℕ := 2
  set l_exp : ℕ := 3 * n + 1
  set b_exp : ℕ := 3 * n + 4
  set S : ℕ := n * l_exp
  set E_nat : ℕ := 2 * (S + 2 + b_exp)
  have hE_ge1 : 1 ≤ E_nat := by dsimp only [E_nat, S, l_exp, b_exp]; omega
  set K_base : ℕ := max (6 * n * 60000)
    (max (2 ^ ((S + 1) * d + 2))
      (max (4 * n * l_exp + 10)
        ((d + 2) * (l_exp + 2) * 2 ^ S + 100)))
  have hK_base_ge1 : 1 ≤ K_base := le_trans (by omega) (le_max_left _ _)
  set C_err_nat : ℕ := 20 * (2 ^ S) ^ 2 + 20 * n * l_exp + 20 * (d + 2) * (l_exp + 2) * 2 ^ S + 100
  set C_final : ℝ := ((C_err_nat : ℝ) + 10) * ((18 * (K_base : ℝ)) ^ E_nat)
  have hC_pos : 0 < C_final := by positivity
  refine ⟨C_final, E_nat, hC_pos, hE_ge1, ?_⟩
  intro p hp_pr hp_inj H hH hH2 b B hB hB2 hb_last Λ
  by_cases hΛ1 : 1 ≤ |Λ|
  · have hlogH_pos : 0 ≤ Real.log H := Real.log_nonneg (by linarith)
    have hlogB_pos : 0 ≤ Real.log B := Real.log_nonneg (by linarith)
    have hexp_le1 : Real.exp (-C_final * (Real.log H) ^ E_nat * (Real.log B) ^ E_nat) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have : 0 ≤ C_final * (Real.log H) ^ E_nat * (Real.log B) ^ E_nat := by positivity
      linarith
    exact le_trans hexp_le1 hΛ1
  push Not at hΛ1
  by_contra hlt
  push Not at hlt
  set A : ℝ := max (Real.log H) 2
  set U : ℝ := max (Real.log B) 2
  set D : ℝ := A * U
  have hA2 : 2 ≤ A := le_max_right _ _
  have hU2 : 2 ≤ U := le_max_right _ _
  have hlogH_le_A : Real.log H ≤ A := le_max_left _ _
  have hlogB_le_U : Real.log B ≤ U := le_max_left _ _
  have hA_le_3logH : A ≤ 3 * Real.log H := by
    have hlog2 : (2 : ℝ) / 3 ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
    have hlogH_ge : (2 : ℝ) / 3 ≤ Real.log H := le_trans hlog2 (Real.log_le_log (by norm_num) hH2)
    exact max_le (by linarith) (by linarith)
  have hU_le_3logB : U ≤ 3 * Real.log B := by
    have hlog2 : (2 : ℝ) / 3 ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
    have hlogB_ge : (2 : ℝ) / 3 ≤ Real.log B := le_trans hlog2 (Real.log_le_log (by norm_num) hB2)
    exact max_le (by linarith) (by linarith)
  have hD4 : 4 ≤ D := by dsimp only [D]; nlinarith
  have hD_le : D ≤ 9 * Real.log H * Real.log B := by
    dsimp only [D]
    have : 0 ≤ Real.log H := Real.log_nonneg (by linarith)
    have : 0 ≤ Real.log B := Real.log_nonneg (by linarith)
    nlinarith
  set K : ℕ := K_base * Nat.ceil D
  have hceilD_ge1 : 1 ≤ Nat.ceil D := Nat.one_le_iff_ne_zero.mpr (by
    intro h0; have := Nat.ceil_eq_zero.mp h0; linarith)
  have hK_ge_base : K_base ≤ K := Nat.le_mul_of_pos_right K_base hceilD_ge1
  have hK_ge_D : D ≤ (K : ℝ) := by
    have h1 : D ≤ (Nat.ceil D : ℝ) := Nat.le_ceil D
    have h2 : (Nat.ceil D : ℝ) ≤ (K : ℝ) := by
      dsimp only [K]; push_cast
      have : (1 : ℝ) ≤ (K_base : ℝ) := by exact_mod_cast hK_base_ge1
      nlinarith
    exact le_trans h1 h2
  have hK_ge_A : A ≤ (K : ℝ) := le_trans (by dsimp only [D]; nlinarith) hK_ge_D
  have hK_ge_U : U ≤ (K : ℝ) := le_trans (by dsimp only [D]; nlinarith) hK_ge_D
  have hK_le : (K : ℝ) ≤ 18 * (K_base : ℝ) * Real.log H * Real.log B := by
    have h1 : (Nat.ceil D : ℝ) ≤ D + 1 := (Nat.ceil_lt_add_one (by linarith)).le
    have h2 : D + 1 ≤ 2 * D := by linarith
    have h3 : (K : ℝ) ≤ 2 * (K_base : ℝ) * D := by
      dsimp only [K]; push_cast
      have : (0 : ℝ) ≤ (K_base : ℝ) := Nat.cast_nonneg _
      nlinarith
    have : (0 : ℝ) ≤ (K_base : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hΛ_bound : |Λ| < Real.exp (-((C_err_nat : ℝ) + 10) * (K : ℝ) ^ E_nat) := by
    have hpow : (K : ℝ) ^ E_nat ≤ (18 * (K_base : ℝ)) ^ E_nat * (Real.log H) ^ E_nat * (Real.log B) ^ E_nat := by
      have h0 : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg _
      calc (K : ℝ) ^ E_nat
          ≤ (18 * (K_base : ℝ) * Real.log H * Real.log B) ^ E_nat := pow_le_pow_left₀ h0 hK_le E_nat
        _ = (18 * (K_base : ℝ)) ^ E_nat * (Real.log H) ^ E_nat * (Real.log B) ^ E_nat := by ring
    have hexp_le : Real.exp (-C_final * (Real.log H) ^ E_nat * (Real.log B) ^ E_nat) ≤
        Real.exp (-((C_err_nat : ℝ) + 10) * (K : ℝ) ^ E_nat) := by
      apply Real.exp_le_exp.mpr
      dsimp only [C_final]
      have hpos : (0 : ℝ) < (C_err_nat : ℝ) + 10 := by positivity
      nlinarith
    exact lt_of_lt_of_le hlt hexp_le
  set h0 : ℕ := K ^ a_exp
  set Q : ℕ := K
  set M_end : ℕ := K ^ b_exp
  let M_fn : ℕ → ℕ := fun s => 2 ^ (S - s) * M_end
  let h_fn : ℕ → ℕ := fun s => Q ^ s * h0
  set L : ℕ := K ^ l_exp - 1
  have hK_ge4 : 4 ≤ K := by
    have : 4 ≤ K_base := le_trans (by omega) (le_max_left _ _)
    omega
  have hL1 : L + 1 = K ^ l_exp := Nat.sub_add_cancel (Nat.one_le_pow l_exp K (by omega))
  set N : ℕ := (L + 1) ^ n
  set M0 : ℕ := M_fn 0
  set R : ℕ := h0 * (M0 + 1) ^ d
  let q : Fin d → ℕ := fun j => p ⟨j.1, by omega⟩
  set p_last : ℕ := p ⟨d, by omega⟩
  set b_n : ℕ := (b ⟨d, by omega⟩).toNat
  have hb_d : 1 ≤ b ⟨d, by omega⟩ := by simpa [d] using hb_last
  have hb_n_eq : (b_n : ℤ) = b ⟨d, by omega⟩ := Int.toNat_of_nonneg (by omega)
  have hb_n_pos : 1 ≤ b_n := by omega
  have hb_n_le_B : (b_n : ℝ) ≤ B := by
    have h1 := hB ⟨d, by omega⟩
    rw [← hb_n_eq] at h1
    push_cast at h1
    rw [abs_of_nonneg (Nat.cast_nonneg b_n)] at h1
    exact h1
  set B_nat : ℕ := Nat.ceil B
  have hB_le_Bnat : B ≤ (B_nat : ℝ) := Nat.le_ceil B
  have hBnat_le_2B : (B_nat : ℝ) ≤ 2 * B := by
    have := (Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ B)).le; linarith
  have hb_le_Bnat : ∀ j : Fin n, |b j| ≤ (B_nat : ℤ) := by
    intro j
    have h1 : |(b j : ℝ)| ≤ (B_nat : ℝ) := le_trans (hB j) hB_le_Bnat
    exact_mod_cast h1
  set H_nat : ℕ := Nat.floor H
  have hp_le_Hnat : ∀ j : Fin n, p j ≤ H_nat := fun j => Nat.le_floor (hH j)
  have hHnat_le_H : (H_nat : ℝ) ≤ H := Nat.floor_le (by linarith)
  have hHnat_ge2 : 2 ≤ H_nat := Nat.le_floor hH2
  have hBnat_ge2 : 2 ≤ B_nat := by
    have : (2 : ℝ) ≤ (B_nat : ℝ) := le_trans hB2 hB_le_Bnat
    exact_mod_cast this
  let e_col : Fin N ≃ (Fin n → Fin (L + 1)) := by
    have hcard : Fintype.card (Fin n → Fin (L + 1)) = N := by
      simp [Fintype.card_pi, Fintype.card_fin, N]
    exact (Fintype.equivFinOfCardEq hcard).symm
  let e_row : Fin R ≃ (Fin h0 × (Fin d → Fin (M0 + 1))) := by
    have hcard : Fintype.card (Fin h0 × (Fin d → Fin (M0 + 1))) = R := by
      simp [Fintype.card_prod, Fintype.card_pi, Fintype.card_fin, R]
    exact (Fintype.equivFinOfCardEq hcard).symm
  let W_int : (Fin d → ℕ) → (Fin n → Fin (L + 1)) → ℤ := fun m lam =>
    ∏ j : Fin d, ((b_n : ℤ) * ((lam ⟨j.1, by omega⟩).1 : ℤ) -
      b ⟨j.1, by omega⟩ * ((lam ⟨d, by omega⟩).1 : ℤ)) ^ (m j)
  let α_nat : (Fin n → Fin (L + 1)) → ℕ := fun lam =>
    ∏ j : Fin n, (p j) ^ (lam j).1
  set E_mat : ℕ := (2 * B_nat * (L + 1)) ^ (d * M0) * H_nat ^ (n * L * h0)
  have hE_mat_pos : 1 ≤ E_mat := Nat.mul_pos
    (Nat.one_le_pow _ _ (by positivity))
    (Nat.one_le_pow _ _ (by omega))
  let A_mat : Fin R → Fin N → ℤ := fun r c =>
    let lm := e_row r
    let lam := e_col c
    W_int (fun j => (lm.2 j).1) lam * ((α_nat lam : ℤ) ^ (lm.1.1 + 1))
  have hA_bound : ∀ r c, |A_mat r c| ≤ (E_mat : ℤ) := by
    intro r c
    dsimp only [A_mat]
    have hα_abs : |(α_nat (e_col c) : ℤ)| = (α_nat (e_col c) : ℤ) := abs_of_nonneg (Nat.cast_nonneg _)
    rw [abs_mul, abs_pow, hα_abs]
    have hW_le : |W_int (fun j => ((e_row r).2 j).1) (e_col c)| ≤ ((2 * B_nat * (L + 1)) ^ (d * M0) : ℤ) := by
      dsimp only [W_int]
      rw [Finset.abs_prod]
      have hfac : ∀ j : Fin d,
          |((b_n : ℤ) * (((e_col c) ⟨j.1, by omega⟩).1 : ℤ) -
            b ⟨j.1, by omega⟩ * (((e_col c) ⟨d, by omega⟩).1 : ℤ)) ^ ((e_row r).2 j).1| ≤
          ((2 * B_nat * (L + 1)) ^ M0 : ℤ) := by
        intro j
        rw [abs_pow]
        have hbase : |(b_n : ℤ) * (((e_col c) ⟨j.1, by omega⟩).1 : ℤ) -
            b ⟨j.1, by omega⟩ * (((e_col c) ⟨d, by omega⟩).1 : ℤ)| ≤ (2 * B_nat * (L + 1) : ℤ) := by
          have h1 : |b_n * (((e_col c) ⟨j.1, by omega⟩).1 : ℤ)| ≤ (B_nat * (L + 1) : ℤ) := by
            rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (Nat.cast_nonneg _)]
            have hbn : (b_n : ℤ) ≤ (B_nat : ℤ) := by
              have := hb_le_Bnat ⟨d, by omega⟩
              rw [← hb_n_eq, abs_of_nonneg (Nat.cast_nonneg _)] at this; exact this
            have hl : (((e_col c) ⟨j.1, by omega⟩).1 : ℤ) ≤ ((L + 1) : ℤ) := by
              exact_mod_cast le_of_lt ((e_col c) ⟨j.1, by omega⟩).isLt
            exact mul_le_mul hbn hl (Nat.cast_nonneg _) (Nat.cast_nonneg _)
          have h2 : |b ⟨j.1, by omega⟩ * (((e_col c) ⟨d, by omega⟩).1 : ℤ)| ≤ (B_nat * (L + 1) : ℤ) := by
            have hl_abs : |(((e_col c) ⟨d, by omega⟩).1 : ℤ)| = (((e_col c) ⟨d, by omega⟩).1 : ℤ) :=
              abs_of_nonneg (Nat.cast_nonneg _)
            rw [abs_mul, hl_abs]
            have hl : (((e_col c) ⟨d, by omega⟩).1 : ℤ) ≤ ((L + 1) : ℤ) := by
              exact_mod_cast le_of_lt ((e_col c) ⟨d, by omega⟩).isLt
            exact mul_le_mul (hb_le_Bnat ⟨j.1, by omega⟩) hl (Nat.cast_nonneg _) (Nat.cast_nonneg _)
          have := abs_sub ((b_n : ℤ) * (((e_col c) ⟨j.1, by omega⟩).1 : ℤ))
            (b ⟨j.1, by omega⟩ * (((e_col c) ⟨d, by omega⟩).1 : ℤ))
          push_cast at h1 h2 ⊢; linarith
        have hexp : ((e_row r).2 j).1 ≤ M0 := Nat.le_of_lt_succ ((e_row r).2 j).isLt
        calc |(b_n : ℤ) * (((e_col c) ⟨j.1, by omega⟩).1 : ℤ) -
              b ⟨j.1, by omega⟩ * (((e_col c) ⟨d, by omega⟩).1 : ℤ)| ^ ((e_row r).2 j).1
            ≤ (2 * B_nat * (L + 1) : ℤ) ^ ((e_row r).2 j).1 :=
              pow_le_pow_left₀ (abs_nonneg _) hbase _
          _ ≤ (2 * B_nat * (L + 1) : ℤ) ^ M0 :=
              pow_le_pow_right₀ (by push_cast; nlinarith) hexp
      have hprod_le : ∀ s : Finset (Fin d),
          ∏ j ∈ s, |((b_n : ℤ) * (((e_col c) ⟨j.1, by omega⟩).1 : ℤ) -
            b ⟨j.1, by omega⟩ * (((e_col c) ⟨d, by omega⟩).1 : ℤ)) ^ ((e_row r).2 j).1| ≤
          ∏ _j ∈ s, ((2 * B_nat * (L + 1)) ^ M0 : ℤ) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.prod_insert ha]
          exact mul_le_mul (hfac a) ih (Finset.prod_nonneg (fun _ _ => abs_nonneg _)) (by positivity)
      calc ∏ j : Fin d, |((b_n : ℤ) * (((e_col c) ⟨j.1, by omega⟩).1 : ℤ) -
            b ⟨j.1, by omega⟩ * (((e_col c) ⟨d, by omega⟩).1 : ℤ)) ^ ((e_row r).2 j).1|
          ≤ ∏ _j : Fin d, ((2 * B_nat * (L + 1)) ^ M0 : ℤ) := hprod_le Finset.univ
        _ = (((2 * B_nat * (L + 1)) ^ M0 : ℤ)) ^ d := by simp
        _ = ((2 * B_nat * (L + 1)) ^ (d * M0) : ℤ) := by rw [← pow_mul, mul_comm M0 d]
    have hα_le : ((α_nat (e_col c) : ℤ) ^ ((e_row r).1.1 + 1)) ≤ (H_nat ^ (n * L * h0) : ℤ) := by
      have h1 : α_nat (e_col c) ≤ H_nat ^ (n * L) := by
        dsimp only [α_nat]
        calc ∏ j : Fin n, (p j) ^ ((e_col c) j).1
            ≤ ∏ _j : Fin n, H_nat ^ L := by
              apply Finset.prod_le_prod'
              intro j _
              calc (p j) ^ ((e_col c) j).1
                  ≤ H_nat ^ ((e_col c) j).1 := Nat.pow_le_pow_left (hp_le_Hnat j) _
                _ ≤ H_nat ^ L := Nat.pow_le_pow_right (by omega) (Nat.le_of_lt_succ ((e_col c) j).isLt)
          _ = (H_nat ^ L) ^ n := by simp
          _ = H_nat ^ (n * L) := by rw [← pow_mul, mul_comm]
      have h2 : (α_nat (e_col c)) ^ ((e_row r).1.1 + 1) ≤ H_nat ^ (n * L * h0) := by
        calc (α_nat (e_col c)) ^ ((e_row r).1.1 + 1)
            ≤ (H_nat ^ (n * L)) ^ ((e_row r).1.1 + 1) := Nat.pow_le_pow_left h1 _
          _ ≤ (H_nat ^ (n * L)) ^ h0 := Nat.pow_le_pow_right (Nat.one_le_pow _ _ (by omega))
              (Nat.succ_le_of_lt (e_row r).1.isLt)
          _ = H_nat ^ (n * L * h0) := by rw [← pow_mul]
      exact_mod_cast h2
    have hmul := mul_le_mul hW_le hα_le (by positivity) (by positivity)
    exact_mod_cast hmul
  have h2R_le_N : 2 * R ≤ N := by
    have hM0_pos : 1 ≤ M0 := by
      dsimp only [M0, M_fn, M_end]
      exact Nat.mul_pos (Nat.one_le_pow _ _ (by omega)) (Nat.one_le_pow _ _ (by omega))
    have hM0_1 : M0 + 1 ≤ 2 ^ (S + 1) * K ^ b_exp := by
      have : M0 + 1 ≤ 2 * M0 := by omega
      calc M0 + 1 ≤ 2 * (2 ^ S * K ^ b_exp) := this
        _ = 2 ^ (S + 1) * K ^ b_exp := by rw [pow_succ']; ring
    have hK_ge_2pow : 2 ^ ((S + 1) * d + 2) ≤ K :=
      le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hK_ge_base
    have hexp_le : 2 + d * b_exp + 1 ≤ n * l_exp := by
      dsimp only [d, l_exp, b_exp]
      have hmul : (n - 1) * (3 * n + 4) + (3 * n + 4) = n * (3 * n + 4) := by
        cases n with | zero => omega | succ m => simp [add_mul]
      nlinarith
    calc 2 * R = 2 * K ^ 2 * (M0 + 1) ^ d := by dsimp only [R, h0, a_exp]; ring
      _ ≤ 2 * K ^ 2 * (2 ^ (S + 1) * K ^ b_exp) ^ d :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hM0_1 d)
      _ = 2 ^ ((S + 1) * d + 1) * K ^ (2 + d * b_exp) := by
          rw [mul_pow (2 ^ (S + 1)) (K ^ b_exp) d, ← pow_mul, ← pow_mul, pow_succ', pow_add, mul_comm b_exp d]; ring
      _ ≤ K * K ^ (2 + d * b_exp) := by
          apply Nat.mul_le_mul_right
          exact le_trans (Nat.pow_le_pow_right (by omega) (by omega)) hK_ge_2pow
      _ = K ^ (2 + d * b_exp + 1) := by rw [pow_succ']
      _ ≤ K ^ (n * l_exp) := Nat.pow_le_pow_right (by omega) hexp_le
      _ = N := by dsimp only [N]; rw [hL1, ← pow_mul, mul_comm]
  have hN_pos : 1 ≤ N := Nat.one_le_pow _ _ (by omega)
  rcases siegel_lemma h2R_le_N hN_pos hE_mat_pos A_mat hA_bound with
    ⟨x_vec, hx_ne, hx_bound, hx_zero⟩
  let c_int : (Fin n → Fin (L + 1)) → ℤ := fun lam => x_vec (e_col.symm lam)
  have hc_ne : c_int ≠ 0 := by
    intro h0; apply hx_ne; funext i
    have := congrFun h0 (e_col i)
    simpa [c_int] using this
  have hc_bound : ∀ lam, |(c_int lam : ℝ)| ≤ (2 * N * E_mat : ℝ) := by
    intro lam; exact_mod_cast hx_bound (e_col.symm lam)
  let G_int : (Fin d → ℕ) → ℕ → ℤ := fun m l =>
    ∑ lam : Fin n → Fin (L + 1), c_int lam * W_int m lam * ((α_nat lam : ℤ) ^ l)
  have hG_step0 : ∀ (l : ℕ) (_hl1 : 1 ≤ l) (_hlh : l ≤ h0) (m : Fin d → ℕ),
      (∑ j : Fin d, m j) ≤ M0 → G_int m l = 0 := by
    intro l hl1 hlh m hm
    let r : Fin R := e_row.symm (⟨l - 1, by omega⟩, fun j => ⟨m j, by
      have hmj : m j ≤ ∑ i : Fin d, m i := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      omega⟩)
    have hr := hx_zero r
    have hl_eq : l - 1 + 1 = l := by omega
    have hsum_eq : ∑ i : Fin N, A_mat r i * x_vec i = G_int m l := by
      dsimp only [G_int]
      rw [← Equiv.sum_comp e_col]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      dsimp only [A_mat, c_int, r]
      rw [Equiv.apply_symm_apply, Equiv.symm_apply_apply, hl_eq]
      ring
    rw [← hsum_eq]; exact hr
  let β : Fin d → ℝ := fun j => -(b ⟨j.1, by omega⟩ : ℝ) / (b_n : ℝ)
  let δ_Λ : ℝ := Λ / (b_n : ℝ)
  let lin : Fin N → Fin d → ℝ := fun idx j =>
    (((e_col idx) ⟨j.1, by omega⟩).1 : ℝ) + (((e_col idx) ⟨d, by omega⟩).1 : ℝ) * β j
  let θ : Fin N → ℝ := fun idx => ∑ j : Fin d, lin idx j * Real.log (q j : ℝ)
  let η : Fin N → ℝ := fun idx => ∑ j : Fin n, (((e_col idx) j).1 : ℝ) * Real.log (p j : ℝ)
  let F : (Fin d → ℕ) → ℝ → ℝ := fun m x =>
    ∑ idx : Fin N, (c_int (e_col idx) : ℝ) * (∏ j : Fin d, (lin idx j) ^ (m j)) * Real.exp (θ idx * x)
  have hF_smooth : ∀ m, ContDiff ℝ ⊤ (F m) := fun m =>
    ContDiff.sum (fun idx _ =>
      contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)))
  have hη_sub_θ : ∀ idx : Fin N, η idx - θ idx = (((e_col idx) ⟨d, by omega⟩).1 : ℝ) * δ_Λ := by
    intro idx
    have hΛ_split : Λ = (∑ j : Fin d, (b ⟨j.1, by omega⟩ : ℝ) * Real.log (q j : ℝ)) +
        (b_n : ℝ) * Real.log (p_last : ℝ) := by
      dsimp only [Λ, q, p_last]
      have h := Fin.sum_univ_castSucc (f := fun j : Fin (d + 1) => (b ⟨j.1, by omega⟩ : ℝ) * Real.log (p ⟨j.1, by omega⟩ : ℝ))
      have hcast : ∑ j : Fin n, (b j : ℝ) * Real.log (p j : ℝ) =
          ∑ j : Fin (d + 1), (b ⟨j.1, by omega⟩ : ℝ) * Real.log (p ⟨j.1, by omega⟩ : ℝ) := by
        refine Fintype.sum_equiv (finCongr hdn.symm) _ _ (fun j => by simp [finCongr])
      rw [hcast, h]
      simp only [Fin.val_castSucc, Fin.val_last, ← hb_n_eq]; push_cast; rfl
    have hη_split : η idx = (∑ j : Fin d, (((e_col idx) ⟨j.1, by omega⟩).1 : ℝ) * Real.log (q j : ℝ)) +
        (((e_col idx) ⟨d, by omega⟩).1 : ℝ) * Real.log (p_last : ℝ) := by
      dsimp only [η, q, p_last]
      have hcast : ∑ j : Fin n, (((e_col idx) j).1 : ℝ) * Real.log (p j : ℝ) =
          ∑ j : Fin (d + 1), (((e_col idx) ⟨j.1, by omega⟩).1 : ℝ) * Real.log (p ⟨j.1, by omega⟩ : ℝ) := by
        refine Fintype.sum_equiv (finCongr hdn.symm) _ _ (fun j => by simp [finCongr])
      rw [hcast, Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
    have hθ_split : θ idx = (∑ j : Fin d, (((e_col idx) ⟨j.1, by omega⟩).1 : ℝ) * Real.log (q j : ℝ)) +
        (((e_col idx) ⟨d, by omega⟩).1 : ℝ) * (∑ j : Fin d, β j * Real.log (q j : ℝ)) := by
      dsimp only [θ, lin]
      simp_rw [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
    have hβ_sum : Real.log (p_last : ℝ) - ∑ j : Fin d, β j * Real.log (q j : ℝ) = δ_Λ := by
      dsimp only [δ_Λ, β]
      have hbn_ne : (b_n : ℝ) ≠ 0 := by exact_mod_cast (by omega : b_n ≠ 0)
      rw [hΛ_split]
      have : ∑ j : Fin d, -(b ⟨j.1, by omega⟩ : ℝ) / (b_n : ℝ) * Real.log (q j : ℝ) =
          -(∑ j : Fin d, (b ⟨j.1, by omega⟩ : ℝ) * Real.log (q j : ℝ)) / (b_n : ℝ) := by
        rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl (fun j _ => by ring)
      rw [this]
      field_simp [hbn_ne]
      ring
    rw [hη_split, hθ_split]
    calc (∑ j : Fin d, (((e_col idx) ⟨j.1, by omega⟩).1 : ℝ) * Real.log (q j : ℝ)) +
          (((e_col idx) ⟨d, by omega⟩).1 : ℝ) * Real.log (p_last : ℝ) -
          ((∑ j : Fin d, (((e_col idx) ⟨j.1, by omega⟩).1 : ℝ) * Real.log (q j : ℝ)) +
            (((e_col idx) ⟨d, by omega⟩).1 : ℝ) * (∑ j : Fin d, β j * Real.log (q j : ℝ)))
        = (((e_col idx) ⟨d, by omega⟩).1 : ℝ) * (Real.log (p_last : ℝ) - ∑ j : Fin d, β j * Real.log (q j : ℝ)) := by ring
      _ = (((e_col idx) ⟨d, by omega⟩).1 : ℝ) * δ_Λ := by rw [hβ_sum]
  have hexp_η : ∀ (idx : Fin N) (l : ℕ), Real.exp (η idx * (l : ℝ)) = ((α_nat (e_col idx) : ℝ) ^ l) := by
    intro idx l
    dsimp only [η, α_nat]
    rw [Finset.sum_mul, Real.exp_sum]
    push_cast
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl (fun j _ => ?_)
    have hp_pos : (0 : ℝ) < (p j : ℝ) := by exact_mod_cast (hp_pr j).pos
    rw [mul_assoc, mul_comm (Real.log (p j : ℝ)), ← mul_assoc, ← Nat.cast_mul, Real.exp_nat_mul,
      Real.exp_log hp_pos, pow_mul]
  have hW_rel : ∀ (m : Fin d → ℕ) (idx : Fin N),
      (b_n : ℝ) ^ (∑ j : Fin d, m j) * (∏ j : Fin d, (lin idx j) ^ (m j)) = (W_int m (e_col idx) : ℝ) := by
    intro m idx
    dsimp only [W_int, lin, β]
    rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    push_cast
    refine Finset.prod_congr rfl (fun j _ => ?_)
    rw [← mul_pow]
    congr 1
    have hbn_ne : (b_n : ℝ) ≠ 0 := by exact_mod_cast (by omega : b_n ≠ 0)
    field_simp [hbn_ne]
    ring
  have hG_real : ∀ (m : Fin d → ℕ) (l : ℕ),
      (G_int m l : ℝ) / (b_n : ℝ) ^ (∑ j : Fin d, m j) =
      ∑ idx : Fin N, (c_int (e_col idx) : ℝ) * (∏ j : Fin d, (lin idx j) ^ (m j)) *
        Real.exp (η idx * (l : ℝ)) := by
    intro m l
    have hbn_pow_ne : (b_n : ℝ) ^ (∑ j : Fin d, m j) ≠ 0 :=
      pow_ne_zero _ (by exact_mod_cast (by omega : b_n ≠ 0))
    rw [div_eq_iff hbn_pow_ne]
    dsimp only [G_int]
    rw [← Equiv.sum_comp e_col]
    push_cast
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun idx _ => ?_)
    rw [hexp_η idx l, ← hW_rel m idx]
    ring
  have hη_nonneg : ∀ idx : Fin N, 0 ≤ η idx := fun idx =>
    Finset.sum_nonneg (fun j _ => mul_nonneg (Nat.cast_nonneg _)
      (Real.log_nonneg (by exact_mod_cast (hp_pr j).one_le)))
  have hη_le : ∀ idx : Fin N, η idx ≤ (n : ℝ) * (L : ℝ) * A := by
    intro idx
    dsimp only [η]
    calc ∑ j : Fin n, (((e_col idx) j).1 : ℝ) * Real.log (p j : ℝ)
        ≤ ∑ _j : Fin n, ((L : ℝ) * A) := by
          apply Finset.sum_le_sum; intro j _
          have hl : (((e_col idx) j).1 : ℝ) ≤ (L : ℝ) := by
            exact_mod_cast Nat.le_of_lt_succ ((e_col idx) j).isLt
          have hp : Real.log (p j : ℝ) ≤ A :=
            le_trans (Real.log_le_log (by exact_mod_cast (hp_pr j).pos) (hH j)) hlogH_le_A
          exact mul_le_mul hl hp (Real.log_nonneg (by exact_mod_cast (hp_pr j).one_le)) (Nat.cast_nonneg _)
      _ = (n : ℝ) * (L : ℝ) * A := by simp [mul_assoc]
  have hδΛ_le : |δ_Λ| ≤ |Λ| := by
    dsimp only [δ_Λ]
    rw [abs_div, abs_of_pos (by exact_mod_cast hb_n_pos : (0 : ℝ) < (b_n : ℝ))]
    exact div_le_self (abs_nonneg _) (by exact_mod_cast hb_n_pos)
  have hθ_abs_le : ∀ idx : Fin N, |θ idx| ≤ 2 * (n : ℝ) * (L : ℝ) * A := by
    intro idx
    have hdiff := hη_sub_θ idx
    have hθ_eq : θ idx = η idx - (((e_col idx) ⟨d, by omega⟩).1 : ℝ) * δ_Λ := by linarith
    rw [hθ_eq]
    have hl : (((e_col idx) ⟨d, by omega⟩).1 : ℝ) ≤ (L : ℝ) := by
      exact_mod_cast Nat.le_of_lt_succ ((e_col idx) ⟨d, by omega⟩).isLt
    have h2 : |(((e_col idx) ⟨d, by omega⟩).1 : ℝ) * δ_Λ| ≤ (L : ℝ) := by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      have : |δ_Λ| ≤ 1 := le_trans hδΛ_le (le_of_lt hΛ1)
      nlinarith only [hl, this, (Nat.cast_nonneg _ : (0 : ℝ) ≤ (((e_col idx) ⟨d, by omega⟩).1 : ℝ))]
    have h1 := abs_sub (η idx) ((((e_col idx) ⟨d, by omega⟩).1 : ℝ) * δ_Λ)
    rw [abs_of_nonneg (hη_nonneg idx)] at h1
    have hηl := hη_le idx
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hL0 : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg _
    have h1nA : (1 : ℝ) ≤ (n : ℝ) * A := by nlinarith only [hn2, hA2]
    have hLnLA : (L : ℝ) ≤ (n : ℝ) * (L : ℝ) * A := by
      calc (L : ℝ) = (L : ℝ) * 1 := (mul_one _).symm
        _ ≤ (L : ℝ) * ((n : ℝ) * A) := mul_le_mul_of_nonneg_left h1nA hL0
        _ = (n : ℝ) * (L : ℝ) * A := by ring
    linarith only [h1, h2, hηl, hLnLA]
  have hW_abs_le : ∀ (m : Fin d → ℕ) (idx : Fin N),
      |∏ j : Fin d, (lin idx j) ^ (m j)| ≤ (2 * B * ((L : ℝ) + 1)) ^ (∑ j : Fin d, m j) := by
    intro m idx
    rw [Finset.abs_prod, ← Finset.prod_pow_eq_pow_sum]
    apply real_prod_le_prod _ (fun _ _ => abs_nonneg _)
    intro j _
    rw [abs_pow]
    apply pow_le_pow_left₀ (abs_nonneg _)
    dsimp only [lin, β]
    have hl1 : (((e_col idx) ⟨j.1, by omega⟩).1 : ℝ) ≤ (L : ℝ) + 1 := by
      exact_mod_cast le_of_lt ((e_col idx) ⟨j.1, by omega⟩).isLt
    have hl2 : (((e_col idx) ⟨d, by omega⟩).1 : ℝ) ≤ (L : ℝ) + 1 := by
      exact_mod_cast le_of_lt ((e_col idx) ⟨d, by omega⟩).isLt
    have hβ : |-(b ⟨j.1, by omega⟩ : ℝ) / (b_n : ℝ)| ≤ B := by
      rw [abs_div, abs_neg, abs_of_pos (by exact_mod_cast hb_n_pos : (0 : ℝ) < (b_n : ℝ))]
      exact le_trans (div_le_self (abs_nonneg _) (by exact_mod_cast hb_n_pos)) (hB ⟨j.1, by omega⟩)
    calc |(((e_col idx) ⟨j.1, by omega⟩).1 : ℝ) + (((e_col idx) ⟨d, by omega⟩).1 : ℝ) *
            (-(b ⟨j.1, by omega⟩ : ℝ) / (b_n : ℝ))|
        ≤ |(((e_col idx) ⟨j.1, by omega⟩).1 : ℝ)| +
          |(((e_col idx) ⟨d, by omega⟩).1 : ℝ) * (-(b ⟨j.1, by omega⟩ : ℝ) / (b_n : ℝ))| := abs_add_le _ _
      _ = (((e_col idx) ⟨j.1, by omega⟩).1 : ℝ) +
          (((e_col idx) ⟨d, by omega⟩).1 : ℝ) * |-(b ⟨j.1, by omega⟩ : ℝ) / (b_n : ℝ)| := by
          rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (Nat.cast_nonneg _)]
      _ ≤ ((L : ℝ) + 1) + ((L : ℝ) + 1) * B := by
          have : (0 : ℝ) ≤ ((e_col idx) ⟨d, by omega⟩).1 := Nat.cast_nonneg _
          nlinarith
      _ ≤ 2 * B * ((L : ℝ) + 1) := by nlinarith
  set hS : ℕ := h_fn S
  have hS_eq : hS = K ^ (S + 2) := by
    dsimp only [hS, h_fn, Q, h0, a_exp]; rw [← pow_add]
  have h_fn_le_hS : ∀ s ≤ S, h_fn s ≤ hS := fun s hs => by
    dsimp only [hS, h_fn]
    exact Nat.mul_le_mul_right h0 (Nat.pow_le_pow_right (by omega) hs)
  have hL_hS_Λ : (L : ℝ) * (hS : ℝ) * |Λ| ≤ 1 := by
    have hK_pos : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast (by omega : 1 ≤ K)
    have h1 : (L : ℝ) * (hS : ℝ) ≤ (K : ℝ) ^ (l_exp + S + 2) := by
      have hL_le : (L : ℝ) ≤ (K : ℝ) ^ l_exp := by
        have : L ≤ K ^ l_exp := by omega
        exact_mod_cast this
      have hhS_eq : (hS : ℝ) = (K : ℝ) ^ (S + 2) := by exact_mod_cast hS_eq
      calc (L : ℝ) * (hS : ℝ) = (L : ℝ) * (K : ℝ) ^ (S + 2) := by rw [hhS_eq]
        _ ≤ (K : ℝ) ^ l_exp * (K : ℝ) ^ (S + 2) := mul_le_mul_of_nonneg_right hL_le (by positivity)
        _ = (K : ℝ) ^ (l_exp + S + 2) := by rw [← pow_add, ← add_assoc]
    have hexp_le : l_exp + S + 2 ≤ E_nat := by dsimp only [E_nat, S, l_exp, b_exp]; omega
    have h2 : (L : ℝ) * (hS : ℝ) ≤ (K : ℝ) ^ E_nat :=
      le_trans h1 (pow_le_pow_right₀ hK_pos hexp_le)
    have h3 : (K : ℝ) ^ E_nat ≤ Real.exp (((C_err_nat : ℝ) + 10) * (K : ℝ) ^ E_nat) := by
      have hadd := Real.add_one_le_exp (((C_err_nat : ℝ) + 10) * (K : ℝ) ^ E_nat)
      have hc0 : (0 : ℝ) ≤ (C_err_nat : ℝ) := Nat.cast_nonneg _
      have hKE0 : (0 : ℝ) ≤ (K : ℝ) ^ E_nat := by positivity
      nlinarith only [hadd, hc0, hKE0]
    calc (L : ℝ) * (hS : ℝ) * |Λ|
        ≤ (K : ℝ) ^ E_nat * Real.exp (-((C_err_nat : ℝ) + 10) * (K : ℝ) ^ E_nat) := by
          exact mul_le_mul h2 (le_of_lt hΛ_bound) (abs_nonneg _) (by positivity)
      _ ≤ Real.exp (((C_err_nat : ℝ) + 10) * (K : ℝ) ^ E_nat) *
          Real.exp (-((C_err_nat : ℝ) + 10) * (K : ℝ) ^ E_nat) := by
          exact mul_le_mul_of_nonneg_right h3 (le_of_lt (Real.exp_pos _))
      _ = 1 := by rw [← Real.exp_add, show ((C_err_nat : ℝ) + 10) * (K : ℝ) ^ E_nat + -((C_err_nat : ℝ) + 10) * (K : ℝ) ^ E_nat = 0 by ring, Real.exp_zero]
  set Err_0 : ℝ := (N : ℝ) * (2 * (N : ℝ) * (E_mat : ℝ)) *
    (2 * B * ((L : ℝ) + 1)) ^ M0 * Real.exp ((n : ℝ) * (L : ℝ) * (hS : ℝ) * A) *
    (2 * (L : ℝ) * (hS : ℝ))
  have hErr_0_nonneg : 0 ≤ Err_0 := by positivity
  have hFG_diff : ∀ (m : Fin d → ℕ) (_hm : (∑ j : Fin d, m j) ≤ M0)
      (l : ℕ) (_hl1 : 1 ≤ l) (_hlS : l ≤ hS),
      |F m (l : ℝ) - (G_int m l : ℝ) / (b_n : ℝ) ^ (∑ j : Fin d, m j)| ≤ Err_0 * |Λ| := by
    intro m hm l hl1 hlS
    rw [hG_real m l]
    dsimp only [F]
    rw [← Finset.sum_sub_distrib]
    calc |∑ idx : Fin N, ((c_int (e_col idx) : ℝ) * (∏ j : Fin d, (lin idx j) ^ (m j)) * Real.exp (θ idx * (l : ℝ)) -
            (c_int (e_col idx) : ℝ) * (∏ j : Fin d, (lin idx j) ^ (m j)) * Real.exp (η idx * (l : ℝ)))|
        ≤ ∑ idx : Fin N, |(c_int (e_col idx) : ℝ) * (∏ j : Fin d, (lin idx j) ^ (m j)) *
            (Real.exp (θ idx * (l : ℝ)) - Real.exp (η idx * (l : ℝ)))| := by
          refine le_trans (Finset.abs_sum_le_sum_abs _ _) (le_of_eq ?_)
          refine Finset.sum_congr rfl (fun idx _ => by congr 1; ring)
      _ ≤ ∑ _idx : Fin N, ((2 * (N : ℝ) * (E_mat : ℝ)) *
            (2 * B * ((L : ℝ) + 1)) ^ M0 * Real.exp ((n : ℝ) * (L : ℝ) * (hS : ℝ) * A) *
            (2 * (L : ℝ) * (hS : ℝ)) * |Λ|) := by
          apply Finset.sum_le_sum; intro idx _
          rw [abs_mul, abs_mul]
          have h1 : |(c_int (e_col idx) : ℝ)| ≤ 2 * (N : ℝ) * (E_mat : ℝ) := by
            simpa [mul_assoc] using hc_bound (e_col idx)
          have h2 : |∏ j : Fin d, (lin idx j) ^ (m j)| ≤ (2 * B * ((L : ℝ) + 1)) ^ M0 :=
            le_trans (hW_abs_le m idx) (pow_le_pow_right₀ (by have hL0 : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg _; nlinarith only [hB2, hL0]) hm)
          have h3 : |Real.exp (θ idx * (l : ℝ)) - Real.exp (η idx * (l : ℝ))| ≤
              Real.exp ((n : ℝ) * (L : ℝ) * (hS : ℝ) * A) * (2 * (L : ℝ) * (hS : ℝ)) * |Λ| := by
            have hfac : Real.exp (θ idx * (l : ℝ)) - Real.exp (η idx * (l : ℝ)) =
                Real.exp (η idx * (l : ℝ)) *
                  (Real.exp (-(((e_col idx) ⟨d, by omega⟩).1 : ℝ) * δ_Λ * (l : ℝ)) - 1) := by
              rw [mul_sub, mul_one, ← Real.exp_add]
              congr 2
              have h := hη_sub_θ idx
              calc θ idx * (l : ℝ)
                  = (η idx - (((e_col idx) ⟨d, by omega⟩).1 : ℝ) * δ_Λ) * (l : ℝ) := by rw [← h]; ring
                _ = η idx * (l : ℝ) + -(((e_col idx) ⟨d, by omega⟩).1 : ℝ) * δ_Λ * (l : ℝ) := by ring
            rw [hfac, abs_mul, abs_of_pos (Real.exp_pos _)]
            have ht_abs : |-(((e_col idx) ⟨d, by omega⟩).1 : ℝ) * δ_Λ * (l : ℝ)| ≤
                (L : ℝ) * (hS : ℝ) * |Λ| := by
              have h1a : |(((e_col idx) ⟨d, by omega⟩).1 : ℝ)| = (((e_col idx) ⟨d, by omega⟩).1 : ℝ) :=
                abs_of_nonneg (Nat.cast_nonneg _)
              have h2a : |(l : ℝ)| = (l : ℝ) := abs_of_nonneg (Nat.cast_nonneg _)
              rw [abs_mul, abs_mul, abs_neg, h1a, h2a]
              have hl_le : (((e_col idx) ⟨d, by omega⟩).1 : ℝ) ≤ (L : ℝ) := by
                exact_mod_cast Nat.le_of_lt_succ ((e_col idx) ⟨d, by omega⟩).isLt
              have hllS : (l : ℝ) ≤ (hS : ℝ) := by exact_mod_cast hlS
              calc (((e_col idx) ⟨d, by omega⟩).1 : ℝ) * |δ_Λ| * (l : ℝ)
                  ≤ (L : ℝ) * |Λ| * (hS : ℝ) :=
                    mul_le_mul (mul_le_mul hl_le hδΛ_le (abs_nonneg _) (Nat.cast_nonneg _))
                      hllS (Nat.cast_nonneg _) (by positivity)
                _ = (L : ℝ) * (hS : ℝ) * |Λ| := by ring
            have hexp_diff : |Real.exp (-(((e_col idx) ⟨d, by omega⟩).1 : ℝ) * δ_Λ * (l : ℝ)) - 1| ≤
                2 * (L : ℝ) * (hS : ℝ) * |Λ| := by
              have := abs_exp_sub_one_le_two_mul (le_trans ht_abs hL_hS_Λ)
              linarith
            have hexp_η_le : Real.exp (η idx * (l : ℝ)) ≤ Real.exp ((n : ℝ) * (L : ℝ) * (hS : ℝ) * A) := by
              apply Real.exp_le_exp.mpr
              have hllS : (l : ℝ) ≤ (hS : ℝ) := by exact_mod_cast hlS
              calc η idx * (l : ℝ) ≤ ((n : ℝ) * (L : ℝ) * A) * (hS : ℝ) :=
                    mul_le_mul (hη_le idx) hllS (Nat.cast_nonneg _) (by positivity)
                _ = (n : ℝ) * (L : ℝ) * (hS : ℝ) * A := by ring
            calc Real.exp (η idx * (l : ℝ)) *
                  |Real.exp (-(((e_col idx) ⟨d, by omega⟩).1 : ℝ) * δ_Λ * (l : ℝ)) - 1|
                ≤ Real.exp ((n : ℝ) * (L : ℝ) * (hS : ℝ) * A) * (2 * (L : ℝ) * (hS : ℝ) * |Λ|) :=
                  mul_le_mul hexp_η_le hexp_diff (abs_nonneg _) (le_of_lt (Real.exp_pos _))
              _ = Real.exp ((n : ℝ) * (L : ℝ) * (hS : ℝ) * A) * (2 * (L : ℝ) * (hS : ℝ)) * |Λ| := by ring
          calc |(c_int (e_col idx) : ℝ)| * |∏ j : Fin d, (lin idx j) ^ (m j)| *
                |Real.exp (θ idx * (l : ℝ)) - Real.exp (η idx * (l : ℝ))|
              ≤ (2 * (N : ℝ) * (E_mat : ℝ)) * (2 * B * ((L : ℝ) + 1)) ^ M0 *
                (Real.exp ((n : ℝ) * (L : ℝ) * (hS : ℝ) * A) * (2 * (L : ℝ) * (hS : ℝ)) * |Λ|) :=
                mul_le_mul (mul_le_mul h1 h2 (abs_nonneg _) (by positivity)) h3 (abs_nonneg _) (by positivity)
            _ = (2 * (N : ℝ) * (E_mat : ℝ)) * (2 * B * ((L : ℝ) + 1)) ^ M0 *
                Real.exp ((n : ℝ) * (L : ℝ) * (hS : ℝ) * A) * (2 * (L : ℝ) * (hS : ℝ)) * |Λ| := by ring
      _ = Err_0 * |Λ| := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          dsimp only [Err_0]; ring
  have hGlobal_err :
      4 * B ^ M0 * (hS : ℝ) * (M0 : ℝ) * ((hS : ℝ) * (M0 : ℝ)) ^ (hS * M0) *
        ((d : ℝ) * A) ^ M0 * Err_0 * |Λ| < 1 := by
    have hK_r1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast (by omega : 1 ≤ K)
    have hpref_pos : 0 < 4 * B ^ M0 * (hS : ℝ) * (M0 : ℝ) * ((hS : ℝ) * (M0 : ℝ)) ^ (hS * M0) *
        ((d : ℝ) * A) ^ M0 * Err_0 := by
      dsimp only [Err_0]
      have hM0p : 0 < M0 := Nat.mul_pos (Nat.one_le_pow _ _ (by omega)) (Nat.one_le_pow _ _ (by omega))
      have hhSp : 0 < hS := by rw [hS_eq]; exact Nat.one_le_pow _ _ (by omega)
      have hLp : 0 < L := by
        have h1 : 1 ≤ l_exp := by dsimp only [l_exp]; omega
        have h2 : 4 ≤ K ^ l_exp := le_trans (by omega : 4 ≤ 4 ^ 1)
          (le_trans (Nat.pow_le_pow_right (by omega) h1) (Nat.pow_le_pow_left hK_ge4 l_exp))
        omega
      positivity
    have h_x_le_exp : ∀ x : ℝ, 0 ≤ x → x ≤ Real.exp x := fun x _ => by
      have := Real.add_one_le_exp x; linarith
    have hB_le_exp : B ≤ Real.exp U := by
      have := Real.exp_log (by linarith : (0 : ℝ) < B)
      rw [← this]; exact Real.exp_le_exp.mpr hlogB_le_U
    have hH_le_exp : H ≤ Real.exp A := by
      have := Real.exp_log (by linarith : (0 : ℝ) < H)
      rw [← this]; exact Real.exp_le_exp.mpr hlogH_le_A
    have hM0_r : (M0 : ℝ) = (2 ^ S : ℝ) * (K : ℝ) ^ b_exp := by
      dsimp only [M0, M_fn, M_end]; push_cast; rfl
    have hhS_r : (hS : ℝ) = (K : ℝ) ^ (S + 2) := by exact_mod_cast hS_eq
    have hN_r : (N : ℝ) = (K : ℝ) ^ (n * l_exp) := by
      dsimp only [N]; rw [hL1, ← pow_mul, mul_comm]; push_cast; rfl
    have hL1_r : (L : ℝ) + 1 = (K : ℝ) ^ l_exp := by exact_mod_cast hL1
    have hL_le_K : (L : ℝ) ≤ (K : ℝ) ^ l_exp := by linarith
    have hf1 : (4 : ℝ) ≤ Real.exp (2 * (K : ℝ) ^ E_nat) := by
      have h1 : (4 : ℝ) ≤ Real.exp 2 := by
        have h2 : (2 : ℝ) ≤ Real.exp 1 := by have := Real.exp_one_gt_d9; linarith
        calc (4 : ℝ) = 2 ^ 2 := by norm_num
          _ ≤ (Real.exp 1) ^ 2 := pow_le_pow_left₀ (by norm_num) h2 2
          _ = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
      exact le_trans h1 (Real.exp_le_exp.mpr (by
        have : (1 : ℝ) ≤ (K : ℝ) ^ E_nat := one_le_pow₀ hK_r1
        linarith))
    have hf2 : B ^ M0 ≤ Real.exp ((2 ^ S : ℝ) * (K : ℝ) ^ E_nat) := by
      calc B ^ M0 ≤ (Real.exp U) ^ M0 := pow_le_pow_left₀ (by linarith) hB_le_exp M0
        _ = Real.exp ((M0 : ℝ) * U) := by rw [← Real.exp_nat_mul]
        _ ≤ Real.exp ((2 ^ S : ℝ) * (K : ℝ) ^ E_nat) := by
            apply Real.exp_le_exp.mpr
            rw [hM0_r]
            have hexp : b_exp + 1 ≤ E_nat := by dsimp only [E_nat, S, l_exp, b_exp]; omega
            calc (2 ^ S : ℝ) * (K : ℝ) ^ b_exp * U
                ≤ (2 ^ S : ℝ) * (K : ℝ) ^ b_exp * (K : ℝ) := by
                  apply mul_le_mul_of_nonneg_left hK_ge_U (by positivity)
              _ = (2 ^ S : ℝ) * (K : ℝ) ^ (b_exp + 1) := by rw [mul_assoc, ← pow_succ]
              _ ≤ (2 ^ S : ℝ) * (K : ℝ) ^ E_nat :=
                  mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hK_r1 hexp) (by positivity)
    have hf3 : (hS : ℝ) * (M0 : ℝ) * ((hS : ℝ) * (M0 : ℝ)) ^ (hS * M0) ≤
        Real.exp (2 * ((2 ^ S : ℝ) ^ 2) * (K : ℝ) ^ E_nat) := by
      have hprod_le : (hS : ℝ) * (M0 : ℝ) ≤ (2 ^ S : ℝ) * (K : ℝ) ^ (S + 2 + b_exp) := by
        rw [hhS_r, hM0_r, pow_add]; ring_nf; exact le_rfl
      have hbase : (hS : ℝ) * (M0 : ℝ) ≤ Real.exp ((hS : ℝ) * (M0 : ℝ)) := h_x_le_exp _ (by positivity)
      calc (hS : ℝ) * (M0 : ℝ) * ((hS : ℝ) * (M0 : ℝ)) ^ (hS * M0)
          = ((hS : ℝ) * (M0 : ℝ)) ^ (hS * M0 + 1) := by rw [pow_succ']
        _ ≤ (Real.exp ((hS : ℝ) * (M0 : ℝ))) ^ (hS * M0 + 1) :=
            pow_le_pow_left₀ (by positivity) hbase _
        _ = Real.exp (((hS * M0 + 1 : ℕ) : ℝ) * ((hS : ℝ) * (M0 : ℝ))) := by rw [← Real.exp_nat_mul]
        _ ≤ Real.exp (2 * ((2 ^ S : ℝ) ^ 2) * (K : ℝ) ^ E_nat) := by
            apply Real.exp_le_exp.mpr
            have h1 : ((hS * M0 + 1 : ℕ) : ℝ) ≤ 2 * ((hS : ℝ) * (M0 : ℝ)) := by
              have hge1 : 1 ≤ hS * M0 := Nat.mul_pos (by rw [hS_eq]; exact Nat.one_le_pow _ _ (by omega))
                (Nat.mul_pos (Nat.one_le_pow _ _ (by omega)) (Nat.one_le_pow _ _ (by omega)))
              have : hS * M0 + 1 ≤ 2 * (hS * M0) := by omega
              exact_mod_cast this
            have hsq : ((hS : ℝ) * (M0 : ℝ)) * ((hS : ℝ) * (M0 : ℝ)) ≤
                ((2 ^ S : ℝ) ^ 2) * (K : ℝ) ^ E_nat := by
              calc ((hS : ℝ) * (M0 : ℝ)) * ((hS : ℝ) * (M0 : ℝ))
                  ≤ ((2 ^ S : ℝ) * (K : ℝ) ^ (S + 2 + b_exp)) * ((2 ^ S : ℝ) * (K : ℝ) ^ (S + 2 + b_exp)) :=
                    mul_le_mul hprod_le hprod_le (by positivity) (by positivity)
                _ = ((2 ^ S : ℝ) ^ 2) * (K : ℝ) ^ E_nat := by
                    dsimp only [E_nat]; rw [show 2 * (S + 2 + b_exp) = (S + 2 + b_exp) + (S + 2 + b_exp) by ring, pow_add]; ring
            nlinarith
    have hf4 : ((d : ℝ) * A) ^ M0 ≤ Real.exp ((d : ℝ) * (2 ^ S : ℝ) * (K : ℝ) ^ E_nat) := by
      calc ((d : ℝ) * A) ^ M0
          ≤ (Real.exp ((d : ℝ) * A)) ^ M0 := pow_le_pow_left₀ (by positivity) (h_x_le_exp _ (by positivity)) M0
        _ = Real.exp ((M0 : ℝ) * ((d : ℝ) * A)) := by rw [← Real.exp_nat_mul]
        _ ≤ Real.exp ((d : ℝ) * (2 ^ S : ℝ) * (K : ℝ) ^ E_nat) := by
            apply Real.exp_le_exp.mpr
            rw [hM0_r]
            have hexp : b_exp + 1 ≤ E_nat := by dsimp only [E_nat, S, l_exp, b_exp]; omega
            calc (2 ^ S : ℝ) * (K : ℝ) ^ b_exp * ((d : ℝ) * A)
                = (d : ℝ) * (2 ^ S : ℝ) * ((K : ℝ) ^ b_exp * A) := by ring
              _ ≤ (d : ℝ) * (2 ^ S : ℝ) * ((K : ℝ) ^ b_exp * (K : ℝ)) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hK_ge_A (by positivity)) (by positivity)
              _ = (d : ℝ) * (2 ^ S : ℝ) * (K : ℝ) ^ (b_exp + 1) := by rw [← pow_succ]
              _ ≤ (d : ℝ) * (2 ^ S : ℝ) * (K : ℝ) ^ E_nat :=
                  mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hK_r1 hexp) (by positivity)
    have hf5 : Err_0 ≤ Real.exp (((10 * n * l_exp + 10 * (d + 2) * (l_exp + 2) * 2 ^ S + 20 : ℕ) : ℝ) * (K : ℝ) ^ E_nat) := by
      have hpiece1 : (N : ℝ) * (2 * (N : ℝ)) * (2 * (L : ℝ) * (hS : ℝ)) ≤
          Real.exp ((4 * (n : ℝ) * (l_exp : ℝ) + 4) * (K : ℝ) ^ E_nat) := by
        have hN_exp : (N : ℝ) ≤ Real.exp ((n : ℝ) * (l_exp : ℝ) * (K : ℝ)) := by
          rw [hN_r]
          calc (K : ℝ) ^ (n * l_exp) ≤ (Real.exp (K : ℝ)) ^ (n * l_exp) :=
                pow_le_pow_left₀ (by positivity) (h_x_le_exp _ (by positivity)) _
            _ = Real.exp (((n * l_exp : ℕ) : ℝ) * (K : ℝ)) := by rw [← Real.exp_nat_mul]
            _ = Real.exp ((n : ℝ) * (l_exp : ℝ) * (K : ℝ)) := by push_cast; rfl
        have hLhS_exp : (L : ℝ) * (hS : ℝ) ≤ Real.exp ((K : ℝ) ^ E_nat) := by
          have h1 : (L : ℝ) * (hS : ℝ) ≤ (K : ℝ) ^ E_nat := by
            rw [hhS_r]
            have hexp : l_exp + (S + 2) ≤ E_nat := by dsimp only [E_nat, S, l_exp, b_exp]; omega
            calc (L : ℝ) * (K : ℝ) ^ (S + 2) ≤ (K : ℝ) ^ l_exp * (K : ℝ) ^ (S + 2) :=
                  mul_le_mul_of_nonneg_right hL_le_K (by positivity)
              _ = (K : ℝ) ^ (l_exp + (S + 2)) := by rw [← pow_add]
              _ ≤ (K : ℝ) ^ E_nat := pow_le_pow_right₀ hK_r1 hexp
          exact le_trans h1 (h_x_le_exp _ (by positivity))
        calc (N : ℝ) * (2 * (N : ℝ)) * (2 * (L : ℝ) * (hS : ℝ))
            = 4 * ((N : ℝ) * (N : ℝ)) * ((L : ℝ) * (hS : ℝ)) := by ring
          _ ≤ Real.exp (2 * (K : ℝ) ^ E_nat) *
              (Real.exp ((n : ℝ) * (l_exp : ℝ) * (K : ℝ)) * Real.exp ((n : ℝ) * (l_exp : ℝ) * (K : ℝ))) *
              Real.exp ((K : ℝ) ^ E_nat) := by
              apply mul_le_mul (mul_le_mul hf1 (mul_le_mul hN_exp hN_exp (by positivity) (by positivity))
                (by positivity) (by positivity)) hLhS_exp (by positivity) (by positivity)
          _ = Real.exp (2 * (K : ℝ) ^ E_nat + (n : ℝ) * (l_exp : ℝ) * (K : ℝ) +
                (n : ℝ) * (l_exp : ℝ) * (K : ℝ) + (K : ℝ) ^ E_nat) := by
              rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
          _ ≤ Real.exp ((4 * (n : ℝ) * (l_exp : ℝ) + 4) * (K : ℝ) ^ E_nat) := by
              apply Real.exp_le_exp.mpr
              have hK_le_KE : (K : ℝ) ≤ (K : ℝ) ^ E_nat := by
                simpa using pow_le_pow_right₀ hK_r1 hE_ge1
              have : (0 : ℝ) ≤ (K : ℝ) ^ E_nat := by positivity
              have : (0 : ℝ) ≤ (n : ℝ) * (l_exp : ℝ) := by positivity
              nlinarith
      have hpiece2 : (E_mat : ℝ) * (2 * B * ((L : ℝ) + 1)) ^ M0 ≤
          Real.exp (((2 * (d + 1) * (l_exp + 2) * 2 ^ S + 2 : ℕ) : ℝ) * (K : ℝ) ^ E_nat) := by
        have hBterm : (2 * (B_nat : ℝ) * ((L : ℝ) + 1)) ^ (d * M0) * (2 * B * ((L : ℝ) + 1)) ^ M0 ≤
            (4 * B * (K : ℝ) ^ l_exp) ^ ((d + 1) * M0) := by
          have h1 : 2 * (B_nat : ℝ) * ((L : ℝ) + 1) ≤ 4 * B * (K : ℝ) ^ l_exp := by
            rw [hL1_r]
            have hpos : (0 : ℝ) ≤ (K : ℝ) ^ l_exp := by positivity
            nlinarith only [hBnat_le_2B, hB2, hpos]
          have h2 : 2 * B * ((L : ℝ) + 1) ≤ 4 * B * (K : ℝ) ^ l_exp := by
            rw [hL1_r]
            have hpos : (0 : ℝ) ≤ (K : ℝ) ^ l_exp := by positivity
            nlinarith only [hBnat_le_2B, hB2, hpos]
          calc (2 * (B_nat : ℝ) * ((L : ℝ) + 1)) ^ (d * M0) * (2 * B * ((L : ℝ) + 1)) ^ M0
              ≤ (4 * B * (K : ℝ) ^ l_exp) ^ (d * M0) * (4 * B * (K : ℝ) ^ l_exp) ^ M0 :=
                mul_le_mul (pow_le_pow_left₀ (by positivity) h1 _) (pow_le_pow_left₀ (by positivity) h2 _)
                  (by positivity) (by positivity)
            _ = (4 * B * (K : ℝ) ^ l_exp) ^ ((d + 1) * M0) := by rw [← pow_add, add_mul, one_mul]
        have h4BK : 4 * B * (K : ℝ) ^ l_exp ≤ Real.exp (((l_exp + 2 : ℕ) : ℝ) * (K : ℝ)) := by
          have h4e : (4 : ℝ) ≤ Real.exp (K : ℝ) := by
            have h1 : (4 : ℝ) ≤ Real.exp 2 := by
              have h2 : (2 : ℝ) ≤ Real.exp 1 := by have := Real.exp_one_gt_d9; linarith
              calc (4 : ℝ) = 2 ^ 2 := by norm_num
                _ ≤ (Real.exp 1) ^ 2 := pow_le_pow_left₀ (by norm_num) h2 2
                _ = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
            have hK2 : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast (by omega : 2 ≤ K)
            exact le_trans h1 (Real.exp_le_exp.mpr hK2)
          have hKe : (K : ℝ) ^ l_exp ≤ Real.exp ((l_exp : ℝ) * (K : ℝ)) := by
            calc (K : ℝ) ^ l_exp ≤ (Real.exp (K : ℝ)) ^ l_exp :=
                  pow_le_pow_left₀ (by positivity) (h_x_le_exp _ (by positivity)) l_exp
              _ = Real.exp ((l_exp : ℝ) * (K : ℝ)) := by rw [← Real.exp_nat_mul]
          calc 4 * B * (K : ℝ) ^ l_exp
              ≤ Real.exp (K : ℝ) * Real.exp U * Real.exp ((l_exp : ℝ) * (K : ℝ)) :=
                mul_le_mul (mul_le_mul h4e hB_le_exp (by linarith) (by positivity)) hKe (by positivity) (by positivity)
            _ = Real.exp ((K : ℝ) + U + (l_exp : ℝ) * (K : ℝ)) := by rw [← Real.exp_add, ← Real.exp_add]
            _ ≤ Real.exp (((l_exp + 2 : ℕ) : ℝ) * (K : ℝ)) := by
                apply Real.exp_le_exp.mpr; push_cast; linarith
        have hHterm : (H_nat : ℝ) ^ (n * L * h0) ≤ Real.exp (2 * (K : ℝ) ^ E_nat) := by
          calc (H_nat : ℝ) ^ (n * L * h0)
              ≤ (Real.exp A) ^ (n * L * h0) :=
                pow_le_pow_left₀ (by positivity) (le_trans hHnat_le_H hH_le_exp) _
            _ = Real.exp (((n * L * h0 : ℕ) : ℝ) * A) := by rw [← Real.exp_nat_mul]
            _ ≤ Real.exp (2 * (K : ℝ) ^ E_nat) := by
                apply Real.exp_le_exp.mpr
                have hn_le_K : (n : ℝ) ≤ (K : ℝ) := by
                  have : n ≤ K_base := le_trans (by omega) (le_max_left _ _)
                  exact_mod_cast le_trans this hK_ge_base
                have hh0_r : (h0 : ℝ) = (K : ℝ) ^ 2 := by dsimp only [h0, a_exp]; push_cast; rfl
                have hexp : 1 + l_exp + 2 + 1 ≤ E_nat := by dsimp only [E_nat, S, l_exp, b_exp]; omega
                push_cast
                calc (n : ℝ) * (L : ℝ) * (h0 : ℝ) * A
                    ≤ (K : ℝ) * (K : ℝ) ^ l_exp * (K : ℝ) ^ 2 * (K : ℝ) := by
                      rw [hh0_r]
                      apply mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul hn_le_K hL_le_K (by positivity) (by positivity)) (by positivity))
                        hK_ge_A (by positivity) (by positivity)
                  _ = (K : ℝ) ^ (1 + l_exp + 2 + 1) := by ring
                  _ ≤ (K : ℝ) ^ E_nat := pow_le_pow_right₀ hK_r1 hexp
                  _ ≤ 2 * (K : ℝ) ^ E_nat := by
                    have hpos : (0 : ℝ) ≤ (K : ℝ) ^ E_nat := by positivity
                    linarith only [hpos]
        have hEmat_r : (E_mat : ℝ) = (2 * (B_nat : ℝ) * ((L : ℝ) + 1)) ^ (d * M0) * (H_nat : ℝ) ^ (n * L * h0) := by
          dsimp only [E_mat]; push_cast; rfl
        rw [hEmat_r]
        calc (2 * (B_nat : ℝ) * ((L : ℝ) + 1)) ^ (d * M0) * (H_nat : ℝ) ^ (n * L * h0) * (2 * B * ((L : ℝ) + 1)) ^ M0
            = ((2 * (B_nat : ℝ) * ((L : ℝ) + 1)) ^ (d * M0) * (2 * B * ((L : ℝ) + 1)) ^ M0) * (H_nat : ℝ) ^ (n * L * h0) := by ring
          _ ≤ (4 * B * (K : ℝ) ^ l_exp) ^ ((d + 1) * M0) * Real.exp (2 * (K : ℝ) ^ E_nat) :=
              mul_le_mul hBterm hHterm (by positivity) (by positivity)
          _ ≤ (Real.exp (((l_exp + 2 : ℕ) : ℝ) * (K : ℝ))) ^ ((d + 1) * M0) * Real.exp (2 * (K : ℝ) ^ E_nat) :=
              mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h4BK _) (by positivity)
          _ = Real.exp ((((d + 1) * M0 : ℕ) : ℝ) * (((l_exp + 2 : ℕ) : ℝ) * (K : ℝ)) + 2 * (K : ℝ) ^ E_nat) := by
              rw [← Real.exp_nat_mul, ← Real.exp_add]
          _ ≤ Real.exp (((2 * (d + 1) * (l_exp + 2) * 2 ^ S + 2 : ℕ) : ℝ) * (K : ℝ) ^ E_nat) := by
              apply Real.exp_le_exp.mpr
              have hexp : b_exp + 1 ≤ E_nat := by dsimp only [E_nat, S, l_exp, b_exp]; omega
              push_cast
              rw [hM0_r]
              have hle : (K : ℝ) ^ b_exp * (K : ℝ) ≤ (K : ℝ) ^ E_nat := by
                rw [← pow_succ]; exact pow_le_pow_right₀ hK_r1 hexp
              have hc : (0 : ℝ) ≤ ((d : ℝ) + 1) * ((l_exp : ℝ) + 2) * (2 : ℝ) ^ S := by positivity
              have hKE : (0 : ℝ) ≤ (K : ℝ) ^ E_nat := by positivity
              nlinarith only [hle, hc, hKE]
      have hpiece3 : Real.exp ((n : ℝ) * (L : ℝ) * (hS : ℝ) * A) ≤ Real.exp ((K : ℝ) ^ E_nat) := by
        apply Real.exp_le_exp.mpr
        have hn_le_K : (n : ℝ) ≤ (K : ℝ) := by
          have : n ≤ K_base := le_trans (by omega) (le_max_left _ _)
          exact_mod_cast le_trans this hK_ge_base
        have hexp : 1 + l_exp + (S + 2) + 1 ≤ E_nat := by dsimp only [E_nat, S, l_exp, b_exp]; omega
        calc (n : ℝ) * (L : ℝ) * (hS : ℝ) * A
            ≤ (K : ℝ) * (K : ℝ) ^ l_exp * (K : ℝ) ^ (S + 2) * (K : ℝ) := by
              rw [hhS_r]
              apply mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul hn_le_K hL_le_K (by positivity) (by positivity)) (by positivity))
                hK_ge_A (by positivity) (by positivity)
          _ = (K : ℝ) ^ (1 + l_exp + (S + 2) + 1) := by ring
          _ ≤ (K : ℝ) ^ E_nat := pow_le_pow_right₀ hK_r1 hexp
      dsimp only [Err_0]
      calc (N : ℝ) * (2 * (N : ℝ) * (E_mat : ℝ)) * (2 * B * ((L : ℝ) + 1)) ^ M0 *
            Real.exp ((n : ℝ) * (L : ℝ) * (hS : ℝ) * A) * (2 * (L : ℝ) * (hS : ℝ))
          = ((N : ℝ) * (2 * (N : ℝ)) * (2 * (L : ℝ) * (hS : ℝ))) *
            ((E_mat : ℝ) * (2 * B * ((L : ℝ) + 1)) ^ M0) *
            Real.exp ((n : ℝ) * (L : ℝ) * (hS : ℝ) * A) := by ring
        _ ≤ Real.exp ((4 * (n : ℝ) * (l_exp : ℝ) + 4) * (K : ℝ) ^ E_nat) *
            Real.exp (((2 * (d + 1) * (l_exp + 2) * 2 ^ S + 2 : ℕ) : ℝ) * (K : ℝ) ^ E_nat) *
            Real.exp ((K : ℝ) ^ E_nat) :=
            mul_le_mul (mul_le_mul hpiece1 hpiece2 (by positivity) (by positivity)) hpiece3 (by positivity) (by positivity)
        _ = Real.exp (((4 * (n : ℝ) * (l_exp : ℝ) + 4) +
              ((2 * (d + 1) * (l_exp + 2) * 2 ^ S + 2 : ℕ) : ℝ) + 1) * (K : ℝ) ^ E_nat) := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp (((10 * n * l_exp + 10 * (d + 2) * (l_exp + 2) * 2 ^ S + 20 : ℕ) : ℝ) * (K : ℝ) ^ E_nat) := by
            apply Real.exp_le_exp.mpr
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            push_cast
            have hnl : (0 : ℝ) ≤ (n : ℝ) * (l_exp : ℝ) := by positivity
            have hl2 : (0 : ℝ) ≤ ((l_exp : ℝ) + 2) * (2 : ℝ) ^ S := by positivity
            have hd0 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg _
            nlinarith only [hnl, hl2, hd0]
    have hpref_le : 4 * B ^ M0 * (hS : ℝ) * (M0 : ℝ) * ((hS : ℝ) * (M0 : ℝ)) ^ (hS * M0) *
        ((d : ℝ) * A) ^ M0 * Err_0 ≤ Real.exp ((C_err_nat : ℝ) * (K : ℝ) ^ E_nat) := by
      calc 4 * B ^ M0 * (hS : ℝ) * (M0 : ℝ) * ((hS : ℝ) * (M0 : ℝ)) ^ (hS * M0) *
            ((d : ℝ) * A) ^ M0 * Err_0
          = 4 * B ^ M0 * ((hS : ℝ) * (M0 : ℝ) * ((hS : ℝ) * (M0 : ℝ)) ^ (hS * M0)) *
            ((d : ℝ) * A) ^ M0 * Err_0 := by ring
        _ ≤ Real.exp (2 * (K : ℝ) ^ E_nat) * Real.exp ((2 ^ S : ℝ) * (K : ℝ) ^ E_nat) *
            Real.exp (2 * ((2 ^ S : ℝ) ^ 2) * (K : ℝ) ^ E_nat) *
            Real.exp ((d : ℝ) * (2 ^ S : ℝ) * (K : ℝ) ^ E_nat) *
            Real.exp (((10 * n * l_exp + 10 * (d + 2) * (l_exp + 2) * 2 ^ S + 20 : ℕ) : ℝ) * (K : ℝ) ^ E_nat) := by
            apply mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul hf1 hf2 (by positivity) (by positivity))
              hf3 (by positivity) (by positivity)) hf4 (by positivity) (by positivity)) hf5 (by positivity) (by positivity)
        _ = Real.exp ((2 + (2 ^ S : ℝ) + 2 * ((2 ^ S : ℝ) ^ 2) + (d : ℝ) * (2 ^ S : ℝ) +
              ((10 * n * l_exp + 10 * (d + 2) * (l_exp + 2) * 2 ^ S + 20 : ℕ) : ℝ)) * (K : ℝ) ^ E_nat) := by
            rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp ((C_err_nat : ℝ) * (K : ℝ) ^ E_nat) := by
            apply Real.exp_le_exp.mpr
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            dsimp only [C_err_nat]; push_cast
            have h2S : (1 : ℝ) ≤ (2 : ℝ) ^ S := one_le_pow₀ (by norm_num)
            have h2S_sq : (2 : ℝ) ^ S ≤ ((2 : ℝ) ^ S) ^ 2 := by nlinarith only [h2S]
            have hnl : (0 : ℝ) ≤ (n : ℝ) * (l_exp : ℝ) := by positivity
            have hd2S : (0 : ℝ) ≤ (d : ℝ) * (2 : ℝ) ^ S := by positivity
            have hl2S : (0 : ℝ) ≤ (l_exp : ℝ) * (2 : ℝ) ^ S := by positivity
            have hd0 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg _
            have hl0 : (0 : ℝ) ≤ (l_exp : ℝ) := Nat.cast_nonneg _
            nlinarith only [h2S, h2S_sq, hnl, hd2S, hl2S, hd0, hl0]
    calc 4 * B ^ M0 * (hS : ℝ) * (M0 : ℝ) * ((hS : ℝ) * (M0 : ℝ)) ^ (hS * M0) *
          ((d : ℝ) * A) ^ M0 * Err_0 * |Λ|
        < Real.exp ((C_err_nat : ℝ) * (K : ℝ) ^ E_nat) *
          Real.exp (-((C_err_nat : ℝ) + 10) * (K : ℝ) ^ E_nat) := by
          have := mul_lt_mul_of_pos_left hΛ_bound hpref_pos
          exact lt_of_lt_of_le this (mul_le_mul_of_nonneg_right hpref_le (le_of_lt (Real.exp_pos _)))
      _ = Real.exp (-10 * (K : ℝ) ^ E_nat) := by rw [← Real.exp_add]; congr 1; ring
      _ < 1 := by
          rw [Real.exp_lt_one_iff]
          have : (0 : ℝ) < (K : ℝ) ^ E_nat := by positivity
          linarith
  have hExtrap : ∀ s ≤ S, ∀ (l : ℕ) (_hl1 : 1 ≤ l) (_hl : l ≤ h_fn s) (m : Fin d → ℕ),
      (∑ j : Fin d, m j) ≤ M_fn s → G_int m l = 0 := by
    intro s
    induction s with
    | zero =>
      intro _ l hl1 hl m hm
      exact hG_step0 l hl1 (by simpa [h_fn] using hl) m hm
    | succ s ih =>
      intro hsS l hl1 hl m hm
      have hsS' : s ≤ S := Nat.le_of_succ_le hsS
      set hs : ℕ := h_fn s
      set hs1 : ℕ := h_fn (s + 1)
      set J : ℕ := M_fn (s + 1)
      have hMs_eq : M_fn s = 2 * J := by
        dsimp only [J, M_fn]
        have hsub : S - s = (S - (s + 1)) + 1 := by omega
        rw [hsub, pow_succ']; ring
      have hhs1_eq : hs1 = Q * hs := by
        dsimp only [hs1, hs, h_fn]; rw [pow_succ']; ring
      have hhs_pos : 1 ≤ hs := by
        dsimp only [hs, h_fn, Q, h0]; exact Nat.mul_pos (Nat.one_le_pow _ _ (by omega)) (Nat.one_le_pow _ _ (by omega))
      have hJ_pos : 1 ≤ J := by
        dsimp only [J, M_fn, M_end]; exact Nat.mul_pos (Nat.one_le_pow _ _ (by omega)) (Nat.one_le_pow _ _ (by omega))
      have hhs_le_hs1 : hs ≤ hs1 := by rw [hhs1_eq]; exact Nat.le_mul_of_pos_left hs (by omega)
      have hJ_le_M0 : J ≤ M0 := by
        dsimp only [J, M0, M_fn]
        exact Nat.mul_le_mul_right M_end (Nat.pow_le_pow_right (by omega) (by omega))
      have hhs1_le_hS : hs1 ≤ hS := h_fn_le_hS (s + 1) hsS
      set δ_step : ℝ := ((d : ℝ) * A) ^ J * Err_0 * |Λ|
      have hδ_nonneg : 0 ≤ δ_step := by positivity
      have hsmall : ∀ (l0 : Fin hs) (k : Fin J),
          |iteratedDeriv k.1 (F m) ((l0.1 : ℝ) + 1)| ≤ δ_step := by
        intro l0 k
        have hexp := baker_aux_deriv_expand q
          (fun idx => (c_int (e_col idx) : ℝ)) lin k.1 m ((l0.1 : ℝ) + 1)
        dsimp only at hexp
        change |iteratedDeriv k.1 (F m) ((l0.1 : ℝ) + 1)| ≤ δ_step
        rw [hexp]
        calc |∑ f : Fin k.1 → Fin d, (∏ i : Fin k.1, Real.log (q (f i) : ℝ)) *
              F (fun j => m j + (Finset.univ.filter (fun i : Fin k.1 => f i = j)).card) ((l0.1 : ℝ) + 1)|
            ≤ ∑ f : Fin k.1 → Fin d, |(∏ i : Fin k.1, Real.log (q (f i) : ℝ)) *
              F (fun j => m j + (Finset.univ.filter (fun i : Fin k.1 => f i = j)).card) ((l0.1 : ℝ) + 1)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _f : Fin k.1 → Fin d, (A ^ k.1 * (Err_0 * |Λ|)) := by
              apply Finset.sum_le_sum; intro f _
              rw [abs_mul, Finset.abs_prod]
              have hlog_prod : ∏ i : Fin k.1, |Real.log (q (f i) : ℝ)| ≤ A ^ k.1 := by
                calc ∏ i : Fin k.1, |Real.log (q (f i) : ℝ)|
                    ≤ ∏ _i : Fin k.1, A :=
                      real_prod_le_prod _ (fun _ _ => abs_nonneg _) (fun i _ => by
                        have hp1 : (1 : ℝ) ≤ (q (f i) : ℝ) := by exact_mod_cast (hp_pr ⟨(f i).1, by omega⟩).one_le
                        rw [abs_of_nonneg (Real.log_nonneg hp1)]
                        exact le_trans (Real.log_le_log (by linarith) (hH ⟨(f i).1, by omega⟩)) hlogH_le_A)
                  _ = A ^ k.1 := by simp
              let m' : Fin d → ℕ := fun j => m j + (Finset.univ.filter (fun i : Fin k.1 => f i = j)).card
              have hm'_sum : ∑ j : Fin d, m' j ≤ M_fn s := by
                dsimp only [m']
                rw [Finset.sum_add_distrib]
                have hcard_sum : ∑ j : Fin d, (Finset.univ.filter (fun i : Fin k.1 => f i = j)).card = k.1 := by
                  simp_rw [Finset.card_filter]
                  rw [Finset.sum_comm]
                  have : ∀ i : Fin k.1, ∑ j : Fin d, (if f i = j then 1 else 0) = 1 := fun i => by simp
                  simp [this]
                rw [hcard_sum, hMs_eq]
                have hkJ : k.1 ≤ J := le_of_lt k.isLt
                omega
              have hG0 : G_int m' (l0.1 + 1) = 0 :=
                ih hsS' (l0.1 + 1) (by omega) (Nat.succ_le_of_lt l0.isLt) m' hm'_sum
              have hF_le : |F m' ((l0.1 : ℝ) + 1)| ≤ Err_0 * |Λ| := by
                have hdiff := hFG_diff m' (le_trans hm'_sum (by
                  dsimp only [M0, M_fn]
                  exact Nat.mul_le_mul_right M_end (Nat.pow_le_pow_right (by omega) (by omega))))
                  (l0.1 + 1) (by omega) (le_trans (Nat.succ_le_of_lt l0.isLt) (h_fn_le_hS s hsS'))
                rw [hG0] at hdiff
                simpa using hdiff
              exact mul_le_mul hlog_prod hF_le (abs_nonneg _) (by positivity)
          _ = (d : ℝ) ^ k.1 * (A ^ k.1 * (Err_0 * |Λ|)) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Finset.prod_const,
                Finset.card_univ, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul]
              push_cast; rfl
          _ = ((d : ℝ) * A) ^ k.1 * Err_0 * |Λ| := by rw [mul_pow]; ring
          _ ≤ δ_step := by
              dsimp only [δ_step]
              apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
              apply mul_le_mul_of_nonneg_right _ hErr_0_nonneg
              exact pow_le_pow_right₀ (by
                have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
                nlinarith) (le_of_lt k.isLt)
      set M_deriv : ℝ := (N : ℝ) * (2 * (N : ℝ) * (E_mat : ℝ)) *
        (2 * B * ((L : ℝ) + 1)) ^ J *
        (2 * (n : ℝ) * (L : ℝ) * A) ^ (hs * J) *
        Real.exp (2 * (n : ℝ) * (L : ℝ) * A * (hs1 : ℝ))
      have hM_nonneg : 0 ≤ M_deriv := by positivity
      have hderiv_bound : ∀ ξ ∈ Set.Icc (1 : ℝ) (hs1 : ℝ),
          |iteratedDeriv (hs * J) (F m) ξ| ≤ M_deriv := by
        intro ξ hξ
        dsimp only [F]
        have hsm : ∀ idx ∈ (Finset.univ : Finset (Fin N)), ContDiff ℝ ⊤
            (fun t : ℝ => (c_int (e_col idx) : ℝ) * (∏ j : Fin d, (lin idx j) ^ (m j)) * Real.exp (θ idx * t)) :=
          fun idx _ => contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))
        rw [iteratedDeriv_sum_smooth _ _ hsm (hs * J) ξ]
        calc |∑ idx : Fin N, iteratedDeriv (hs * J)
              (fun t => (c_int (e_col idx) : ℝ) * (∏ j : Fin d, (lin idx j) ^ (m j)) * Real.exp (θ idx * t)) ξ|
            ≤ ∑ idx : Fin N, |(c_int (e_col idx) : ℝ) * (∏ j : Fin d, (lin idx j) ^ (m j)) *
              ((θ idx) ^ (hs * J) * Real.exp (θ idx * ξ))| := by
              refine le_trans (Finset.abs_sum_le_sum_abs _ _) (le_of_eq ?_)
              refine Finset.sum_congr rfl (fun idx _ => ?_)
              rw [iteratedDeriv_const_mul_field, iteratedDeriv_exp_mul]
          _ ≤ ∑ _idx : Fin N, ((2 * (N : ℝ) * (E_mat : ℝ)) * (2 * B * ((L : ℝ) + 1)) ^ J *
              (2 * (n : ℝ) * (L : ℝ) * A) ^ (hs * J) * Real.exp (2 * (n : ℝ) * (L : ℝ) * A * (hs1 : ℝ))) := by
              apply Finset.sum_le_sum; intro idx _
              rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)]
              have h1 : |(c_int (e_col idx) : ℝ)| ≤ 2 * (N : ℝ) * (E_mat : ℝ) := by
                simpa [mul_assoc] using hc_bound (e_col idx)
              have h2 : |∏ j : Fin d, (lin idx j) ^ (m j)| ≤ (2 * B * ((L : ℝ) + 1)) ^ J :=
                le_trans (hW_abs_le m idx) (pow_le_pow_right₀ (by have hL0 : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg _; nlinarith only [hB2, hL0]) hm)
              have h3 : |θ idx| ^ (hs * J) ≤ (2 * (n : ℝ) * (L : ℝ) * A) ^ (hs * J) :=
                pow_le_pow_left₀ (abs_nonneg _) (hθ_abs_le idx) _
              have h4 : Real.exp (θ idx * ξ) ≤ Real.exp (2 * (n : ℝ) * (L : ℝ) * A * (hs1 : ℝ)) := by
                apply Real.exp_le_exp.mpr
                calc θ idx * ξ ≤ |θ idx| * ξ := mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith [hξ.1])
                  _ ≤ (2 * (n : ℝ) * (L : ℝ) * A) * (hs1 : ℝ) :=
                      mul_le_mul (hθ_abs_le idx) hξ.2 (by linarith [hξ.1]) (by positivity)
              calc |(c_int (e_col idx) : ℝ)| * |∏ j : Fin d, (lin idx j) ^ (m j)| *
                    (|θ idx| ^ (hs * J) * Real.exp (θ idx * ξ))
                  ≤ (2 * (N : ℝ) * (E_mat : ℝ)) * (2 * B * ((L : ℝ) + 1)) ^ J *
                    ((2 * (n : ℝ) * (L : ℝ) * A) ^ (hs * J) * Real.exp (2 * (n : ℝ) * (L : ℝ) * A * (hs1 : ℝ))) :=
                    mul_le_mul (mul_le_mul h1 h2 (abs_nonneg _) (by positivity))
                      (mul_le_mul h3 h4 (by positivity) (by positivity)) (by positivity) (by positivity)
                _ = (2 * (N : ℝ) * (E_mat : ℝ)) * (2 * B * ((L : ℝ) + 1)) ^ J *
                    (2 * (n : ℝ) * (L : ℝ) * A) ^ (hs * J) * Real.exp (2 * (n : ℝ) * (L : ℝ) * A * (hs1 : ℝ)) := by ring
          _ = M_deriv := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              dsimp only [M_deriv]; ring
      have hHR := hermite_rolle_bound (hF_smooth m) hhs_pos hJ_pos hhs_le_hs1
        hδ_nonneg hM_nonneg hsmall hderiv_bound
        (by exact_mod_cast hl1 : (1 : ℝ) ≤ (l : ℝ)) (by exact_mod_cast hl : (l : ℝ) ≤ (hs1 : ℝ))
      by_contra hG_ne
      have hG_ge : (1 : ℝ) / B ^ J ≤ |(G_int m l : ℝ) / (b_n : ℝ) ^ (∑ j : Fin d, m j)| := by
        rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (b_n : ℝ) ^ (∑ j : Fin d, m j))]
        have h1 : (1 : ℝ) ≤ |(G_int m l : ℝ)| := by exact_mod_cast Int.one_le_abs hG_ne
        have h2 : (b_n : ℝ) ^ (∑ j : Fin d, m j) ≤ B ^ J := by
          calc (b_n : ℝ) ^ (∑ j : Fin d, m j)
              ≤ B ^ (∑ j : Fin d, m j) := pow_le_pow_left₀ (by positivity) hb_n_le_B _
            _ ≤ B ^ J := pow_le_pow_right₀ (by linarith) hm
        calc (1 : ℝ) / B ^ J ≤ 1 / (b_n : ℝ) ^ (∑ j : Fin d, m j) :=
              one_div_le_one_div_of_le (by positivity) h2
          _ ≤ |(G_int m l : ℝ)| / (b_n : ℝ) ^ (∑ j : Fin d, m j) :=
              div_le_div_of_nonneg_right h1 (by positivity)
      have hMain_lt : ((hs1 : ℝ) ^ (hs * J) / ((hs * J).factorial : ℝ)) * M_deriv < 1 / (4 * B ^ J) := by
        rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 4 * B ^ J)]
        have hfac_inv := factorial_inv_le_three_div_pow (hs * J) (Nat.mul_pos hhs_pos hJ_pos)
        have hK_r1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast (by omega : 1 ≤ K)
        have hJ_ge_Kb : (K : ℝ) ^ b_exp ≤ (J : ℝ) := by
          dsimp only [J, M_fn, M_end]
          have : K ^ b_exp ≤ 2 ^ (S - (s + 1)) * K ^ b_exp :=
            Nat.le_mul_of_pos_left _ (Nat.one_le_pow _ _ (by omega))
          exact_mod_cast this
        have hhs_ge_K2 : (K : ℝ) ^ 2 ≤ (hs : ℝ) := by
          dsimp only [hs, h_fn, h0, a_exp]
          have : K ^ 2 ≤ Q ^ s * K ^ 2 := Nat.le_mul_of_pos_left _ (Nat.one_le_pow _ _ (by omega))
          exact_mod_cast this
        have hL_le_K : (L : ℝ) ≤ (K : ℝ) ^ l_exp := by
          have : L ≤ K ^ l_exp := by omega
          exact_mod_cast this
        have hratio : 3 * (hs1 : ℝ) / ((hs : ℝ) * (J : ℝ)) * (2 * (n : ℝ) * (L : ℝ) * A) ≤ Real.exp (-10) := by
          have hhs1_r : (hs1 : ℝ) = (K : ℝ) * (hs : ℝ) := by exact_mod_cast hhs1_eq
          rw [hhs1_r]
          have hhs_ne : (hs : ℝ) ≠ 0 := by exact_mod_cast (by omega : hs ≠ 0)
          have hsimp : 3 * ((K : ℝ) * (hs : ℝ)) / ((hs : ℝ) * (J : ℝ)) * (2 * (n : ℝ) * (L : ℝ) * A) =
              6 * (n : ℝ) * (L : ℝ) * A * (K : ℝ) / (J : ℝ) := by field_simp [hhs_ne]; ring
          rw [hsimp]
          have hnum : 6 * (n : ℝ) * (L : ℝ) * A * (K : ℝ) ≤ 6 * (n : ℝ) * (K : ℝ) ^ (l_exp + 2) := by
            calc 6 * (n : ℝ) * (L : ℝ) * A * (K : ℝ)
                ≤ 6 * (n : ℝ) * (K : ℝ) ^ l_exp * (K : ℝ) * (K : ℝ) := by
                  apply mul_le_mul_of_nonneg_right _ (by positivity)
                  apply mul_le_mul (mul_le_mul_of_nonneg_left hL_le_K (by positivity)) hK_ge_A (by positivity) (by positivity)
              _ = 6 * (n : ℝ) * (K : ℝ) ^ (l_exp + 2) := by ring
          have hKb_eq : (K : ℝ) ^ b_exp = (K : ℝ) * (K : ℝ) ^ (l_exp + 2) := by
            have hbe : b_exp = (l_exp + 2) + 1 := rfl
            rw [hbe, pow_succ']
          have hdiv : 6 * (n : ℝ) * (L : ℝ) * A * (K : ℝ) / (J : ℝ) ≤ 6 * (n : ℝ) / (K : ℝ) := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            calc 6 * (n : ℝ) * (L : ℝ) * A * (K : ℝ) * (K : ℝ)
                ≤ 6 * (n : ℝ) * (K : ℝ) ^ (l_exp + 2) * (K : ℝ) :=
                  mul_le_mul_of_nonneg_right hnum (by positivity)
              _ = 6 * (n : ℝ) * (K : ℝ) ^ b_exp := by rw [hKb_eq]; ring
              _ ≤ 6 * (n : ℝ) * (J : ℝ) := mul_le_mul_of_nonneg_left hJ_ge_Kb (by positivity)
          have hexp10 : Real.exp 10 ≤ 60000 := by
            have h1 : Real.exp 1 ≤ 3 := le_trans (le_of_lt Real.exp_one_lt_d9) (by norm_num)
            calc Real.exp 10 = Real.exp ((10 : ℕ) * (1 : ℝ)) := by norm_num
              _ = (Real.exp 1) ^ 10 := Real.exp_nat_mul 1 10
              _ ≤ 3 ^ 10 := pow_le_pow_left₀ (le_of_lt (Real.exp_pos 1)) h1 10
              _ ≤ 60000 := by norm_num
          have hK_6n : 6 * (n : ℝ) * 60000 ≤ (K : ℝ) := by
            have : 6 * n * 60000 ≤ K := le_trans (le_max_left _ _) hK_ge_base
            exact_mod_cast this
          have h6n_le : 6 * (n : ℝ) / (K : ℝ) ≤ Real.exp (-10) := by
            rw [Real.exp_neg, div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ (Real.exp_pos 10)]
            have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _
            nlinarith only [hexp10, hK_6n, hn0]
          exact le_trans hdiv h6n_le
        have h_x_le_exp : ∀ x : ℝ, 0 ≤ x → x ≤ Real.exp x := fun x _ => by
          have := Real.add_one_le_exp x; linarith
        have hB_le_exp : B ≤ Real.exp U := by
          have := Real.exp_log (by linarith : (0 : ℝ) < B)
          rw [← this]; exact Real.exp_le_exp.mpr hlogB_le_U
        have hH_le_exp : H ≤ Real.exp A := by
          have := Real.exp_log (by linarith : (0 : ℝ) < H)
          rw [← this]; exact Real.exp_le_exp.mpr hlogH_le_A
        have hN_r : (N : ℝ) = (K : ℝ) ^ (n * l_exp) := by
          dsimp only [N]; rw [hL1, ← pow_mul, mul_comm]; push_cast; rfl
        have hM0_r : (M0 : ℝ) = (2 ^ S : ℝ) * (K : ℝ) ^ b_exp := by
          dsimp only [M0, M_fn, M_end]; push_cast; rfl
        have hL1_r : (L : ℝ) + 1 = (K : ℝ) ^ l_exp := by exact_mod_cast hL1
        have hhsJ_ge : (K : ℝ) ^ 2 * (K : ℝ) ^ b_exp ≤ (hs : ℝ) * (J : ℝ) :=
          mul_le_mul hhs_ge_K2 hJ_ge_Kb (by positivity) (by positivity)
        have hPA : 8 * (N : ℝ) * (N : ℝ) ≤ Real.exp ((hs : ℝ) * (J : ℝ)) := by
          have h8 : (8 : ℝ) ≤ Real.exp 3 := by
            have h2 : (2 : ℝ) ≤ Real.exp 1 := by have := Real.exp_one_gt_d9; linarith
            calc (8 : ℝ) = 2 ^ 3 := by norm_num
              _ ≤ (Real.exp 1) ^ 3 := pow_le_pow_left₀ (by norm_num) h2 3
              _ = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
          have hN_e : (N : ℝ) ≤ Real.exp ((n : ℝ) * (l_exp : ℝ) * (K : ℝ)) := by
            rw [hN_r]
            calc (K : ℝ) ^ (n * l_exp) ≤ (Real.exp (K : ℝ)) ^ (n * l_exp) :=
                  pow_le_pow_left₀ (by positivity) (h_x_le_exp _ (by positivity)) _
              _ = Real.exp ((n : ℝ) * (l_exp : ℝ) * (K : ℝ)) := by rw [← Real.exp_nat_mul]; push_cast; rfl
          calc 8 * (N : ℝ) * (N : ℝ)
              ≤ Real.exp 3 * Real.exp ((n : ℝ) * (l_exp : ℝ) * (K : ℝ)) * Real.exp ((n : ℝ) * (l_exp : ℝ) * (K : ℝ)) :=
                mul_le_mul (mul_le_mul h8 hN_e (by positivity) (by positivity)) hN_e (by positivity) (by positivity)
            _ = Real.exp (3 + 2 * (n : ℝ) * (l_exp : ℝ) * (K : ℝ)) := by
                rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
            _ ≤ Real.exp ((hs : ℝ) * (J : ℝ)) := by
                apply Real.exp_le_exp.mpr
                have hK_4nl : 4 * (n : ℝ) * (l_exp : ℝ) + 10 ≤ (K : ℝ) := by
                  have : 4 * n * l_exp + 10 ≤ K :=
                    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hK_ge_base
                  exact_mod_cast this
                have hKb1 : (1 : ℝ) ≤ (K : ℝ) ^ b_exp := one_le_pow₀ hK_r1
                have hnl0 : (0 : ℝ) ≤ (n : ℝ) * (l_exp : ℝ) := by positivity
                nlinarith only [hK_4nl, hKb1, hK_r1, hhsJ_ge, hnl0]
        have hPB : B ^ J * (2 * (B_nat : ℝ) * ((L : ℝ) + 1)) ^ (d * M0) * (2 * B * ((L : ℝ) + 1)) ^ J ≤
            Real.exp ((hs : ℝ) * (J : ℝ)) := by
          have h1 : B ≤ 4 * B * (K : ℝ) ^ l_exp := by
            have hKl1 : (1 : ℝ) ≤ (K : ℝ) ^ l_exp := one_le_pow₀ hK_r1
            nlinarith only [hB2, hKl1]
          have h2 : 2 * (B_nat : ℝ) * ((L : ℝ) + 1) ≤ 4 * B * (K : ℝ) ^ l_exp := by
            rw [hL1_r]
            have hpos : (0 : ℝ) ≤ (K : ℝ) ^ l_exp := by positivity
            nlinarith only [hBnat_le_2B, hB2, hpos]
          have h3 : 2 * B * ((L : ℝ) + 1) ≤ 4 * B * (K : ℝ) ^ l_exp := by
            rw [hL1_r]
            have hpos : (0 : ℝ) ≤ (K : ℝ) ^ l_exp := by positivity
            nlinarith only [hBnat_le_2B, hB2, hpos]
          have h4BK : 4 * B * (K : ℝ) ^ l_exp ≤ Real.exp (((l_exp + 2 : ℕ) : ℝ) * (K : ℝ)) := by
            have h4e : (4 : ℝ) ≤ Real.exp (K : ℝ) := by
              have h4 : (4 : ℝ) ≤ Real.exp 2 := by
                have h2' : (2 : ℝ) ≤ Real.exp 1 := by have := Real.exp_one_gt_d9; linarith
                calc (4 : ℝ) = 2 ^ 2 := by norm_num
                  _ ≤ (Real.exp 1) ^ 2 := pow_le_pow_left₀ (by norm_num) h2' 2
                  _ = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
              exact le_trans h4 (Real.exp_le_exp.mpr (by exact_mod_cast (by omega : 2 ≤ K)))
            have hKe : (K : ℝ) ^ l_exp ≤ Real.exp ((l_exp : ℝ) * (K : ℝ)) := by
              calc (K : ℝ) ^ l_exp ≤ (Real.exp (K : ℝ)) ^ l_exp :=
                    pow_le_pow_left₀ (by positivity) (h_x_le_exp _ (by positivity)) l_exp
                _ = Real.exp ((l_exp : ℝ) * (K : ℝ)) := by rw [← Real.exp_nat_mul]
            calc 4 * B * (K : ℝ) ^ l_exp
                ≤ Real.exp (K : ℝ) * Real.exp U * Real.exp ((l_exp : ℝ) * (K : ℝ)) :=
                  mul_le_mul (mul_le_mul h4e hB_le_exp (by linarith) (by positivity)) hKe (by positivity) (by positivity)
              _ = Real.exp ((K : ℝ) + U + (l_exp : ℝ) * (K : ℝ)) := by rw [← Real.exp_add, ← Real.exp_add]
              _ ≤ Real.exp (((l_exp + 2 : ℕ) : ℝ) * (K : ℝ)) := by
                  apply Real.exp_le_exp.mpr; push_cast; linarith
          calc B ^ J * (2 * (B_nat : ℝ) * ((L : ℝ) + 1)) ^ (d * M0) * (2 * B * ((L : ℝ) + 1)) ^ J
              ≤ (4 * B * (K : ℝ) ^ l_exp) ^ M0 * (4 * B * (K : ℝ) ^ l_exp) ^ (d * M0) *
                (4 * B * (K : ℝ) ^ l_exp) ^ M0 := by
                have hbase1 : 1 ≤ 4 * B * (K : ℝ) ^ l_exp := by
                  have hKl1 : (1 : ℝ) ≤ (K : ℝ) ^ l_exp := one_le_pow₀ hK_r1
                  nlinarith only [hB2, hKl1]
                apply mul_le_mul (mul_le_mul
                  (le_trans (pow_le_pow_left₀ (by linarith) h1 J) (pow_le_pow_right₀ hbase1 hJ_le_M0))
                  (pow_le_pow_left₀ (by positivity) h2 _) (by positivity) (by positivity))
                  (le_trans (pow_le_pow_left₀ (by positivity) h3 J) (pow_le_pow_right₀ hbase1 hJ_le_M0))
                  (by positivity) (by positivity)
            _ = (4 * B * (K : ℝ) ^ l_exp) ^ ((d + 2) * M0) := by
                rw [← pow_add, ← pow_add]; congr 1; ring
            _ ≤ (Real.exp (((l_exp + 2 : ℕ) : ℝ) * (K : ℝ))) ^ ((d + 2) * M0) :=
                pow_le_pow_left₀ (by positivity) h4BK _
            _ = Real.exp ((((d + 2) * M0 : ℕ) : ℝ) * (((l_exp + 2 : ℕ) : ℝ) * (K : ℝ))) := by
                rw [← Real.exp_nat_mul]
            _ ≤ Real.exp ((hs : ℝ) * (J : ℝ)) := by
                apply Real.exp_le_exp.mpr
                have hK_big : ((d + 2) * (l_exp + 2) * 2 ^ S : ℝ) ≤ (K : ℝ) := by
                  have : (d + 2) * (l_exp + 2) * 2 ^ S ≤ K :=
                    le_trans (le_trans (by omega)
                      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) hK_ge_base
                  exact_mod_cast this
                push_cast; rw [hM0_r]
                have h1 : ((d : ℝ) + 2) * ((2 : ℝ) ^ S * (K : ℝ) ^ b_exp) * (((l_exp : ℝ) + 2) * (K : ℝ)) =
                    (((d : ℝ) + 2) * ((l_exp : ℝ) + 2) * (2 : ℝ) ^ S) * (K : ℝ) * (K : ℝ) ^ b_exp := by ring
                rw [h1]
                calc (((d : ℝ) + 2) * ((l_exp : ℝ) + 2) * (2 : ℝ) ^ S) * (K : ℝ) * (K : ℝ) ^ b_exp
                    ≤ (K : ℝ) * (K : ℝ) * (K : ℝ) ^ b_exp := by
                      apply mul_le_mul_of_nonneg_right _ (by positivity)
                      exact mul_le_mul_of_nonneg_right hK_big (by positivity)
                  _ = (K : ℝ) ^ 2 * (K : ℝ) ^ b_exp := by ring
                  _ ≤ (hs : ℝ) * (J : ℝ) := hhsJ_ge
        have hPC : (H_nat : ℝ) ^ (n * L * h0) * Real.exp (2 * (n : ℝ) * (L : ℝ) * A * (hs1 : ℝ)) ≤
            Real.exp (2 * (hs : ℝ) * (J : ℝ)) := by
          have h2nLA : 2 * (n : ℝ) * (L : ℝ) * A * (hs1 : ℝ) ≤ (hs : ℝ) * (J : ℝ) := by
            have hhs1_r : (hs1 : ℝ) = (K : ℝ) * (hs : ℝ) := by exact_mod_cast hhs1_eq
            rw [hhs1_r]
            have hsub : 2 * (n : ℝ) * (L : ℝ) * A * (K : ℝ) ≤ (J : ℝ) := by
              have hnum : 2 * (n : ℝ) * (L : ℝ) * A * (K : ℝ) ≤ 2 * (n : ℝ) * (K : ℝ) ^ (l_exp + 2) := by
                calc 2 * (n : ℝ) * (L : ℝ) * A * (K : ℝ)
                    ≤ 2 * (n : ℝ) * (K : ℝ) ^ l_exp * (K : ℝ) * (K : ℝ) := by
                      apply mul_le_mul_of_nonneg_right _ (by positivity)
                      apply mul_le_mul (mul_le_mul_of_nonneg_left hL_le_K (by positivity)) hK_ge_A (by positivity) (by positivity)
                  _ = 2 * (n : ℝ) * (K : ℝ) ^ (l_exp + 2) := by ring
              have h2n_le_K : 2 * (n : ℝ) ≤ (K : ℝ) := by
                have : 2 * n ≤ K := le_trans (by omega) (le_trans (le_max_left _ _) hK_ge_base)
                exact_mod_cast this
              have hKb_eq : (K : ℝ) ^ b_exp = (K : ℝ) * (K : ℝ) ^ (l_exp + 2) := by
                have hbe : b_exp = (l_exp + 2) + 1 := rfl
                rw [hbe, pow_succ']
              calc 2 * (n : ℝ) * (L : ℝ) * A * (K : ℝ)
                  ≤ 2 * (n : ℝ) * (K : ℝ) ^ (l_exp + 2) := hnum
                _ ≤ (K : ℝ) * (K : ℝ) ^ (l_exp + 2) := mul_le_mul_of_nonneg_right h2n_le_K (by positivity)
                _ = (K : ℝ) ^ b_exp := hKb_eq.symm
                _ ≤ (J : ℝ) := hJ_ge_Kb
            calc 2 * (n : ℝ) * (L : ℝ) * A * ((K : ℝ) * (hs : ℝ))
                = (hs : ℝ) * (2 * (n : ℝ) * (L : ℝ) * A * (K : ℝ)) := by ring
              _ ≤ (hs : ℝ) * (J : ℝ) := mul_le_mul_of_nonneg_left hsub (by positivity)
          have hH_e : (H_nat : ℝ) ^ (n * L * h0) ≤ Real.exp ((hs : ℝ) * (J : ℝ)) := by
            calc (H_nat : ℝ) ^ (n * L * h0)
                ≤ (Real.exp A) ^ (n * L * h0) :=
                  pow_le_pow_left₀ (by positivity) (le_trans hHnat_le_H hH_le_exp) _
              _ = Real.exp (((n * L * h0 : ℕ) : ℝ) * A) := by rw [← Real.exp_nat_mul]
              _ ≤ Real.exp ((hs : ℝ) * (J : ℝ)) := by
                  apply Real.exp_le_exp.mpr
                  have hh0_le : (h0 : ℝ) ≤ (hs1 : ℝ) := by
                    dsimp only [hs1, h_fn]
                    exact_mod_cast Nat.le_mul_of_pos_left h0 (Nat.one_le_pow _ _ (by omega))
                  push_cast
                  calc (n : ℝ) * (L : ℝ) * (h0 : ℝ) * A
                      ≤ (n : ℝ) * (L : ℝ) * (hs1 : ℝ) * A := by
                        apply mul_le_mul_of_nonneg_right _ (by positivity)
                        exact mul_le_mul_of_nonneg_left hh0_le (by positivity)
                    _ ≤ 2 * (n : ℝ) * (L : ℝ) * A * (hs1 : ℝ) := by
                        have : (0 : ℝ) ≤ (n : ℝ) * (L : ℝ) * A * (hs1 : ℝ) := by positivity
                        linarith
                    _ ≤ (hs : ℝ) * (J : ℝ) := h2nLA
          calc (H_nat : ℝ) ^ (n * L * h0) * Real.exp (2 * (n : ℝ) * (L : ℝ) * A * (hs1 : ℝ))
              ≤ Real.exp ((hs : ℝ) * (J : ℝ)) * Real.exp ((hs : ℝ) * (J : ℝ)) :=
                mul_le_mul hH_e (Real.exp_le_exp.mpr h2nLA) (by positivity) (by positivity)
            _ = Real.exp (2 * (hs : ℝ) * (J : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
        have hEmat_r : (E_mat : ℝ) = (2 * (B_nat : ℝ) * ((L : ℝ) + 1)) ^ (d * M0) * (H_nat : ℝ) ^ (n * L * h0) := by
          dsimp only [E_mat]; push_cast; rfl
        have hcomb_pow : ((hs1 : ℝ) ^ (hs * J) / ((hs * J).factorial : ℝ)) *
            (2 * (n : ℝ) * (L : ℝ) * A) ^ (hs * J) ≤ Real.exp (-10 * ((hs : ℝ) * (J : ℝ))) := by
          calc ((hs1 : ℝ) ^ (hs * J) / ((hs * J).factorial : ℝ)) * (2 * (n : ℝ) * (L : ℝ) * A) ^ (hs * J)
              = (hs1 : ℝ) ^ (hs * J) * (1 / ((hs * J).factorial : ℝ)) * (2 * (n : ℝ) * (L : ℝ) * A) ^ (hs * J) := by ring
            _ ≤ (hs1 : ℝ) ^ (hs * J) * (3 / ((hs * J : ℕ) : ℝ)) ^ (hs * J) * (2 * (n : ℝ) * (L : ℝ) * A) ^ (hs * J) := by
                apply mul_le_mul_of_nonneg_right _ (by positivity)
                exact mul_le_mul_of_nonneg_left hfac_inv (by positivity)
            _ = (3 * (hs1 : ℝ) / ((hs : ℝ) * (J : ℝ)) * (2 * (n : ℝ) * (L : ℝ) * A)) ^ (hs * J) := by
                rw [← mul_pow, ← mul_pow]; congr 1; push_cast; ring
            _ ≤ (Real.exp (-10)) ^ (hs * J) := pow_le_pow_left₀ (by positivity) hratio _
            _ = Real.exp (-10 * ((hs : ℝ) * (J : ℝ))) := by rw [← Real.exp_nat_mul]; push_cast; ring
        have hMain_rew : ((hs1 : ℝ) ^ (hs * J) / ((hs * J).factorial : ℝ)) * M_deriv * (4 * B ^ J) =
            (8 * (N : ℝ) * (N : ℝ)) *
            (B ^ J * (2 * (B_nat : ℝ) * ((L : ℝ) + 1)) ^ (d * M0) * (2 * B * ((L : ℝ) + 1)) ^ J) *
            ((H_nat : ℝ) ^ (n * L * h0) * Real.exp (2 * (n : ℝ) * (L : ℝ) * A * (hs1 : ℝ))) *
            (((hs1 : ℝ) ^ (hs * J) / ((hs * J).factorial : ℝ)) * (2 * (n : ℝ) * (L : ℝ) * A) ^ (hs * J)) := by
          dsimp only [M_deriv]; rw [hEmat_r]; ring
        rw [hMain_rew]
        calc (8 * (N : ℝ) * (N : ℝ)) *
              (B ^ J * (2 * (B_nat : ℝ) * ((L : ℝ) + 1)) ^ (d * M0) * (2 * B * ((L : ℝ) + 1)) ^ J) *
              ((H_nat : ℝ) ^ (n * L * h0) * Real.exp (2 * (n : ℝ) * (L : ℝ) * A * (hs1 : ℝ))) *
              (((hs1 : ℝ) ^ (hs * J) / ((hs * J).factorial : ℝ)) * (2 * (n : ℝ) * (L : ℝ) * A) ^ (hs * J))
            ≤ Real.exp ((hs : ℝ) * (J : ℝ)) * Real.exp ((hs : ℝ) * (J : ℝ)) *
              Real.exp (2 * (hs : ℝ) * (J : ℝ)) * Real.exp (-10 * ((hs : ℝ) * (J : ℝ))) := by
              apply mul_le_mul (mul_le_mul (mul_le_mul hPA hPB (by positivity) (by positivity))
                hPC (by positivity) (by positivity)) hcomb_pow (by positivity) (by positivity)
          _ = Real.exp (-6 * ((hs : ℝ) * (J : ℝ))) := by
              rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
          _ < 1 := by
              rw [Real.exp_lt_one_iff]
              have : (0 : ℝ) < (hs : ℝ) * (J : ℝ) := by positivity
              linarith
      have hErr_lt : (hs : ℝ) * (J : ℝ) * ((hs1 : ℝ) * (J : ℝ)) ^ (hs * J) * δ_step < 1 / (4 * B ^ J) := by
        rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 4 * B ^ J)]
        have hle1 : (hs : ℝ) * (J : ℝ) ≤ (hS : ℝ) * (M0 : ℝ) :=
          mul_le_mul (by exact_mod_cast le_trans hhs_le_hs1 hhs1_le_hS) (by exact_mod_cast hJ_le_M0)
            (by positivity) (by positivity)
        have hle2 : ((hs1 : ℝ) * (J : ℝ)) ^ (hs * J) ≤ ((hS : ℝ) * (M0 : ℝ)) ^ (hS * M0) := by
          have hbase : (hs1 : ℝ) * (J : ℝ) ≤ (hS : ℝ) * (M0 : ℝ) :=
            mul_le_mul (by exact_mod_cast hhs1_le_hS) (by exact_mod_cast hJ_le_M0) (by positivity) (by positivity)
          have hge1 : 1 ≤ (hS : ℝ) * (M0 : ℝ) := by
            have : 1 ≤ hS * M0 := Nat.mul_pos (by rw [hS_eq]; exact Nat.one_le_pow _ _ (by omega))
              (Nat.mul_pos (Nat.one_le_pow _ _ (by omega)) (Nat.one_le_pow _ _ (by omega)))
            exact_mod_cast this
          have hexp : hs * J ≤ hS * M0 := Nat.mul_le_mul (le_trans hhs_le_hs1 hhs1_le_hS) hJ_le_M0
          exact le_trans (pow_le_pow_left₀ (by positivity) hbase _) (pow_le_pow_right₀ hge1 hexp)
        have hle3 : ((d : ℝ) * A) ^ J ≤ ((d : ℝ) * A) ^ M0 :=
          pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le (by exact_mod_cast hd) (by linarith only [hA2])) hJ_le_M0
        have hle4 : B ^ J ≤ B ^ M0 := pow_le_pow_right₀ (by linarith) hJ_le_M0
        calc (hs : ℝ) * (J : ℝ) * ((hs1 : ℝ) * (J : ℝ)) ^ (hs * J) * δ_step * (4 * B ^ J)
            = 4 * B ^ J * ((hs : ℝ) * (J : ℝ)) * ((hs1 : ℝ) * (J : ℝ)) ^ (hs * J) *
              ((d : ℝ) * A) ^ J * Err_0 * |Λ| := by dsimp only [δ_step]; ring
          _ ≤ 4 * B ^ M0 * ((hS : ℝ) * (M0 : ℝ)) * ((hS : ℝ) * (M0 : ℝ)) ^ (hS * M0) *
              ((d : ℝ) * A) ^ M0 * Err_0 * |Λ| := by
              apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
              apply mul_le_mul_of_nonneg_right _ hErr_0_nonneg
              apply mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hle4 (by norm_num))
                hle1 (by positivity) (by positivity)) hle2 (by positivity) (by positivity))
                hle3 (by positivity) (by positivity)
          _ = 4 * B ^ M0 * (hS : ℝ) * (M0 : ℝ) * ((hS : ℝ) * (M0 : ℝ)) ^ (hS * M0) *
              ((d : ℝ) * A) ^ M0 * Err_0 * |Λ| := by ring
          _ < 1 := hGlobal_err
      have hFG_lt : |F m (l : ℝ) - (G_int m l : ℝ) / (b_n : ℝ) ^ (∑ j : Fin d, m j)| < 1 / (4 * B ^ J) := by
        have hdiff := hFG_diff m (le_trans hm hJ_le_M0) l hl1 (le_trans hl hhs1_le_hS)
        have h1 : Err_0 * |Λ| ≤ (hs : ℝ) * (J : ℝ) * ((hs1 : ℝ) * (J : ℝ)) ^ (hs * J) * δ_step := by
          dsimp only [δ_step]
          have hge1 : 1 ≤ (hs : ℝ) * (J : ℝ) * ((hs1 : ℝ) * (J : ℝ)) ^ (hs * J) * ((d : ℝ) * A) ^ J := by
            have h1' : 1 ≤ (hs : ℝ) * (J : ℝ) := by exact_mod_cast Nat.mul_pos hhs_pos hJ_pos
            have h2' : 1 ≤ ((hs1 : ℝ) * (J : ℝ)) ^ (hs * J) :=
              one_le_pow₀ (by exact_mod_cast Nat.mul_pos (le_trans hhs_pos hhs_le_hs1) hJ_pos)
            have h3' : 1 ≤ ((d : ℝ) * A) ^ J :=
              one_le_pow₀ (one_le_mul_of_one_le_of_one_le (by exact_mod_cast hd) (by linarith only [hA2]))
            exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1' h2') h3'
          have : 0 ≤ Err_0 * |Λ| := by positivity
          calc Err_0 * |Λ| = 1 * (Err_0 * |Λ|) := (one_mul _).symm
            _ ≤ ((hs : ℝ) * (J : ℝ) * ((hs1 : ℝ) * (J : ℝ)) ^ (hs * J) * ((d : ℝ) * A) ^ J) * (Err_0 * |Λ|) :=
                mul_le_mul_of_nonneg_right hge1 this
            _ = (hs : ℝ) * (J : ℝ) * ((hs1 : ℝ) * (J : ℝ)) ^ (hs * J) * (((d : ℝ) * A) ^ J * Err_0 * |Λ|) := by ring
        exact lt_of_le_of_lt (le_trans hdiff h1) hErr_lt
      have hG_upper : |(G_int m l : ℝ) / (b_n : ℝ) ^ (∑ j : Fin d, m j)| < 1 / B ^ J := by
        have htri : |(G_int m l : ℝ) / (b_n : ℝ) ^ (∑ j : Fin d, m j)| ≤
            |F m (l : ℝ)| + |F m (l : ℝ) - (G_int m l : ℝ) / (b_n : ℝ) ^ (∑ j : Fin d, m j)| := by
          have : (G_int m l : ℝ) / (b_n : ℝ) ^ (∑ j : Fin d, m j) =
              F m (l : ℝ) - (F m (l : ℝ) - (G_int m l : ℝ) / (b_n : ℝ) ^ (∑ j : Fin d, m j)) := by ring
          conv_lhs => rw [this]
          exact abs_sub _ _
        have hpos : (0 : ℝ) < 1 / B ^ J := by positivity
        have : 1 / (4 * B ^ J) + 1 / (4 * B ^ J) + 1 / (4 * B ^ J) < 1 / B ^ J := by
          field_simp; linarith
        linarith
      linarith
  have hN_le_hS : N ≤ hS := by
    rw [hS_eq]
    have hN_eq : N = K ^ (n * l_exp) := by dsimp only [N]; rw [hL1, ← pow_mul, mul_comm]
    rw [hN_eq]
    exact Nat.pow_le_pow_right (by omega) (by dsimp only [S]; omega)
  let v : Fin N → ℝ := fun i => (α_nat (e_col i) : ℝ)
  let w : Fin N → ℝ := fun i => (c_int (e_col i) : ℝ) * v i
  have hv_inj : Function.Injective v := by
    intro i₁ i₂ hv_eq
    have hnat : α_nat (e_col i₁) = α_nat (e_col i₂) := Nat.cast_injective hv_eq
    have hlam := prod_prime_pow_injective p hp_pr hp_inj
      (a₁ := fun j => ((e_col i₁) j).1) (a₂ := fun j => ((e_col i₂) j).1) hnat
    apply e_col.injective
    funext j
    exact Fin.ext (congrFun hlam j)
  have hsum_zero : ∀ k : Fin N, ∑ i : Fin N, w i * (v i) ^ k.1 = 0 := by
    intro k
    have hG0 := hExtrap S le_rfl (k.1 + 1) (by omega) (le_trans (Nat.succ_le_of_lt k.isLt) hN_le_hS)
      (fun _ => 0) (by simp)
    have hreal : (G_int (fun _ => 0) (k.1 + 1) : ℝ) = 0 := by exact_mod_cast hG0
    rw [← hreal]
    dsimp only [G_int, W_int]
    rw [← Equiv.sum_comp e_col]
    push_cast
    refine Finset.sum_congr rfl (fun i _ => ?_)
    dsimp only [w, v]
    simp only [pow_zero, Finset.prod_const_one, mul_one, pow_succ']
    ring
  have hw0 := vandermonde_eq_zero_of_sum_pow_eq_zero v w hv_inj hsum_zero
  apply hc_ne
  funext lam
  have hi := congrFun hw0 (e_col.symm lam)
  dsimp only [w, v, Pi.zero_apply] at hi
  rw [Equiv.apply_symm_apply] at hi
  have hα_pos : (0 : ℝ) < (α_nat lam : ℝ) := by
    dsimp only [α_nat]
    exact_mod_cast Finset.prod_pos (fun j _ => pow_pos (hp_pr j).pos _)
  have hc0 : (c_int lam : ℝ) = 0 := (mul_eq_zero.mp hi).resolve_right hα_pos.ne'
  exact_mod_cast hc0

/-- **Baker's Theorem (1966) for Rational Primes**: For any `n ≥ 2`, there exist `C > 0` and
`E ≥ 1` (depending only on `n`) such that for any `n` distinct primes `p_1, ..., p_n ≤ H`
(`H ≥ 2`) and integers `b_1, ..., b_n` with `|b_j| ≤ B` (`B ≥ 2`), if
`Λ = ∑ b_j log p_j ≠ 0` then `|Λ| ≥ exp(-C * (log H)^E * (log B)^E)`. -/
theorem baker_rational_primes (n : ℕ) (hn : 2 ≤ n) :
    ∃ C : ℝ, ∃ E : ℕ, 0 < C ∧ 1 ≤ E ∧
      ∀ (p : Fin n → ℕ) (_hp_pr : ∀ j, (p j).Prime) (_hp_inj : Function.Injective p)
        (H : ℝ) (_hH : ∀ j, (p j : ℝ) ≤ H) (_hH2 : 2 ≤ H)
        (b : Fin n → ℤ) (B : ℝ) (_hB : ∀ j, |(b j : ℝ)| ≤ B) (_hB2 : 2 ≤ B),
        let Λ : ℝ := ∑ j : Fin n, (b j : ℝ) * Real.log (p j : ℝ)
        Λ ≠ 0 →
        Real.exp (-C * (Real.log H) ^ E * (Real.log B) ^ E) ≤ |Λ| := by
  classical
  rcases baker_rational_primes_normalized n hn with ⟨C, E, hC, hE, hnorm⟩
  refine ⟨C, E, hC, hE, ?_⟩
  intro p hp_pr hp_inj H hH hH2 b B hB hB2 Λ hΛ_ne
  have hex : ∃ j0 : Fin n, b j0 ≠ 0 := by
    by_contra hall; push Not at hall
    apply hΛ_ne
    dsimp only [Λ]
    apply Finset.sum_eq_zero; intro j _; simp [hall j]
  rcases hex with ⟨j0, hj0⟩
  let last : Fin n := ⟨n - 1, by omega⟩
  let σ : Equiv.Perm (Fin n) := Equiv.swap j0 last
  let p' : Fin n → ℕ := fun j => p (σ j)
  let b1 : Fin n → ℤ := fun j => b (σ j)
  have hΛ_perm : ∑ j : Fin n, (b1 j : ℝ) * Real.log (p' j : ℝ) = Λ :=
    Equiv.sum_comp σ (fun j => (b j : ℝ) * Real.log (p j : ℝ))
  have hb1_ne : b1 last ≠ 0 := by dsimp only [b1, σ]; rw [Equiv.swap_apply_right]; exact hj0
  rcases lt_or_gt_of_ne hb1_ne with hneg | hpos
  · let b2 : Fin n → ℤ := fun j => -b1 j
    have hΛ_neg : ∑ j : Fin n, (b2 j : ℝ) * Real.log (p' j : ℝ) = -Λ := by
      rw [← hΛ_perm, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl (fun j _ => by dsimp only [b2]; push_cast; ring)
    have h := hnorm p' (fun j => hp_pr (σ j)) (hp_inj.comp σ.injective)
      H (fun j => hH (σ j)) hH2 b2 B
      (fun j => by dsimp only [b2, b1]; push_cast; rw [abs_neg]; exact hB (σ j))
      hB2 (by dsimp only [b2]; dsimp only [last] at hneg; omega)
    dsimp only at h
    rw [hΛ_neg, abs_neg] at h
    exact h
  · have h := hnorm p' (fun j => hp_pr (σ j)) (hp_inj.comp σ.injective)
      H (fun j => hH (σ j)) hH2 b1 B
      (fun j => hB (σ j)) hB2 (by dsimp only [last] at hpos; omega)
    dsimp only at h
    rw [hΛ_perm] at h
    exact h


/-!
## Section 6: Shared Analytic & Factorization Helpers, and Pólya's Theorem
-/

private lemma log_le_rpow_div {t α : ℝ} (ht : 0 < t) (hα : 0 < α) :
    Real.log t ≤ t ^ α / α := by
  have h1 : Real.log (t ^ α) ≤ t ^ α - 1 :=
    Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos ht α)
  rw [Real.log_rpow ht] at h1
  rw [le_div_iff₀ hα]
  linarith

private lemma log_pow_le_const_mul_rpow {K : ℕ} {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 1 ≤ t → (Real.log t) ^ K ≤ C * t ^ δ := by
  let α : ℝ := δ / ((K : ℝ) + 1)
  have hα : 0 < α := by positivity
  refine ⟨(1 / α) ^ K, by positivity, ?_⟩
  intro t ht
  have ht_pos : 0 < t := by linarith
  have hlog_nn : 0 ≤ Real.log t := Real.log_nonneg ht
  have h1 : Real.log t ≤ (1 / α) * t ^ α := by
    have := log_le_rpow_div ht_pos hα
    have heq : t ^ α / α = (1 / α) * t ^ α := by ring
    linarith
  calc (Real.log t) ^ K
      ≤ ((1 / α) * t ^ α) ^ K := pow_le_pow_left₀ hlog_nn h1 K
    _ = (1 / α) ^ K * (t ^ α) ^ K := mul_pow _ _ _
    _ = (1 / α) ^ K * t ^ ((K : ℝ) * α) := by
        rw [← Real.rpow_natCast (t ^ α) K, ← Real.rpow_mul ht_pos.le, mul_comm α (K : ℝ)]
    _ ≤ (1 / α) ^ K * t ^ δ := by
        apply mul_le_mul_of_nonneg_left
        · apply Real.rpow_le_rpow_of_exponent_le ht
          dsimp only [α]
          rw [mul_div_assoc', div_le_iff₀ (by positivity : (0 : ℝ) < (K : ℝ) + 1)]
          nlinarith
        · positivity

private lemma composedOf_eq_prod_range {n : ℕ} {p : Fin n → ℕ}
    (hp_inj : Function.Injective p) {m : ℕ}
    (hm : m ∈ Erdos675.composedOf (Set.range p)) :
    m = ∏ j : Fin n, (p j) ^ (m.factorization (p j)) := by
  classical
  have hm_ne : m ≠ 0 := hm.1.ne'
  have hprod := Nat.prod_factorization_pow_eq_self hm_ne
  conv_lhs => rw [← hprod, Finsupp.prod]
  have hsub : m.factorization.support ⊆ Finset.univ.image p := by
    intro q hq
    have hq_mem : q ∈ m.primeFactors := by rwa [Nat.support_factorization] at hq
    have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
    have hq_dvd : q ∣ m := Nat.dvd_of_mem_primeFactors hq_mem
    rcases hm.2 q hq_pr hq_dvd with ⟨j, rfl⟩
    exact Finset.mem_image_of_mem p (Finset.mem_univ j)
  rw [Finset.prod_subset hsub]
  · rw [Finset.prod_image (fun a _ b _ h => hp_inj h)]
  · intro q _ hq_not
    have h0 : m.factorization q = 0 := Finsupp.notMem_support_iff.mp hq_not
    simp [h0]

private lemma log_composedOf_eq_sum {n : ℕ} {p : Fin n → ℕ}
    (hp_pr : ∀ j, (p j).Prime) (hp_inj : Function.Injective p) {m : ℕ}
    (hm : m ∈ Erdos675.composedOf (Set.range p)) :
    Real.log (m : ℝ) = ∑ j : Fin n, (m.factorization (p j) : ℝ) * Real.log (p j : ℝ) := by
  have heq := composedOf_eq_prod_range hp_inj hm
  conv_lhs => rw [heq]
  push_cast
  rw [Real.log_prod]
  · refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Real.log_pow]
  · intro j _
    exact pow_ne_zero _ (Nat.cast_ne_zero.mpr (hp_pr j).ne_zero)

private lemma factorization_le_two_mul_log {q m : ℕ} (hq : q.Prime) (hm : 0 < m) :
    (m.factorization q : ℝ) ≤ 2 * Real.log (m : ℝ) := by
  have h1 : 2 ^ (m.factorization q) ≤ q ^ (m.factorization q) :=
    Nat.pow_le_pow_left hq.two_le _
  have h2 : q ^ (m.factorization q) ≤ m := Nat.ordProj_le q hm.ne'
  have h3 : ((2 : ℕ) ^ (m.factorization q) : ℝ) ≤ (m : ℝ) := by exact_mod_cast h1.trans h2
  have hlog : Real.log ((2 : ℝ) ^ (m.factorization q)) ≤ Real.log (m : ℝ) :=
    Real.log_le_log (by positivity) (by simpa using h3)
  rw [Real.log_pow] at hlog
  have hlog2 : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hnn : (0 : ℝ) ≤ (m.factorization q : ℝ) := Nat.cast_nonneg _
  nlinarith

private lemma log_sub_log_le_div {x y : ℝ} (hx : 0 < x) (hxy : x < y) :
    Real.log y - Real.log x ≤ (y - x) / x := by
  have hy : 0 < y := by linarith
  have h1 : Real.log (y / x) ≤ y / x - 1 := Real.log_le_sub_one_of_pos (div_pos hy hx)
  rw [Real.log_div hy.ne' hx.ne'] at h1
  have h2 : y / x - 1 = (y - x) / x := by field_simp [hx.ne']
  linarith

private lemma a_succ_le_of_mem {P : Set ℕ} (hne : P.Nonempty) (hpr : P ⊆ {p : ℕ | p.Prime})
    {i m : ℕ} (hm : m ∈ Erdos675.composedOf P) (hlt : a P i < m) :
    a P (i + 1) ≤ m := by
  classical
  have hinf := composedOf_infinite hne hpr
  have hmono := a_strictMono hne hpr
  let k := Nat.count (· ∈ Erdos675.composedOf P) m
  have hk : a P k = m := Nat.nth_count hm
  have hik : i < k := by
    by_contra hle
    push Not at hle
    have : a P k ≤ a P i := hmono.monotone hle
    omega
  calc a P (i + 1) ≤ a P k := hmono.monotone (by omega)
    _ = m := hk

private lemma composedOf_of_dvd {P : Set ℕ} {d m : ℕ} (hd : 0 < d) (hdvd : d ∣ m)
    (hm : m ∈ Erdos675.composedOf P) : d ∈ Erdos675.composedOf P :=
  ⟨hd, fun p hp hpd => hm.2 p hp (hpd.trans hdvd)⟩

/-- **Pólya's Theorem (1918)** (`FormalConjectures/ErdosProblems/240.lean`, verbatim):
If `P` is a finite nonempty set of primes, then the consecutive gaps `a_{i+1} - a_i` among
`P`-smooth numbers tend to infinity. -/
theorem erdos_240.variants.finite {P : Set ℕ} (hP : P.Finite) (hne : P.Nonempty)
    (hpr : P ⊆ {p : ℕ | p.Prime}) :
    Tendsto (fun i ↦ a P (i + 1) - a P i) atTop atTop := by
  classical
  set S : Finset ℕ := hP.toFinset
  have hS_iff : ∀ q, q ∈ S ↔ q ∈ P := fun q => hP.mem_toFinset
  have hS_ne : S.Nonempty := by
    rcases hne with ⟨q, hq⟩
    exact ⟨q, (hS_iff q).mpr hq⟩
  have hcard_pos : 1 ≤ S.card := Finset.card_pos.mpr hS_ne
  by_cases hcard1 : S.card = 1
  · -- Case 1: P = {p} is a singleton
    rcases Finset.card_eq_one.mp hcard1 with ⟨p, hSp⟩
    have hpP : p ∈ P := (hS_iff p).mp (by simp [hSp])
    have hp_pr : p.Prime := hpr hpP
    have hP_eq : P = {p} := by
      ext q; rw [← hS_iff, hSp, Finset.mem_singleton, Set.mem_singleton_iff]
    have hgap_ge : ∀ i, a P i ≤ a P (i + 1) - a P i := by
      intro i
      set x := a P i
      set y := a P (i + 1)
      have hx : x ∈ Erdos675.composedOf P := a_mem_composedOf hne hpr i
      have hy : y ∈ Erdos675.composedOf P := a_mem_composedOf hne hpr (i + 1)
      have hxy : x < y := a_strictMono hne hpr (Nat.lt_succ_self i)
      have hpow : ∀ m ∈ Erdos675.composedOf P, m = p ^ (m.factorization p) := by
        intro m hm
        have hrange : Set.range (fun _ : Fin 1 => p) = P := by
          ext q; simp [hP_eq, eq_comm]
        have hm' : m ∈ Erdos675.composedOf (Set.range (fun _ : Fin 1 => p)) := by rwa [hrange]
        have := composedOf_eq_prod_range (p := fun _ : Fin 1 => p)
          (fun a b _ => Subsingleton.elim a b) hm'
        simpa using this
      have hx_eq := hpow x hx
      have hy_eq := hpow y hy
      have hexp_lt : x.factorization p < y.factorization p := by
        by_contra hle
        push Not at hle
        have : y ≤ x := by
          rw [hx_eq, hy_eq]
          exact Nat.pow_le_pow_right hp_pr.pos hle
        omega
      have hy_ge : 2 * x ≤ y := by
        calc 2 * x ≤ p * x := Nat.mul_le_mul_right x hp_pr.two_le
          _ = p ^ (x.factorization p + 1) := by
              conv_lhs => rw [hx_eq]
              rw [pow_succ']
          _ ≤ p ^ (y.factorization p) := Nat.pow_le_pow_right hp_pr.pos hexp_lt
          _ = y := hy_eq.symm
      omega
    exact tendsto_atTop_mono hgap_ge (a_tendsto_atTop hne hpr)
  · -- Case 2: S.card ≥ 2 — apply Baker's theorem for rational primes
    have hn : 2 ≤ S.card := by omega
    set n := S.card
    let e : Fin n ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
    let p : Fin n → ℕ := fun j => (e j).1
    have hp_pr : ∀ j, (p j).Prime := fun j => hpr ((hS_iff (p j)).mp (e j).2)
    have hp_inj : Function.Injective p := fun j1 j2 h => e.injective (Subtype.ext h)
    have hrange : Set.range p = P := by
      ext q
      constructor
      · rintro ⟨j, rfl⟩; exact (hS_iff (p j)).mp (e j).2
      · intro hq
        have hqS : q ∈ S := (hS_iff q).mpr hq
        refine ⟨e.symm ⟨q, hqS⟩, ?_⟩
        simp [p]
    let Hnat : ℕ := max (S.sup id) 2
    let H : ℝ := (Hnat : ℝ)
    have hH2 : (2 : ℝ) ≤ H := by dsimp only [H, Hnat]; exact_mod_cast le_max_right (S.sup id) 2
    have hH : ∀ j, (p j : ℝ) ≤ H := by
      intro j
      have h1 : p j ≤ S.sup id := Finset.le_sup (f := id) (e j).2
      dsimp only [H, Hnat]; exact_mod_cast h1.trans (le_max_left _ _)
    let p0 : ℕ := p ⟨0, by omega⟩
    have hp0_mem : p0 ∈ P := hrange ▸ ⟨⟨0, by omega⟩, rfl⟩
    have hp0_pr : p0.Prime := hp_pr ⟨0, by omega⟩
    have hp0_le : (p0 : ℝ) ≤ H := hH ⟨0, by omega⟩
    rcases baker_rational_primes n hn with ⟨C, E, hC, hE, hbaker⟩
    -- Obtain explicit polynomial growth bound on (log B)^E
    have hlogH_pos : 0 < Real.log H := Real.log_pos (by linarith)
    rcases log_pow_le_const_mul_rpow (K := E) (δ := (1 : ℝ) / 2) (by norm_num) with
      ⟨Clog, hClog, hlog_bd⟩
    let C1 : ℝ := C * (Real.log H) ^ E * Clog * 2
    have hC1_pos : 0 < C1 := by positivity
    let X0 : ℝ := max (max H 4) (Real.exp ((2 * C1) ^ 2))
    -- Main lower bound for x ≥ X0: (y - x : ℝ) ≥ x ^ (1/2)
    have hgap_sqrt : ∀ i, X0 ≤ (a P i : ℝ) →
        Real.sqrt (a P i : ℝ) ≤ ((a P (i + 1) - a P i : ℕ) : ℝ) := by
      intro i hx_ge
      set x := a P i
      set y := a P (i + 1)
      have hx_mem : x ∈ Erdos675.composedOf P := a_mem_composedOf hne hpr i
      have hy_mem : y ∈ Erdos675.composedOf P := a_mem_composedOf hne hpr (i + 1)
      have hxy : x < y := a_strictMono hne hpr (Nat.lt_succ_self i)
      have hx_geH : H ≤ (x : ℝ) := (le_max_left H 4).trans ((le_max_left _ _).trans hx_ge)
      have hx_ge4 : (4 : ℝ) ≤ (x : ℝ) := (le_max_right H 4).trans ((le_max_left _ _).trans hx_ge)
      have hx_ge_exp : Real.exp ((2 * C1) ^ 2) ≤ (x : ℝ) :=
        (le_max_right _ _).trans hx_ge
      have hx_pos : (0 : ℝ) < (x : ℝ) := by linarith
      have hy_pos : (0 : ℝ) < (y : ℝ) := by exact_mod_cast hy_mem.1
      -- Upper bound y ≤ p0 * x ≤ H * x
      have hy_le_p0x : y ≤ p0 * x := by
        apply a_succ_le_of_mem hne hpr
        · exact mul_mem_composedOf (by simpa using pow_mem_composedOf hp0_pr hp0_mem 1) hx_mem
        · calc x = 1 * x := (one_mul x).symm
            _ < p0 * x := Nat.mul_lt_mul_of_pos_right hp0_pr.one_lt hx_mem.1
      have hy_le_Hx : (y : ℝ) ≤ H * (x : ℝ) := by
        calc (y : ℝ) ≤ (p0 : ℝ) * (x : ℝ) := by exact_mod_cast hy_le_p0x
          _ ≤ H * (x : ℝ) := by gcongr
      -- Linear form Λ = log y - log x
      let b : Fin n → ℤ := fun j => (y.factorization (p j) : ℤ) - (x.factorization (p j) : ℤ)
      let B : ℝ := max (2 * Real.log (y : ℝ)) 2
      have hB2 : (2 : ℝ) ≤ B := le_max_right _ _
      have hb_bd : ∀ j, |(b j : ℝ)| ≤ B := by
        intro j
        have hfx : (x.factorization (p j) : ℝ) ≤ 2 * Real.log (x : ℝ) :=
          factorization_le_two_mul_log (hp_pr j) hx_mem.1
        have hfy : (y.factorization (p j) : ℝ) ≤ 2 * Real.log (y : ℝ) :=
          factorization_le_two_mul_log (hp_pr j) hy_mem.1
        have hlogxy : Real.log (x : ℝ) ≤ Real.log (y : ℝ) :=
          Real.log_le_log hx_pos (by exact_mod_cast hxy.le)
        have hfx_nn : (0 : ℝ) ≤ (x.factorization (p j) : ℝ) := Nat.cast_nonneg _
        have hfy_nn : (0 : ℝ) ≤ (y.factorization (p j) : ℝ) := Nat.cast_nonneg _
        have habs : |(b j : ℝ)| ≤ 2 * Real.log (y : ℝ) := by
          dsimp only [b]; push_cast; rw [abs_le]; constructor <;> linarith
        exact habs.trans (le_max_left _ _)
      have hΛ_eq : (∑ j : Fin n, (b j : ℝ) * Real.log (p j : ℝ)) =
          Real.log (y : ℝ) - Real.log (x : ℝ) := by
        have hx' : x ∈ Erdos675.composedOf (Set.range p) := hrange.symm ▸ hx_mem
        have hy' : y ∈ Erdos675.composedOf (Set.range p) := hrange.symm ▸ hy_mem
        rw [log_composedOf_eq_sum hp_pr hp_inj hy', log_composedOf_eq_sum hp_pr hp_inj hx',
          ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        dsimp only [b]; push_cast; ring
      have hΛ_pos : 0 < Real.log (y : ℝ) - Real.log (x : ℝ) :=
        sub_pos.mpr (Real.log_lt_log hx_pos (by exact_mod_cast hxy))
      have hbaker_app := hbaker p hp_pr hp_inj H hH hH2 b B hb_bd hB2
        (by rw [hΛ_eq]; exact hΛ_pos.ne')
      rw [hΛ_eq, abs_of_pos hΛ_pos] at hbaker_app
      -- Bound B ≤ 4 * log x
      have hlogx_pos : 0 < Real.log (x : ℝ) := Real.log_pos (by linarith)
      have hlogx_ge1 : (1 : ℝ) ≤ Real.log (x : ℝ) := by
        have h4 : Real.log 4 ≤ Real.log (x : ℝ) := Real.log_le_log (by norm_num) hx_ge4
        have h4eq : Real.log (4 : ℝ) = 2 * Real.log 2 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
        linarith [Real.log_two_gt_d9]
      have hB_le : B ≤ 4 * Real.log (x : ℝ) := by
        apply max_le
        · have h1 : Real.log (y : ℝ) ≤ Real.log (H * (x : ℝ)) :=
            Real.log_le_log hy_pos hy_le_Hx
          rw [Real.log_mul (by linarith) hx_pos.ne'] at h1
          have h2 : Real.log H ≤ Real.log (x : ℝ) := Real.log_le_log (by linarith) hx_geH
          linarith
        · linarith
      -- Bound C * (log H)^E * (log B)^E ≤ (1/2) * log x
      have hlogB_bd : (Real.log B) ^ E ≤ Clog * (2 * Real.sqrt (Real.log (x : ℝ))) := by
        have h1 := hlog_bd B (by linarith)
        have h2 : B ^ ((1 : ℝ) / 2) ≤ (4 * Real.log (x : ℝ)) ^ ((1 : ℝ) / 2) :=
          Real.rpow_le_rpow (by linarith) hB_le (by norm_num)
        have h3 : (4 * Real.log (x : ℝ)) ^ ((1 : ℝ) / 2) = 2 * Real.sqrt (Real.log (x : ℝ)) := by
          rw [Real.mul_rpow (by norm_num) hlogx_pos.le, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
          have : Real.sqrt 4 = 2 := by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
          rw [this]
        nlinarith
      have hsqrt_ge : 2 * C1 ≤ Real.sqrt (Real.log (x : ℝ)) := by
        have h1 : (2 * C1) ^ 2 ≤ Real.log (x : ℝ) := by
          have := Real.log_le_log (Real.exp_pos _) hx_ge_exp
          rwa [Real.log_exp] at this
        rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2 * C1)]
        exact Real.sqrt_le_sqrt h1
      have hexp_le : C * (Real.log H) ^ E * (Real.log B) ^ E ≤ (1 / 2) * Real.log (x : ℝ) := by
        have hsq : Real.sqrt (Real.log (x : ℝ)) * Real.sqrt (Real.log (x : ℝ)) = Real.log (x : ℝ) :=
          Real.mul_self_sqrt hlogx_pos.le
        have h1 : C * (Real.log H) ^ E * (Real.log B) ^ E ≤
            C1 * Real.sqrt (Real.log (x : ℝ)) := by
          have hfac : 0 ≤ C * (Real.log H) ^ E := by positivity
          calc C * (Real.log H) ^ E * (Real.log B) ^ E
              ≤ C * (Real.log H) ^ E * (Clog * (2 * Real.sqrt (Real.log (x : ℝ)))) :=
                mul_le_mul_of_nonneg_left hlogB_bd hfac
            _ = C1 * Real.sqrt (Real.log (x : ℝ)) := by dsimp only [C1]; ring
        have h2 : C1 * Real.sqrt (Real.log (x : ℝ)) ≤ (1 / 2) * Real.log (x : ℝ) := by
          have hsr_nn : 0 ≤ Real.sqrt (Real.log (x : ℝ)) := Real.sqrt_nonneg _
          nlinarith
        exact h1.trans h2
      -- Combine with (y - x) / x ≥ log y - log x ≥ exp(-1/2 * log x) = 1 / sqrt x
      have hdiv : Real.exp (-(1 / 2) * Real.log (x : ℝ)) ≤ ((y - x : ℕ) : ℝ) / (x : ℝ) := by
        have h1 : Real.exp (-(1 / 2) * Real.log (x : ℝ)) ≤
            Real.exp (-C * (Real.log H) ^ E * (Real.log B) ^ E) := by
          apply Real.exp_le_exp.mpr; linarith
        have h2 : Real.log (y : ℝ) - Real.log (x : ℝ) ≤ ((y : ℝ) - (x : ℝ)) / (x : ℝ) :=
          log_sub_log_le_div hx_pos (by exact_mod_cast hxy)
        have hcast : ((y - x : ℕ) : ℝ) = (y : ℝ) - (x : ℝ) := Nat.cast_sub hxy.le
        rw [hcast]
        exact h1.trans (hbaker_app.trans h2)
      have hsqrt_eq : (x : ℝ) * Real.exp (-(1 / 2) * Real.log (x : ℝ)) = Real.sqrt (x : ℝ) := by
        have h1 : Real.exp (-(1 / 2) * Real.log (x : ℝ)) = (Real.sqrt (x : ℝ))⁻¹ := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hx_pos.le, Real.rpow_def_of_pos hx_pos]
          congr 1; ring
        rw [h1, ← div_eq_mul_inv, div_eq_iff (Real.sqrt_pos.mpr hx_pos).ne',
          Real.mul_self_sqrt hx_pos.le]
      rw [le_div_iff₀ hx_pos] at hdiv
      linarith
    -- Deduce Tendsto to atTop from a_tendsto_atTop
    rw [Filter.tendsto_atTop_atTop]
    intro M
    let N0 : ℕ := max ⌈X0⌉₊ (M * M)
    have hten := (Filter.tendsto_atTop_atTop.mp (a_tendsto_atTop hne hpr)) N0
    rcases hten with ⟨I, hI⟩
    refine ⟨I, fun i hi => ?_⟩
    have hai : N0 ≤ a P i := hI i hi
    have hx_ge : X0 ≤ (a P i : ℝ) := by
      calc X0 ≤ (⌈X0⌉₊ : ℝ) := Nat.le_ceil X0
        _ ≤ (N0 : ℝ) := by exact_mod_cast le_max_left ⌈X0⌉₊ (M * M)
        _ ≤ (a P i : ℝ) := by exact_mod_cast hai
    have hM_le : (M : ℝ) ≤ Real.sqrt (a P i : ℝ) := by
      have hMM : (M : ℝ) ^ 2 ≤ (a P i : ℝ) := by
        have : M * M ≤ a P i := (le_max_right _ _).trans hai
        have hcast : ((M * M : ℕ) : ℝ) ≤ (a P i : ℝ) := by exact_mod_cast this
        simpa [sq] using hcast
      rw [← Real.sqrt_sq (Nat.cast_nonneg M)]
      exact Real.sqrt_le_sqrt hMM
    exact_mod_cast hM_le.trans (hgap_sqrt i hx_ge)

/-!
## Section 7: Tijdeman's Theorem 7 (`erdos_240.variants.tijdeman_epsilon`) & Main Theorem (`erdos_240`)
-/

/-- Extend a finite sequence `f : Fin r → ℕ` by appending `q` at index `r`. -/
private def extFin {r : ℕ} (f : Fin r → ℕ) (q : ℕ) : Fin (r + 1) → ℕ :=
  fun j => if h : j.val < r then f ⟨j.val, h⟩ else q

private lemma extFin_range {r : ℕ} (f : Fin r → ℕ) (q : ℕ) :
    Set.range (extFin f q) = Set.range f ∪ {q} := by
  ext x
  constructor
  · rintro ⟨j, rfl⟩
    dsimp only [extFin]
    split_ifs with h
    · exact Or.inl ⟨⟨j.val, h⟩, rfl⟩
    · exact Or.inr rfl
  · rintro (⟨j, rfl⟩ | rfl)
    · refine ⟨⟨j.val, by omega⟩, ?_⟩
      simp [extFin]
    · refine ⟨⟨r, by omega⟩, ?_⟩
      simp [extFin]

/-- A finite strictly increasing list of primes `f : Fin r → ℕ` is `ε`-good if every coprime pair
`x < y` of `f`-smooth numbers satisfies `y - x ≥ x^(1 - ε)`. -/
private def GoodSeq (ε : ℝ) (r : ℕ) (f : Fin r → ℕ) : Prop :=
  (∀ j, (f j).Prime) ∧
  StrictMono f ∧
  (∀ x y : ℕ, x ∈ Erdos675.composedOf (Set.range f) →
    y ∈ Erdos675.composedOf (Set.range f) →
    Nat.Coprime x y → x < y → (x : ℝ) ^ (1 - ε) ≤ (y : ℝ) - (x : ℝ))

private lemma pow_sub_pow_ge_mul {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ∀ k : ℕ, 1 ≤ k → (b - a) * a ^ (k - 1) ≤ b ^ k - a ^ k
  | 0, hk => by omega
  | 1, _ => by simp
  | k + 2, _ => by
      have ih := pow_sub_pow_ge_mul ha hab (k + 1) (by omega)
      have hb : 0 ≤ b := le_trans ha hab
      have hpow : a ^ (k + 1) ≤ b ^ (k + 1) := pow_le_pow_left₀ ha hab (k + 1)
      have h1 : (b - a) * b ^ (k + 1) ≤ b ^ (k + 2) - a ^ (k + 2) := by
        have hdiff : b ^ (k + 2) - a ^ (k + 2) =
            (b - a) * b ^ (k + 1) + a * (b ^ (k + 1) - a ^ (k + 1)) := by ring
        have hnn : 0 ≤ a * (b ^ (k + 1) - a ^ (k + 1)) := mul_nonneg ha (sub_nonneg.mpr hpow)
        linarith
      have h2 : (b - a) * a ^ (k + 1) ≤ (b - a) * b ^ (k + 1) :=
        mul_le_mul_of_nonneg_left hpow (sub_nonneg.mpr hab)
      simpa using h2.trans h1

/-- Key fiber diameter bound: if `q1 < q2` both lie in `[1, T]` and satisfy either Case A
(`u < v * q^k`, `v * q^k - u < u^(1-ε)`) or Case B (`u * q^k < v`, `v - u * q^k < (u * q^k)^(1-ε)`)
for the same `(u, v, k)` (`u, v ≥ 1`, `k ≥ 1`), then `q2 - q1 < T^(1 - ε)`. -/
private lemma fiber_gap_lt_caseA {ε T : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    {u v k q1 q2 : ℕ} (hu : 1 ≤ u) (hv : 1 ≤ v) (hk : 1 ≤ k)
    (hq1 : 1 ≤ q1) (hq12 : q1 < q2) (hq1T : (q1 : ℝ) ≤ T)
    (h1 : u < v * q1 ^ k)
    (h2 : ((v * q2 ^ k : ℕ) : ℝ) - (u : ℝ) < (u : ℝ) ^ (1 - ε)) :
    (q2 : ℝ) - (q1 : ℝ) < T ^ (1 - ε) := by
  have hu_pos : (0 : ℝ) < (u : ℝ) := by exact_mod_cast hu
  have hv_pos : (0 : ℝ) < (v : ℝ) := by exact_mod_cast hv
  have hq1_ge1 : (1 : ℝ) ≤ (q1 : ℝ) := by exact_mod_cast hq1
  have hq1_pos : (0 : ℝ) < (q1 : ℝ) := by linarith
  have hq12_r : (q1 : ℝ) < (q2 : ℝ) := by exact_mod_cast hq12
  have h1_r : (u : ℝ) < (v : ℝ) * (q1 : ℝ) ^ k := by exact_mod_cast h1
  have hdiff : (v : ℝ) * ((q2 : ℝ) ^ k - (q1 : ℝ) ^ k) < (u : ℝ) ^ (1 - ε) := by
    have h2' : (v : ℝ) * (q2 : ℝ) ^ k - (u : ℝ) < (u : ℝ) ^ (1 - ε) := by
      simpa [Nat.cast_mul, Nat.cast_pow] using h2
    linarith
  have hpow := pow_sub_pow_ge_mul hq1_pos.le hq12_r.le k hk
  have hmul : (v : ℝ) * (q1 : ℝ) ^ (k - 1) * ((q2 : ℝ) - (q1 : ℝ)) <
      ((v : ℝ) * (q1 : ℝ) ^ k) ^ (1 - ε) := by
    have hstep1 : (v : ℝ) * (q1 : ℝ) ^ (k - 1) * ((q2 : ℝ) - (q1 : ℝ)) ≤
        (v : ℝ) * ((q2 : ℝ) ^ k - (q1 : ℝ) ^ k) := by
      have := mul_le_mul_of_nonneg_left hpow hv_pos.le
      linarith
    have hstep2 : (u : ℝ) ^ (1 - ε) < ((v : ℝ) * (q1 : ℝ) ^ k) ^ (1 - ε) :=
      Real.rpow_lt_rpow hu_pos.le h1_r (by linarith)
    exact lt_of_le_of_lt (hstep1.trans hdiff.le) (by linarith)
  have hA_pos : (0 : ℝ) < (v : ℝ) * (q1 : ℝ) ^ k := by positivity
  have hB_pos : (0 : ℝ) < (v : ℝ) * (q1 : ℝ) ^ (k - 1) := by positivity
  have hsplit : ((v : ℝ) * (q1 : ℝ) ^ k) ^ (1 - ε) =
      (v : ℝ) * (q1 : ℝ) ^ (k - 1) * ((q1 : ℝ) * ((v : ℝ) * (q1 : ℝ) ^ k) ^ (-ε)) := by
    have hpow_eq : (q1 : ℝ) ^ (k - 1) * (q1 : ℝ) = (q1 : ℝ) ^ k := by
      rw [← pow_succ, Nat.sub_add_cancel hk]
    rw [show (1 - ε : ℝ) = 1 + (-ε) by ring, Real.rpow_add hA_pos, Real.rpow_one]
    calc (v : ℝ) * (q1 : ℝ) ^ k * ((v : ℝ) * (q1 : ℝ) ^ k) ^ (-ε)
        = (v : ℝ) * ((q1 : ℝ) ^ (k - 1) * (q1 : ℝ)) * ((v : ℝ) * (q1 : ℝ) ^ k) ^ (-ε) := by
            rw [hpow_eq]
      _ = (v : ℝ) * (q1 : ℝ) ^ (k - 1) * ((q1 : ℝ) * ((v : ℝ) * (q1 : ℝ) ^ k) ^ (-ε)) := by ring
  rw [hsplit] at hmul
  have hlt : (q2 : ℝ) - (q1 : ℝ) < (q1 : ℝ) * ((v : ℝ) * (q1 : ℝ) ^ k) ^ (-ε) :=
    lt_of_mul_lt_mul_left hmul hB_pos.le
  have hge_q1 : (q1 : ℝ) ≤ (v : ℝ) * (q1 : ℝ) ^ k := by
    have hv1 : (1 : ℝ) ≤ (v : ℝ) := by exact_mod_cast hv
    have hqk : (q1 : ℝ) ≤ (q1 : ℝ) ^ k := by
      calc (q1 : ℝ) = (q1 : ℝ) ^ 1 := (pow_one _).symm
        _ ≤ (q1 : ℝ) ^ k := pow_le_pow_right₀ hq1_ge1 hk
    nlinarith
  have hrpow_le : ((v : ℝ) * (q1 : ℝ) ^ k) ^ (-ε) ≤ (q1 : ℝ) ^ (-ε) :=
    Real.rpow_le_rpow_of_nonpos hq1_pos hge_q1 (by linarith)
  have hq1_rpow : (q1 : ℝ) * (q1 : ℝ) ^ (-ε) = (q1 : ℝ) ^ (1 - ε) := by
    rw [show (1 - ε : ℝ) = 1 + (-ε) by ring, Real.rpow_add hq1_pos, Real.rpow_one]
  have hT_le : (q1 : ℝ) ^ (1 - ε) ≤ T ^ (1 - ε) :=
    Real.rpow_le_rpow hq1_pos.le hq1T (by linarith)
  calc (q2 : ℝ) - (q1 : ℝ)
      < (q1 : ℝ) * ((v : ℝ) * (q1 : ℝ) ^ k) ^ (-ε) := hlt
    _ ≤ (q1 : ℝ) * (q1 : ℝ) ^ (-ε) := mul_le_mul_of_nonneg_left hrpow_le hq1_pos.le
    _ = (q1 : ℝ) ^ (1 - ε) := hq1_rpow
    _ ≤ T ^ (1 - ε) := hT_le

private lemma fiber_gap_lt_caseB {ε T : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    {u v k q1 q2 : ℕ} (hu : 1 ≤ u) (hk : 1 ≤ k)
    (hq1 : 1 ≤ q1) (hq12 : q1 < q2) (hq1T : (q1 : ℝ) ≤ T)
    (h1 : (v : ℝ) - ((u * q1 ^ k : ℕ) : ℝ) < ((u * q1 ^ k : ℕ) : ℝ) ^ (1 - ε))
    (h2 : u * q2 ^ k < v) :
    (q2 : ℝ) - (q1 : ℝ) < T ^ (1 - ε) := by
  have hu_pos : (0 : ℝ) < (u : ℝ) := by exact_mod_cast hu
  have hq1_ge1 : (1 : ℝ) ≤ (q1 : ℝ) := by exact_mod_cast hq1
  have hq1_pos : (0 : ℝ) < (q1 : ℝ) := by linarith
  have hq12_r : (q1 : ℝ) < (q2 : ℝ) := by exact_mod_cast hq12
  have h2_r : (u : ℝ) * (q2 : ℝ) ^ k < (v : ℝ) := by exact_mod_cast h2
  have h1' : (v : ℝ) - (u : ℝ) * (q1 : ℝ) ^ k < ((u : ℝ) * (q1 : ℝ) ^ k) ^ (1 - ε) := by
    simpa [Nat.cast_mul, Nat.cast_pow] using h1
  have hdiff : (u : ℝ) * ((q2 : ℝ) ^ k - (q1 : ℝ) ^ k) < ((u : ℝ) * (q1 : ℝ) ^ k) ^ (1 - ε) := by
    linarith
  have hpow := pow_sub_pow_ge_mul hq1_pos.le hq12_r.le k hk
  have hmul : (u : ℝ) * (q1 : ℝ) ^ (k - 1) * ((q2 : ℝ) - (q1 : ℝ)) <
      ((u : ℝ) * (q1 : ℝ) ^ k) ^ (1 - ε) := by
    have hstep : (u : ℝ) * (q1 : ℝ) ^ (k - 1) * ((q2 : ℝ) - (q1 : ℝ)) ≤
        (u : ℝ) * ((q2 : ℝ) ^ k - (q1 : ℝ) ^ k) := by
      have := mul_le_mul_of_nonneg_left hpow hu_pos.le
      linarith
    exact lt_of_le_of_lt hstep hdiff
  have hA_pos : (0 : ℝ) < (u : ℝ) * (q1 : ℝ) ^ k := by positivity
  have hB_pos : (0 : ℝ) < (u : ℝ) * (q1 : ℝ) ^ (k - 1) := by positivity
  have hsplit : ((u : ℝ) * (q1 : ℝ) ^ k) ^ (1 - ε) =
      (u : ℝ) * (q1 : ℝ) ^ (k - 1) * ((q1 : ℝ) * ((u : ℝ) * (q1 : ℝ) ^ k) ^ (-ε)) := by
    have hpow_eq : (q1 : ℝ) ^ (k - 1) * (q1 : ℝ) = (q1 : ℝ) ^ k := by
      rw [← pow_succ, Nat.sub_add_cancel hk]
    rw [show (1 - ε : ℝ) = 1 + (-ε) by ring, Real.rpow_add hA_pos, Real.rpow_one]
    calc (u : ℝ) * (q1 : ℝ) ^ k * ((u : ℝ) * (q1 : ℝ) ^ k) ^ (-ε)
        = (u : ℝ) * ((q1 : ℝ) ^ (k - 1) * (q1 : ℝ)) * ((u : ℝ) * (q1 : ℝ) ^ k) ^ (-ε) := by
            rw [hpow_eq]
      _ = (u : ℝ) * (q1 : ℝ) ^ (k - 1) * ((q1 : ℝ) * ((u : ℝ) * (q1 : ℝ) ^ k) ^ (-ε)) := by ring
  rw [hsplit] at hmul
  have hlt : (q2 : ℝ) - (q1 : ℝ) < (q1 : ℝ) * ((u : ℝ) * (q1 : ℝ) ^ k) ^ (-ε) :=
    lt_of_mul_lt_mul_left hmul hB_pos.le
  have hge_q1 : (q1 : ℝ) ≤ (u : ℝ) * (q1 : ℝ) ^ k := by
    have hu1 : (1 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu
    have hqk : (q1 : ℝ) ≤ (q1 : ℝ) ^ k := by
      calc (q1 : ℝ) = (q1 : ℝ) ^ 1 := (pow_one _).symm
        _ ≤ (q1 : ℝ) ^ k := pow_le_pow_right₀ hq1_ge1 hk
    nlinarith
  have hrpow_le : ((u : ℝ) * (q1 : ℝ) ^ k) ^ (-ε) ≤ (q1 : ℝ) ^ (-ε) :=
    Real.rpow_le_rpow_of_nonpos hq1_pos hge_q1 (by linarith)
  have hq1_rpow : (q1 : ℝ) * (q1 : ℝ) ^ (-ε) = (q1 : ℝ) ^ (1 - ε) := by
    rw [show (1 - ε : ℝ) = 1 + (-ε) by ring, Real.rpow_add hq1_pos, Real.rpow_one]
  have hT_le : (q1 : ℝ) ^ (1 - ε) ≤ T ^ (1 - ε) :=
    Real.rpow_le_rpow hq1_pos.le hq1T (by linarith)
  calc (q2 : ℝ) - (q1 : ℝ)
      < (q1 : ℝ) * ((u : ℝ) * (q1 : ℝ) ^ k) ^ (-ε) := hlt
    _ ≤ (q1 : ℝ) * (q1 : ℝ) ^ (-ε) := mul_le_mul_of_nonneg_left hrpow_le hq1_pos.le
    _ = (q1 : ℝ) ^ (1 - ε) := hq1_rpow
    _ ≤ T ^ (1 - ε) := hT_le

private lemma card_le_of_pair_gap_lt {S : Finset ℕ} {D : ℝ} (hD : 0 ≤ D)
    (hgap : ∀ a ∈ S, ∀ b ∈ S, a < b → (b : ℝ) - (a : ℝ) < D) :
    (S.card : ℝ) ≤ D + 1 := by
  by_cases hne : S.Nonempty
  · let a0 := S.min' hne
    have ha0 : a0 ∈ S := Finset.min'_mem S hne
    have hsub : S ⊆ Finset.Icc a0 (a0 + ⌊D⌋₊) := by
      intro b hb
      rw [Finset.mem_Icc]
      have hle : a0 ≤ b := Finset.min'_le S b hb
      refine ⟨hle, ?_⟩
      by_cases heq : b = a0
      · omega
      · have hlt : a0 < b := lt_of_le_of_ne hle (Ne.symm heq)
        have hbd := hgap a0 ha0 b hb hlt
        have hba : ((b - a0 : ℕ) : ℝ) < D := by
          rw [Nat.cast_sub hle]; exact hbd
        have hnat : b - a0 ≤ ⌊D⌋₊ := Nat.le_floor hba.le
        omega
    have hcard : S.card ≤ ⌊D⌋₊ + 1 := by
      calc S.card ≤ (Finset.Icc a0 (a0 + ⌊D⌋₊)).card := Finset.card_le_card hsub
        _ = ⌊D⌋₊ + 1 := by rw [Nat.card_Icc]; omega
    calc (S.card : ℝ) ≤ (⌊D⌋₊ : ℝ) + 1 := by exact_mod_cast hcard
      _ ≤ D + 1 := by linarith [Nat.floor_le hD]
  · simp [Finset.not_nonempty_iff_eq_empty.mp hne]
    linarith

set_option maxHeartbeats 800000 in
/-- Inductive step of Tijdeman's Theorem 7: any `ε`-good finite strictly increasing prime sequence
`f : Fin r → ℕ` (`r ≥ 1`) can be extended by a strictly larger prime `q` to an `ε`-good sequence
`extFin f q : Fin (r + 1) → ℕ`. -/
private lemma tijdeman_inductive_step {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    {r : ℕ} (hr : 1 ≤ r) {f : Fin r → ℕ} (hf : GoodSeq ε r f) :
    ∃ q : ℕ, (∀ j, f j < q) ∧ GoodSeq ε (r + 1) (extFin f q) := by
  classical
  rcases hf with ⟨hf_pr, hf_mono, hf_good⟩
  let P0 : ℕ := f ⟨r - 1, by omega⟩
  have hf_le_P0 : ∀ j : Fin r, f j ≤ P0 := fun j =>
    hf_mono.monotone (show j ≤ ⟨r - 1, by omega⟩ by change j.val ≤ r - 1; omega)
  rcases baker_rational_primes (r + 1) (by omega) with ⟨C, E, hC, hE, hbaker⟩
  rcases log_pow_le_const_mul_rpow (K := E) (δ := (1 : ℝ) / 2) (by norm_num) with
    ⟨Clog, hClog, hlog_bd⟩
  -- Exponent bound constant C1 (depends only on r, ε, C, E)
  let C0 : ℝ := 2 * C * Clog / ε
  have hC0_pos : 0 < C0 := by positivity
  let C1 : ℝ := C0 ^ 2
  have hC1_pos : 0 < C1 := by positivity
  let C2 : ℝ := 4 * C1 + 1
  have hC2_pos : 0 < C2 := by positivity
  -- Choose T = 2 * m large enough so that:
  -- (1) T ≥ 16, log T ≥ 1, M = ⌊T / (8 * log T)⌋₊ ≥ max P0 2
  -- (2) 32 * C2^(2*r + 1) * (log T)^(2*E*(2*r + 1) + 1) < T^ε
  let Kexp : ℕ := 2 * E * (2 * r + 1) + 1
  rcases log_pow_le_const_mul_rpow (K := Kexp) (δ := ε / 2) (by positivity) with
    ⟨Cpow, hCpow, hpow_bd⟩
  let A_big : ℝ := 32 * C2 ^ (2 * r + 1) * Cpow + 1
  have hA_pos : 0 < A_big := by positivity
  -- Also need T / (8 * log T) ≥ max P0 2 + 1; since log T ≤ 2 * T^(1/2), T / (8 * log T) ≥ T^(1/2) / 16
  let T_min1 : ℝ := (16 * ((max P0 2 : ℕ) + 1 : ℝ)) ^ 2
  let T_min2 : ℝ := (A_big + 1) ^ (2 / ε)
  let m : ℕ := max 8 (max (⌈T_min1⌉₊ + 1) (⌈T_min2⌉₊ + 1))
  have hm4 : 4 ≤ m := by omega
  let Tnat : ℕ := 2 * m
  let T : ℝ := (Tnat : ℝ)
  have hT_ge16 : (16 : ℝ) ≤ T := by
    have : 16 ≤ Tnat := by omega
    dsimp only [T]; exact_mod_cast this
  have hT_pos : (0 : ℝ) < T := by linarith
  have hlogT_ge1 : (1 : ℝ) ≤ Real.log T := by
    have h1 : Real.log 16 ≤ Real.log T := Real.log_le_log (by norm_num) hT_ge16
    have h16 : Real.log (16 : ℝ) = 4 * Real.log 2 := by
      rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num
    linarith [Real.log_two_gt_d9]
  have hlogT_pos : 0 < Real.log T := by linarith
  have hT_gt_min1 : T_min1 < T := by
    have h1 : ⌈T_min1⌉₊ + 1 ≤ m := le_trans (le_max_left _ _) (le_max_right _ _)
    have h2 : T_min1 ≤ (⌈T_min1⌉₊ : ℝ) := Nat.le_ceil T_min1
    have h3 : (⌈T_min1⌉₊ : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast h1
    have hT_eq : T = 2 * (m : ℝ) := by dsimp only [T, Tnat]; push_cast; ring
    linarith
  have hT_gt_min2 : T_min2 < T := by
    have h1 : ⌈T_min2⌉₊ + 1 ≤ m := le_trans (le_max_right _ _) (le_max_right _ _)
    have h2 : T_min2 ≤ (⌈T_min2⌉₊ : ℝ) := Nat.le_ceil T_min2
    have h3 : (⌈T_min2⌉₊ : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast h1
    have hT_eq : T = 2 * (m : ℝ) := by dsimp only [T, Tnat]; push_cast; ring
    linarith
  -- M = ⌊T / (8 * log T)⌋₊
  let M : ℕ := ⌊T / (8 * Real.log T)⌋₊
  have hM_ge : max P0 2 ≤ M := by
    have hlog_le : Real.log T ≤ 2 * Real.sqrt T := by
      have := log_le_rpow_div hT_pos (α := (1 : ℝ) / 2) (by norm_num)
      rw [← Real.sqrt_eq_rpow] at this
      linarith
    have hsqrt_gt : 16 * ((max P0 2 : ℕ) + 1 : ℝ) < Real.sqrt T := by
      have hpos : 0 ≤ 16 * ((max P0 2 : ℕ) + 1 : ℝ) := by positivity
      rw [← Real.sqrt_sq hpos]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) hT_gt_min1
    have hdiv_ge : ((max P0 2 : ℕ) : ℝ) + 1 ≤ T / (8 * Real.log T) := by
      rw [le_div_iff₀ (by positivity)]
      have hsq : Real.sqrt T * Real.sqrt T = T := Real.mul_self_sqrt hT_pos.le
      nlinarith [Real.sqrt_nonneg T]
    have hfl := Nat.lt_floor_add_one (T / (8 * Real.log T))
    have hcast : ((max P0 2 : ℕ) : ℝ) < (M : ℝ) + 1 := by
      dsimp only [M]; linarith
    have hnat : max P0 2 < M + 1 := by exact_mod_cast hcast
    omega
  have hM_le_T : M ≤ Tnat := by
    have h1 : (M : ℝ) ≤ T / (8 * Real.log T) := Nat.floor_le (by positivity)
    have h2 : T / (8 * Real.log T) ≤ T := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    have h3 : (M : ℝ) ≤ (Tnat : ℝ) := h1.trans h2
    exact_mod_cast h3
  -- Define GoodRange = primes in (M, T]
  let GoodRange : Finset ℕ := (Finset.Ioc M Tnat).filter Nat.Prime
  have hGoodRange_card : T / (8 * Real.log T) ≤ (GoodRange.card : ℝ) := by
    have hcheb := card_primes_Icc_ge m hm4
    have hT_eq : (2 * m : ℝ) = T := by dsimp only [T, Tnat]; push_cast; ring
    have hcheb' : T / (4 * Real.log T) ≤
        (((Finset.Icc 1 Tnat).filter Nat.Prime).card : ℝ) := by
      have h1 : (m : ℝ) / (2 * Real.log (2 * (m : ℝ))) = T / (4 * Real.log T) := by
        rw [hT_eq]; field_simp; linarith
      simpa [Tnat, h1] using hcheb
    have hsplit : (Finset.Icc 1 Tnat).filter Nat.Prime ⊆
        (Finset.Icc 1 M).filter Nat.Prime ∪ GoodRange := by
      intro q hq
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc,
        GoodRange] at hq ⊢
      by_cases hqM : q ≤ M
      · exact Or.inl ⟨⟨hq.1.1, hqM⟩, hq.2⟩
      · exact Or.inr ⟨⟨by omega, hq.1.2⟩, hq.2⟩
    have hcard_union : ((Finset.Icc 1 Tnat).filter Nat.Prime).card ≤
        ((Finset.Icc 1 M).filter Nat.Prime).card + GoodRange.card :=
      (Finset.card_le_card hsplit).trans (Finset.card_union_le _ _)
    have hcard_M : ((Finset.Icc 1 M).filter Nat.Prime).card ≤ M := by
      calc ((Finset.Icc 1 M).filter Nat.Prime).card
          ≤ (Finset.Icc 1 M).card := Finset.card_filter_le _ _
        _ = M := by simp
    have hM_le_div : (M : ℝ) ≤ T / (8 * Real.log T) := Nat.floor_le (by positivity)
    have hcast_u : (((Finset.Icc 1 Tnat).filter Nat.Prime).card : ℝ) ≤
        (M : ℝ) + (GoodRange.card : ℝ) := by
      exact_mod_cast hcard_union.trans (Nat.add_le_add_right hcard_M _)
    have h2x : T / (4 * Real.log T) = 2 * (T / (8 * Real.log T)) := by ring
    linarith
  -- Define Bad primes in GoodRange
  let IsBad (q : ℕ) : Prop :=
    ∃ x y : ℕ, x ∈ Erdos675.composedOf (Set.range (extFin f q)) ∧
      y ∈ Erdos675.composedOf (Set.range (extFin f q)) ∧
      Nat.Coprime x y ∧ x < y ∧ (y : ℝ) - (x : ℝ) < (x : ℝ) ^ (1 - ε)
  let Bad : Finset ℕ := GoodRange.filter IsBad
  -- Exponent bound L
  let L : ℕ := ⌊4 * C1 * (Real.log T) ^ (2 * E)⌋₊ + 1
  have hL_le : (L : ℝ) ≤ C2 * (Real.log T) ^ (2 * E) := by
    have hfl : (⌊4 * C1 * (Real.log T) ^ (2 * E)⌋₊ : ℝ) ≤ 4 * C1 * (Real.log T) ^ (2 * E) :=
      Nat.floor_le (by positivity)
    have hpow_ge1 : (1 : ℝ) ≤ (Real.log T) ^ (2 * E) := one_le_pow₀ hlogT_ge1
    dsimp only [L, C2]; push_cast; nlinarith
  -- Index set for (eu, ev, k)
  let Idx := (Fin r → Fin L) × (Fin r → Fin L) × Fin L
  let valOf (e : Fin r → Fin L) : ℕ := ∏ j : Fin r, (f j) ^ ((e j).val)
  have hvalOf_pos : ∀ e : Fin r → Fin L, 1 ≤ valOf e := by
    intro e
    dsimp only [valOf]
    exact Nat.one_le_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr
      (fun j _ => pow_ne_zero _ (hf_pr j).ne_zero))
  let FiberA (idx : Idx) : Finset ℕ :=
    GoodRange.filter (fun q =>
      let u := valOf idx.1
      let v := valOf idx.2.1
      let k := idx.2.2.val
      1 ≤ k ∧ u < v * q ^ k ∧ ((v * q ^ k : ℕ) : ℝ) - (u : ℝ) < (u : ℝ) ^ (1 - ε))
  let FiberB (idx : Idx) : Finset ℕ :=
    GoodRange.filter (fun q =>
      let u := valOf idx.1
      let v := valOf idx.2.1
      let k := idx.2.2.val
      1 ≤ k ∧ u * q ^ k < v ∧ (v : ℝ) - ((u * q ^ k : ℕ) : ℝ) < ((u * q ^ k : ℕ) : ℝ) ^ (1 - ε))
  -- Every bad prime lies in some FiberA or FiberB
  have hBad_sub : Bad ⊆ (Finset.univ.biUnion FiberA) ∪ (Finset.univ.biUnion FiberB) := by
    intro q hq
    rw [Finset.mem_filter] at hq
    rcases hq with ⟨hq_good, x, y, hx_mem, hy_mem, hcop, hxy, hgap⟩
    have hq_Ioc : M < q ∧ q ≤ Tnat := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq_good).1)
    have hq_pr : q.Prime := (Finset.mem_filter.mp hq_good).2
    have hq_gt_f : ∀ j : Fin r, f j < q := fun j =>
      lt_of_le_of_lt ((hf_le_P0 j).trans ((le_max_left P0 2).trans hM_ge)) hq_Ioc.1
    -- q must divide x or y (otherwise contradicts hf_good)
    have hq_dvd_or : q ∣ x ∨ q ∣ y := by
      by_contra hno
      push Not at hno
      have hx_f : x ∈ Erdos675.composedOf (Set.range f) := by
        refine ⟨hx_mem.1, fun p hp hpd => ?_⟩
        have hmem := hx_mem.2 p hp hpd
        rw [extFin_range] at hmem
        rcases hmem with h1 | h2
        · exact h1
        · exfalso; rw [Set.mem_singleton_iff] at h2; subst h2; exact hno.1 hpd
      have hy_f : y ∈ Erdos675.composedOf (Set.range f) := by
        refine ⟨hy_mem.1, fun p hp hpd => ?_⟩
        have hmem := hy_mem.2 p hp hpd
        rw [extFin_range] at hmem
        rcases hmem with h1 | h2
        · exact h1
        · exfalso; rw [Set.mem_singleton_iff] at h2; subst h2; exact hno.2 hpd
      have := hf_good x y hx_f hy_f hcop hxy
      linarith
    -- x ≥ 2 (since if x = 1, 1^(1-ε) = 1 ≤ y - x)
    have hx_ge2 : 2 ≤ x := by
      by_contra hx1
      have hx_eq1 : x = 1 := by have := hx_mem.1; omega
      subst hx_eq1
      have h1 : ((1 : ℕ) : ℝ) ^ (1 - ε) = 1 := by simp
      have h2 : (1 : ℝ) ≤ (y : ℝ) - ((1 : ℕ) : ℝ) := by
        have : 2 ≤ y := by omega
        have : (2 : ℝ) ≤ (y : ℝ) := by exact_mod_cast this
        simp only [Nat.cast_one]; linarith
      linarith
    have hx_pos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx_mem.1
    have hy_pos : (0 : ℝ) < (y : ℝ) := by exact_mod_cast hy_mem.1
    -- y < 2 * x (since y - x < x^(1-ε) ≤ x)
    have hy_lt_2x : (y : ℝ) < 2 * (x : ℝ) := by
      have hx1 : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx_mem.1
      have hle : (x : ℝ) ^ (1 - ε) ≤ (x : ℝ) := by
        calc (x : ℝ) ^ (1 - ε) ≤ (x : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
          _ = (x : ℝ) := Real.rpow_one _
      linarith
    -- Baker upper bound on log y
    have hlogx_pos : 0 < Real.log (x : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < x by omega))
    have hlogy_lt_2logx : Real.log (y : ℝ) < 2 * Real.log (x : ℝ) := by
      have h1 : (y : ℝ) < (x : ℝ) ^ 2 := by
        have hx2 : (2 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx_ge2
        nlinarith
      have h2 := Real.log_lt_log hy_pos h1
      rwa [Real.log_pow, Nat.cast_ofNat] at h2
    have h4logx_ge2 : (2 : ℝ) ≤ 4 * Real.log (x : ℝ) := by
      have : Real.log 2 ≤ Real.log (x : ℝ) := Real.log_le_log (by norm_num) (by exact_mod_cast hx_ge2)
      linarith [Real.log_two_gt_d9]
    -- Apply Baker to extFin f q
    have hext_pr : ∀ j : Fin (r + 1), (extFin f q j).Prime := by
      intro j; dsimp only [extFin]; split_ifs with h
      · exact hf_pr ⟨j.val, h⟩
      · exact hq_pr
    have hext_inj : Function.Injective (extFin f q) := by
      intro j1 j2 heq
      by_cases h1 : j1.val < r <;> by_cases h2 : j2.val < r
      · simp only [extFin, dif_pos h1, dif_pos h2] at heq
        have hv : (⟨j1.val, h1⟩ : Fin r).val = (⟨j2.val, h2⟩ : Fin r).val :=
          congrArg Fin.val (hf_mono.injective heq)
        exact Fin.ext hv
      · simp only [extFin, dif_pos h1, dif_neg h2] at heq
        exact absurd heq (hq_gt_f ⟨j1.val, h1⟩).ne
      · simp only [extFin, dif_neg h1, dif_pos h2] at heq
        exact absurd heq.symm (hq_gt_f ⟨j2.val, h2⟩).ne
      · exact Fin.ext (by omega)
    have hext_le : ∀ j : Fin (r + 1), (extFin f q j : ℝ) ≤ T := by
      intro j; dsimp only [extFin, T]; split_ifs with h
      · exact_mod_cast (hq_gt_f ⟨j.val, h⟩).le.trans hq_Ioc.2
      · exact_mod_cast hq_Ioc.2
    let b : Fin (r + 1) → ℤ := fun j =>
      (y.factorization (extFin f q j) : ℤ) - (x.factorization (extFin f q j) : ℤ)
    let B : ℝ := 4 * Real.log (x : ℝ)
    have hb_bd : ∀ j, |(b j : ℝ)| ≤ B := by
      intro j
      have hfx := factorization_le_two_mul_log (hext_pr j) hx_mem.1
      have hfy := factorization_le_two_mul_log (hext_pr j) hy_mem.1
      have hfx_nn : (0 : ℝ) ≤ (x.factorization (extFin f q j) : ℝ) := Nat.cast_nonneg _
      have hfy_nn : (0 : ℝ) ≤ (y.factorization (extFin f q j) : ℝ) := Nat.cast_nonneg _
      dsimp only [b, B]; push_cast; rw [abs_le]; constructor <;> linarith
    have hΛ_eq : (∑ j : Fin (r + 1), (b j : ℝ) * Real.log (extFin f q j : ℝ)) =
        Real.log (y : ℝ) - Real.log (x : ℝ) := by
      rw [log_composedOf_eq_sum hext_pr hext_inj hy_mem,
        log_composedOf_eq_sum hext_pr hext_inj hx_mem, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      dsimp only [b]; push_cast; ring
    have hΛ_pos : 0 < Real.log (y : ℝ) - Real.log (x : ℝ) :=
      sub_pos.mpr (Real.log_lt_log hx_pos (by exact_mod_cast hxy))
    have hbaker_app := hbaker (extFin f q) hext_pr hext_inj T hext_le (by linarith)
      b B hb_bd h4logx_ge2 (by rw [hΛ_eq]; exact hΛ_pos.ne')
    rw [hΛ_eq, abs_of_pos hΛ_pos] at hbaker_app
    -- Upper bound on Λ: Λ ≤ (y - x)/x < x^(-ε) = exp(-ε * log x)
    have hΛ_lt : Real.log (y : ℝ) - Real.log (x : ℝ) < Real.exp (-ε * Real.log (x : ℝ)) := by
      have h1 := log_sub_log_le_div hx_pos (show (x : ℝ) < (y : ℝ) by exact_mod_cast hxy)
      have h2 : ((y : ℝ) - (x : ℝ)) / (x : ℝ) < (x : ℝ) ^ (1 - ε) / (x : ℝ) :=
        div_lt_div_of_pos_right hgap hx_pos
      have h3 : (x : ℝ) ^ (1 - ε) / (x : ℝ) = Real.exp (-ε * Real.log (x : ℝ)) := by
        rw [show (1 - ε : ℝ) = 1 + (-ε) by ring, Real.rpow_add hx_pos, Real.rpow_one,
          mul_div_cancel_left₀ _ hx_pos.ne', Real.rpow_def_of_pos hx_pos, mul_comm]
      linarith
    have hexp_lt : Real.exp (-C * (Real.log T) ^ E * (Real.log B) ^ E) <
        Real.exp (-ε * Real.log (x : ℝ)) := lt_of_le_of_lt hbaker_app hΛ_lt
    have hlin : ε * Real.log (x : ℝ) < C * (Real.log T) ^ E * (Real.log B) ^ E := by
      have := Real.exp_lt_exp.mp hexp_lt; linarith
    have hlogB_le : (Real.log B) ^ E ≤ Clog * (2 * Real.sqrt (Real.log (x : ℝ))) := by
      have h1 := hlog_bd B (by linarith)
      have h2 : B ^ ((1 : ℝ) / 2) = 2 * Real.sqrt (Real.log (x : ℝ)) := by
        dsimp only [B]
        rw [Real.mul_rpow (by norm_num) hlogx_pos.le, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
        have : Real.sqrt 4 = 2 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        rw [this]
      rw [h2] at h1; exact h1
    have hsqrt_lt : Real.sqrt (Real.log (x : ℝ)) < C0 * (Real.log T) ^ E := by
      have hsr_pos : 0 < Real.sqrt (Real.log (x : ℝ)) := Real.sqrt_pos.mpr hlogx_pos
      have hsq : Real.sqrt (Real.log (x : ℝ)) * Real.sqrt (Real.log (x : ℝ)) = Real.log (x : ℝ) :=
        Real.mul_self_sqrt hlogx_pos.le
      have h1 : ε * (Real.sqrt (Real.log (x : ℝ)) * Real.sqrt (Real.log (x : ℝ))) <
          C * (Real.log T) ^ E * (Clog * (2 * Real.sqrt (Real.log (x : ℝ)))) := by
        rw [hsq]
        exact lt_of_lt_of_le hlin (mul_le_mul_of_nonneg_left hlogB_le (by positivity))
      have h2 : (ε * Real.sqrt (Real.log (x : ℝ))) * Real.sqrt (Real.log (x : ℝ)) <
          (2 * C * Clog * (Real.log T) ^ E) * Real.sqrt (Real.log (x : ℝ)) := by linarith
      have h3 : ε * Real.sqrt (Real.log (x : ℝ)) < 2 * C * Clog * (Real.log T) ^ E :=
        lt_of_mul_lt_mul_right h2 hsr_pos.le
      dsimp only [C0]
      rw [div_mul_eq_mul_div, lt_div_iff₀ hε0]; linarith
    have hlogx_lt : Real.log (x : ℝ) < C1 * (Real.log T) ^ (2 * E) := by
      have h1 : (Real.sqrt (Real.log (x : ℝ))) ^ 2 < (C0 * (Real.log T) ^ E) ^ 2 :=
        pow_lt_pow_left₀ hsqrt_lt (Real.sqrt_nonneg _) (by norm_num)
      rw [Real.sq_sqrt hlogx_pos.le, mul_pow, ← pow_mul, mul_comm E 2] at h1
      exact h1
    -- Every prime exponent of x and y is < L
    have hexp_lt_L : ∀ {m : ℕ} {pr : ℕ}, pr.Prime → 0 < m → m ≤ y →
        m.factorization pr < L := by
      intro m pr hpr_m hm_pos hm_le
      have h1 := factorization_le_two_mul_log hpr_m hm_pos
      have h2 : Real.log (m : ℝ) ≤ Real.log (y : ℝ) :=
        Real.log_le_log (by exact_mod_cast hm_pos) (by exact_mod_cast hm_le)
      have h3 : (m.factorization pr : ℝ) < 4 * C1 * (Real.log T) ^ (2 * E) := by linarith
      have h4 : m.factorization pr ≤ ⌊4 * C1 * (Real.log T) ^ (2 * E)⌋₊ := Nat.le_floor h3.le
      dsimp only [L]; omega
    -- Product formula for any m ∈ composedOf (extFin f q)
    have hdecomp : ∀ m ∈ Erdos675.composedOf (Set.range (extFin f q)),
        m = (∏ j : Fin r, (f j) ^ (m.factorization (f j))) * q ^ (m.factorization q) := by
      intro m hm
      have h1 := composedOf_eq_prod_range hext_inj hm
      rw [Fin.prod_univ_castSucc] at h1
      have hcast : ∀ j : Fin r, extFin f q j.castSucc = f j := by
        intro j; simp [extFin]
      have hlast : extFin f q (Fin.last r) = q := by simp [extFin]
      simpa [hcast, hlast] using h1
    -- Split into Case B (q ∣ x) and Case A (q ∣ y)
    let eu : Fin r → Fin L := fun j =>
      ⟨x.factorization (f j), hexp_lt_L (hf_pr j) hx_mem.1 hxy.le⟩
    let ev : Fin r → Fin L := fun j =>
      ⟨y.factorization (f j), hexp_lt_L (hf_pr j) hy_mem.1 le_rfl⟩
    rcases hq_dvd_or with hqx | hqy
    · -- Case B: q ∣ x, so ¬(q ∣ y) by coprimality
      have hnqy : ¬ (q ∣ y) := fun hqy =>
        hq_pr.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hqx hqy)
      have hky0 : y.factorization q = 0 := Nat.factorization_eq_zero_of_not_dvd hnqy
      have hkx_pos : 1 ≤ x.factorization q :=
        Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp
          (by rw [Nat.support_factorization]; exact Nat.mem_primeFactors.mpr ⟨hq_pr, hqx, hx_mem.1.ne'⟩))
      have hkx_lt : x.factorization q < L := hexp_lt_L hq_pr hx_mem.1 hxy.le
      let idx : Idx := (eu, ev, ⟨x.factorization q, hkx_lt⟩)
      have hx_eq : x = valOf idx.1 * q ^ idx.2.2.val := hdecomp x hx_mem
      have hy_eq : y = valOf idx.2.1 := by
        have := hdecomp y hy_mem; rw [hky0, pow_zero, mul_one] at this; exact this
      apply Finset.mem_union_right
      refine Finset.mem_biUnion.mpr ⟨idx, Finset.mem_univ idx, ?_⟩
      rw [Finset.mem_filter]
      refine ⟨hq_good, hkx_pos, ?_, ?_⟩
      · rwa [← hx_eq, ← hy_eq]
      · rwa [← hx_eq, ← hy_eq]
    · -- Case A: q ∣ y, so ¬(q ∣ x) by coprimality
      have hnqx : ¬ (q ∣ x) := fun hqx =>
        hq_pr.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hqx hqy)
      have hkx0 : x.factorization q = 0 := Nat.factorization_eq_zero_of_not_dvd hnqx
      have hky_pos : 1 ≤ y.factorization q :=
        Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp
          (by rw [Nat.support_factorization]; exact Nat.mem_primeFactors.mpr ⟨hq_pr, hqy, hy_mem.1.ne'⟩))
      have hky_lt : y.factorization q < L := hexp_lt_L hq_pr hy_mem.1 le_rfl
      let idx : Idx := (eu, ev, ⟨y.factorization q, hky_lt⟩)
      have hx_eq : x = valOf idx.1 := by
        have := hdecomp x hx_mem; rw [hkx0, pow_zero, mul_one] at this; exact this
      have hy_eq : y = valOf idx.2.1 * q ^ idx.2.2.val := hdecomp y hy_mem
      apply Finset.mem_union_left
      refine Finset.mem_biUnion.mpr ⟨idx, Finset.mem_univ idx, ?_⟩
      rw [Finset.mem_filter]
      refine ⟨hq_good, hky_pos, ?_, ?_⟩
      · rwa [← hx_eq, ← hy_eq]
      · rwa [← hx_eq, ← hy_eq]
  -- Bound each FiberA and FiberB cardinality by 2 * T^(1 - ε)
  have hT1e_ge1 : (1 : ℝ) ≤ T ^ (1 - ε) := Real.one_le_rpow (by linarith) (by linarith)
  have hFiberA_card : ∀ idx : Idx, ((FiberA idx).card : ℝ) ≤ 2 * T ^ (1 - ε) := by
    intro idx
    have h := card_le_of_pair_gap_lt (S := FiberA idx) (D := T ^ (1 - ε)) (by positivity)
      (fun q1 hq1 q2 hq2 hq12 => by
        rw [Finset.mem_filter] at hq1 hq2
        have hq1_Ioc := Finset.mem_Ioc.mp (Finset.mem_filter.mp hq1.1).1
        have hq1_pr := (Finset.mem_filter.mp hq1.1).2
        exact fiber_gap_lt_caseA hε0 hε1 (hvalOf_pos idx.1) (hvalOf_pos idx.2.1)
          hq1.2.1 hq1_pr.pos hq12 (by dsimp only [T]; exact_mod_cast hq1_Ioc.2) hq1.2.2.1 hq2.2.2.2)
    linarith
  have hFiberB_card : ∀ idx : Idx, ((FiberB idx).card : ℝ) ≤ 2 * T ^ (1 - ε) := by
    intro idx
    have h := card_le_of_pair_gap_lt (S := FiberB idx) (D := T ^ (1 - ε)) (by positivity)
      (fun q1 hq1 q2 hq2 hq12 => by
        rw [Finset.mem_filter] at hq1 hq2
        have hq1_Ioc := Finset.mem_Ioc.mp (Finset.mem_filter.mp hq1.1).1
        have hq1_pr := (Finset.mem_filter.mp hq1.1).2
        exact fiber_gap_lt_caseB hε0 hε1 (hvalOf_pos idx.1)
          hq1.2.1 hq1_pr.pos hq12 (by dsimp only [T]; exact_mod_cast hq1_Ioc.2) hq1.2.2.2 hq2.2.2.1)
    linarith
  -- Sum over all idx ∈ Idx
  have hIdx_card : (Finset.univ : Finset Idx).card = L ^ (2 * r + 1) := by
    simp only [Finset.card_univ, Idx, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
    ring
  have hBad_card : (Bad.card : ℝ) ≤ 4 * (L : ℝ) ^ (2 * r + 1) * T ^ (1 - ε) := by
    have h1 : Bad.card ≤ (Finset.univ.biUnion FiberA).card + (Finset.univ.biUnion FiberB).card :=
      (Finset.card_le_card hBad_sub).trans (Finset.card_union_le _ _)
    have h2 : (Finset.univ.biUnion FiberA).card ≤ ∑ idx : Idx, (FiberA idx).card :=
      Finset.card_biUnion_le
    have h3 : (Finset.univ.biUnion FiberB).card ≤ ∑ idx : Idx, (FiberB idx).card :=
      Finset.card_biUnion_le
    have h1r : (Bad.card : ℝ) ≤ (∑ idx : Idx, ((FiberA idx).card : ℝ)) +
        (∑ idx : Idx, ((FiberB idx).card : ℝ)) := by
      exact_mod_cast h1.trans (Nat.add_le_add h2 h3)
    have hA_sum : ∑ idx : Idx, ((FiberA idx).card : ℝ) ≤
        ((Finset.univ : Finset Idx).card : ℝ) * (2 * T ^ (1 - ε)) := by
      calc ∑ idx : Idx, ((FiberA idx).card : ℝ)
          ≤ ∑ _idx : Idx, (2 * T ^ (1 - ε)) := Finset.sum_le_sum (fun i _ => hFiberA_card i)
        _ = ((Finset.univ : Finset Idx).card : ℝ) * (2 * T ^ (1 - ε)) := by simp
    have hB_sum : ∑ idx : Idx, ((FiberB idx).card : ℝ) ≤
        ((Finset.univ : Finset Idx).card : ℝ) * (2 * T ^ (1 - ε)) := by
      calc ∑ idx : Idx, ((FiberB idx).card : ℝ)
          ≤ ∑ _idx : Idx, (2 * T ^ (1 - ε)) := Finset.sum_le_sum (fun i _ => hFiberB_card i)
        _ = ((Finset.univ : Finset Idx).card : ℝ) * (2 * T ^ (1 - ε)) := by simp
    rw [hIdx_card] at hA_sum hB_sum
    push_cast at hA_sum hB_sum
    linarith
  -- Compare Bad.card < GoodRange.card
  have hBad_lt : (Bad.card : ℝ) < (GoodRange.card : ℝ) := by
    have hL_pow : (L : ℝ) ^ (2 * r + 1) ≤
        C2 ^ (2 * r + 1) * (Real.log T) ^ (2 * E * (2 * r + 1)) := by
      calc (L : ℝ) ^ (2 * r + 1)
          ≤ (C2 * (Real.log T) ^ (2 * E)) ^ (2 * r + 1) :=
            pow_le_pow_left₀ (Nat.cast_nonneg L) hL_le _
        _ = C2 ^ (2 * r + 1) * (Real.log T) ^ (2 * E * (2 * r + 1)) := by
            rw [mul_pow, ← pow_mul]
    have hstep1 : (Bad.card : ℝ) * (8 * Real.log T) ≤
        32 * C2 ^ (2 * r + 1) * (Real.log T) ^ Kexp * T ^ (1 - ε) := by
      have h1 : (Bad.card : ℝ) * (8 * Real.log T) ≤
          4 * (L : ℝ) ^ (2 * r + 1) * T ^ (1 - ε) * (8 * Real.log T) :=
        mul_le_mul_of_nonneg_right hBad_card (by positivity)
      have h2 : 4 * (L : ℝ) ^ (2 * r + 1) * T ^ (1 - ε) * (8 * Real.log T) ≤
          4 * (C2 ^ (2 * r + 1) * (Real.log T) ^ (2 * E * (2 * r + 1))) *
            T ^ (1 - ε) * (8 * Real.log T) := by
        have hfac : 0 ≤ 4 * T ^ (1 - ε) * (8 * Real.log T) := by positivity
        nlinarith
      have hpow_succ : (Real.log T) ^ (2 * E * (2 * r + 1)) * Real.log T =
          (Real.log T) ^ Kexp := by
        dsimp only [Kexp]; rw [pow_succ]
      have h3 : 4 * (C2 ^ (2 * r + 1) * (Real.log T) ^ (2 * E * (2 * r + 1))) *
          T ^ (1 - ε) * (8 * Real.log T) =
          32 * C2 ^ (2 * r + 1) * (Real.log T) ^ Kexp * T ^ (1 - ε) := by
        rw [← hpow_succ]; ring
      linarith
    have hstep2 : 32 * C2 ^ (2 * r + 1) * (Real.log T) ^ Kexp < T ^ ε := by
      have h1 := hpow_bd T (by linarith)
      have h2 : 32 * C2 ^ (2 * r + 1) * (Real.log T) ^ Kexp ≤ A_big * T ^ (ε / 2) := by
        have hpos1 : 0 ≤ 32 * C2 ^ (2 * r + 1) := by positivity
        have hpos2 : 0 ≤ T ^ (ε / 2) := by positivity
        have hmul := mul_le_mul_of_nonneg_left h1 hpos1
        dsimp only [A_big]
        nlinarith
      have h3 : A_big < T ^ (ε / 2) := by
        have hposA : 0 < A_big + 1 := by linarith
        have hpow_lt : T_min2 ^ (ε / 2) < T ^ (ε / 2) :=
          Real.rpow_lt_rpow (by positivity) hT_gt_min2 (by positivity)
        have hcancel : T_min2 ^ (ε / 2) = A_big + 1 := by
          dsimp only [T_min2]
          rw [← Real.rpow_mul hposA.le]
          have : (2 / ε) * (ε / 2) = 1 := by field_simp [hε0.ne']
          rw [this, Real.rpow_one]
        linarith
      have h4 : A_big * T ^ (ε / 2) < T ^ (ε / 2) * T ^ (ε / 2) :=
        mul_lt_mul_of_pos_right h3 (Real.rpow_pos_of_pos hT_pos _)
      have h5 : T ^ (ε / 2) * T ^ (ε / 2) = T ^ ε := by
        rw [← Real.rpow_add hT_pos]; congr 1; ring
      linarith
    have hstep3 : (Bad.card : ℝ) * (8 * Real.log T) < T := by
      have hmul : 32 * C2 ^ (2 * r + 1) * (Real.log T) ^ Kexp * T ^ (1 - ε) <
          T ^ ε * T ^ (1 - ε) :=
        mul_lt_mul_of_pos_right hstep2 (Real.rpow_pos_of_pos hT_pos _)
      have hTeq : T ^ ε * T ^ (1 - ε) = T := by
        rw [← Real.rpow_add hT_pos]; simp
      linarith
    have hstep4 : (Bad.card : ℝ) < T / (8 * Real.log T) := by
      rw [lt_div_iff₀ (by positivity)]; exact hstep3
    exact lt_of_lt_of_le hstep4 hGoodRange_card
  -- Extract a good prime q ∈ GoodRange \ Bad
  have hBad_card_lt : Bad.card < GoodRange.card := by exact_mod_cast hBad_lt
  have hdiff_ne : (GoodRange \ Bad).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hsub : GoodRange ⊆ Bad := Finset.sdiff_eq_empty_iff_subset.mp hemp
    have := Finset.card_le_card hsub
    omega
  rcases hdiff_ne with ⟨q, hq_mem⟩
  rw [Finset.mem_sdiff] at hq_mem
  rcases hq_mem with ⟨hq_good, hq_not_bad⟩
  have hq_Ioc : M < q ∧ q ≤ Tnat := Finset.mem_Ioc.mp (Finset.mem_filter.mp hq_good).1
  have hq_pr : q.Prime := (Finset.mem_filter.mp hq_good).2
  have hq_gt : ∀ j : Fin r, f j < q := fun j =>
    lt_of_le_of_lt ((hf_le_P0 j).trans ((le_max_left P0 2).trans hM_ge)) hq_Ioc.1
  refine ⟨q, hq_gt, ?_, ?_, ?_⟩
  · intro j; dsimp only [extFin]; split_ifs with h
    · exact hf_pr ⟨j.val, h⟩
    · exact hq_pr
  · intro j1 j2 hlt
    dsimp only [extFin]
    split_ifs with h1 h2
    · exact hf_mono (show (⟨j1.val, h1⟩ : Fin r) < ⟨j2.val, h2⟩ from hlt)
    · exact hq_gt ⟨j1.val, h1⟩
    · exfalso; change j1.val < j2.val at hlt; omega
    · exfalso; change j1.val < j2.val at hlt; omega
  · intro x y hx hy hcop hxy
    by_contra hlt
    push Not at hlt
    apply hq_not_bad
    exact Finset.mem_filter.mpr ⟨hq_good, x, y, hx, hy, hcop, hxy, hlt⟩

private lemma coprime_reduction {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) {P : Set ℕ}
    (hcop : ∀ x y : ℕ, x ∈ Erdos675.composedOf P → y ∈ Erdos675.composedOf P →
      Nat.Coprime x y → x < y → (x : ℝ) ^ (1 - ε) ≤ (y : ℝ) - (x : ℝ)) :
    ∀ x y : ℕ, x ∈ Erdos675.composedOf P → y ∈ Erdos675.composedOf P →
      x < y → (x : ℝ) ^ (1 - ε) ≤ (y : ℝ) - (x : ℝ) := by
  intro x y hx hy hxy
  set g := Nat.gcd x y
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left y hx.1
  have hg_dvd_x : g ∣ x := Nat.gcd_dvd_left x y
  have hg_dvd_y : g ∣ y := Nat.gcd_dvd_right x y
  set x' := x / g
  set y' := y / g
  have hx_eq : g * x' = x := Nat.mul_div_cancel' hg_dvd_x
  have hy_eq : g * y' = y := Nat.mul_div_cancel' hg_dvd_y
  have hx'_pos : 0 < x' := Nat.div_pos (Nat.le_of_dvd hx.1 hg_dvd_x) hg_pos
  have hy'_pos : 0 < y' := Nat.div_pos (Nat.le_of_dvd hy.1 hg_dvd_y) hg_pos
  have hx'_mem : x' ∈ Erdos675.composedOf P :=
    composedOf_of_dvd hx'_pos ⟨g, by rw [mul_comm]; exact hx_eq.symm⟩ hx
  have hy'_mem : y' ∈ Erdos675.composedOf P :=
    composedOf_of_dvd hy'_pos ⟨g, by rw [mul_comm]; exact hy_eq.symm⟩ hy
  have hcop' : Nat.Coprime x' y' := Nat.coprime_div_gcd_div_gcd hg_pos
  have hxy' : x' < y' := by
    by_contra hle; push Not at hle
    have : g * y' ≤ g * x' := Nat.mul_le_mul_left g hle
    omega
  have hbd := hcop x' y' hx'_mem hy'_mem hcop' hxy'
  have hg_ge1 : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg_pos
  have hg_rpow : (g : ℝ) ^ (1 - ε) ≤ (g : ℝ) := by
    calc (g : ℝ) ^ (1 - ε) ≤ (g : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hg_ge1 (by linarith)
      _ = (g : ℝ) := Real.rpow_one _
  have hx_r : (x : ℝ) = (g : ℝ) * (x' : ℝ) := by exact_mod_cast hx_eq.symm
  have hy_r : (y : ℝ) = (g : ℝ) * (y' : ℝ) := by exact_mod_cast hy_eq.symm
  rw [hx_r, hy_r, Real.mul_rpow (Nat.cast_nonneg g) (Nat.cast_nonneg x')]
  have h1 : (g : ℝ) ^ (1 - ε) * (x' : ℝ) ^ (1 - ε) ≤ (g : ℝ) * (x' : ℝ) ^ (1 - ε) :=
    mul_le_mul_of_nonneg_right hg_rpow (by positivity)
  have h2 : (g : ℝ) * (x' : ℝ) ^ (1 - ε) ≤ (g : ℝ) * ((y' : ℝ) - (x' : ℝ)) :=
    mul_le_mul_of_nonneg_left hbd (Nat.cast_nonneg g)
  linarith

/-- **Tijdeman's Theorem 7 (1973)** (`FormalConjectures/ErdosProblems/240.lean`, verbatim):
For every `ε > 0`, there exists an infinite set of primes `P` such that
`(a_i)^(1 - ε) = O(a_{i+1} - a_i)`. -/
theorem erdos_240.variants.tijdeman_epsilon (ε : ℝ) (hε : 0 < ε) :
    ∃ P : Set ℕ, P.Infinite ∧ P ⊆ {p : ℕ | p.Prime} ∧
      (fun i ↦ (a P i : ℝ) ^ (1 - ε)) =O[atTop] (fun i ↦ ((a P (i + 1) - a P i : ℕ) : ℝ)) := by
  classical
  by_cases hε1 : 1 ≤ ε
  · -- Trivial case ε ≥ 1: take P = all primes
    refine ⟨{p : ℕ | p.Prime}, Nat.infinite_setOfPred_prime, Set.Subset.rfl, ?_⟩
    apply Asymptotics.IsBigO.of_bound 1
    filter_upwards with i
    have hne : ({p : ℕ | p.Prime} : Set ℕ).Nonempty := ⟨2, Nat.prime_two⟩
    have hx : 1 ≤ a {p : ℕ | p.Prime} i := (a_mem_composedOf hne Set.Subset.rfl i).1
    have hxy : a {p : ℕ | p.Prime} i < a {p : ℕ | p.Prime} (i + 1) :=
      a_strictMono hne Set.Subset.rfl (Nat.lt_succ_self i)
    have h1 : (a {p : ℕ | p.Prime} i : ℝ) ^ (1 - ε) ≤ 1 := by
      calc (a {p : ℕ | p.Prime} i : ℝ) ^ (1 - ε)
          ≤ (a {p : ℕ | p.Prime} i : ℝ) ^ (0 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hx) (by linarith)
        _ = 1 := Real.rpow_zero _
    have h2 : (1 : ℝ) ≤ ((a {p : ℕ | p.Prime} (i + 1) - a {p : ℕ | p.Prime} i : ℕ) : ℝ) := by
      exact_mod_cast (show 1 ≤ a {p : ℕ | p.Prime} (i + 1) - a {p : ℕ | p.Prime} i by omega)
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Nat.cast_nonneg _), one_mul]
    exact h1.trans h2
  · -- Main case 0 < ε < 1: inductive construction via tijdeman_inductive_step
    push Not at hε1
    -- Base sequence: f_0 = ![2]
    have hbase : GoodSeq ε 1 (fun _ : Fin 1 => 2) := by
      refine ⟨fun _ => Nat.prime_two, fun i j h => by omega, ?_⟩
      intro x y hx hy hcop hxy
      have hpow2 : ∀ m ∈ Erdos675.composedOf (Set.range (fun _ : Fin 1 => 2)),
          m = 2 ^ (m.factorization 2) := fun m hm => by
        simpa using composedOf_eq_prod_range (fun a b _ => Subsingleton.elim a b) hm
      have hx2 := hpow2 x hx
      have hy2 := hpow2 y hy
      have hx_eq1 : x = 1 := by
        by_contra hne1
        have hkx : 1 ≤ x.factorization 2 := by
          by_contra h0; have : x.factorization 2 = 0 := by omega
          rw [this, pow_zero] at hx2; exact hne1 hx2
        have hky : 1 ≤ y.factorization 2 := by
          by_contra h0; have : y.factorization 2 = 0 := by omega
          rw [this, pow_zero] at hy2; have := hx.1; omega
        have h2x : 2 ∣ x := by rw [hx2]; exact dvd_pow_self 2 (by omega)
        have h2y : 2 ∣ y := by rw [hy2]; exact dvd_pow_self 2 (by omega)
        exact Nat.prime_two.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd h2x h2y)
      subst hx_eq1
      have hy_ge2 : (2 : ℝ) ≤ (y : ℝ) := by exact_mod_cast (show 2 ≤ y by omega)
      simp only [Nat.cast_one, Real.one_rpow]; linarith
    -- Build nested sequence seq : (r : ℕ) → { f : Fin (r + 1) → ℕ // GoodSeq ε (r + 1) f }
    let step : ∀ (r : ℕ), { f : Fin (r + 1) → ℕ // GoodSeq ε (r + 1) f } →
        { f : Fin (r + 2) → ℕ // GoodSeq ε (r + 2) f } :=
      fun r s =>
        let hex := tijdeman_inductive_step hε hε1 (by omega) s.2
        ⟨extFin s.1 (Classical.choose hex), (Classical.choose_spec hex).2⟩
    let seq : (r : ℕ) → { f : Fin (r + 1) → ℕ // GoodSeq ε (r + 1) f } :=
      Nat.rec ⟨fun _ => 2, hbase⟩ step
    -- Coherence: (seq r).1 is a prefix of (seq (r + 1)).1
    have hseq_ext : ∀ r (j : Fin (r + 1)), (seq (r + 1)).1 ⟨j.val, by omega⟩ = (seq r).1 j := by
      intro r j
      change extFin (seq r).1 _ ⟨j.val, by omega⟩ = (seq r).1 j
      simp [extFin, j.isLt]
    have hseq_prefix : ∀ {r1 r2 : ℕ} (h : r1 ≤ r2) (j : Fin (r1 + 1)),
        (seq r2).1 ⟨j.val, by have := j.isLt; omega⟩ = (seq r1).1 j := by
      intro r1 r2 h
      induction r2 with
      | zero =>
        have hr1 : r1 = 0 := by omega
        subst hr1; intro j; rfl
      | succ k ih =>
        intro j
        by_cases hEq : r1 = k + 1
        · subst hEq; rfl
        · have hk : r1 ≤ k := by omega
          have hj : j.val < k + 1 := by have := j.isLt; omega
          exact (hseq_ext k ⟨j.val, hj⟩).trans (ih hk j)
    -- Define the infinite prime sequence pseq r := (seq r).1 ⟨r, ...⟩
    let pseq : ℕ → ℕ := fun r => (seq r).1 ⟨r, by omega⟩
    have hpseq_mono : StrictMono pseq := by
      refine strictMono_nat_of_lt_succ (fun r => ?_)
      have h1 : (seq r).1 ⟨r, by omega⟩ = (seq (r + 1)).1 ⟨r, by omega⟩ :=
        (hseq_ext r ⟨r, by omega⟩).symm
      rw [show pseq r = (seq r).1 ⟨r, by omega⟩ from rfl, h1]
      exact (seq (r + 1)).2.2.1 (show (⟨r, by omega⟩ : Fin (r + 2)) < ⟨r + 1, by omega⟩ by
        change r < r + 1; omega)
    let P : Set ℕ := Set.range pseq
    have hP_inf : P.Infinite := Set.infinite_range_of_injective hpseq_mono.injective
    have hP_pr : P ⊆ {p : ℕ | p.Prime} := by
      rintro q ⟨r, rfl⟩
      exact (seq r).2.1 ⟨r, by omega⟩
    have hP_ne : P.Nonempty := hP_inf.nonempty
    -- Every element of Set.range (seq r).1 is pseq j for j ≤ r
    have hrange_eq : ∀ r, Set.range (seq r).1 = pseq '' Set.Iic r := by
      intro r
      ext q
      constructor
      · rintro ⟨j, rfl⟩
        have hj : j.val ≤ r := by have := j.isLt; omega
        refine ⟨j.val, hj, ?_⟩
        dsimp only [pseq]
        exact (hseq_prefix hj ⟨j.val, by omega⟩).symm
      · rintro ⟨k, hk, rfl⟩
        rw [Set.mem_Iic] at hk
        refine ⟨⟨k, by omega⟩, ?_⟩
        exact hseq_prefix hk ⟨k, by omega⟩
    -- Coprime pairs in composedOf P satisfy the gap bound
    have hcop_P : ∀ x y : ℕ, x ∈ Erdos675.composedOf P → y ∈ Erdos675.composedOf P →
        Nat.Coprime x y → x < y → (x : ℝ) ^ (1 - ε) ≤ (y : ℝ) - (x : ℝ) := by
      intro x y hx hy hcop hxy
      -- Find R large enough to cover all prime factors of x and y
      let F : Finset ℕ := x.primeFactors ∪ y.primeFactors
      have hF_in_P : ∀ q ∈ F, ∃ k, pseq k = q := by
        intro q hq
        rw [Finset.mem_union] at hq
        rcases hq with hqx | hqy
        · exact hx.2 q (Nat.prime_of_mem_primeFactors hqx) (Nat.dvd_of_mem_primeFactors hqx)
        · exact hy.2 q (Nat.prime_of_mem_primeFactors hqy) (Nat.dvd_of_mem_primeFactors hqy)
      let R : ℕ := F.sup (fun q => if h : ∃ k, pseq k = q then Classical.choose h else 0)
      have hmem_R : ∀ {m : ℕ}, m ∈ Erdos675.composedOf P → m.primeFactors ⊆ F →
          m ∈ Erdos675.composedOf (Set.range (seq R).1) := by
        intro m hm hmF
        refine ⟨hm.1, fun q hq hqd => ?_⟩
        rw [hrange_eq R]
        have hqF : q ∈ F := hmF (Nat.mem_primeFactors.mpr ⟨hq, hqd, hm.1.ne'⟩)
        have hex := hF_in_P q hqF
        refine ⟨Classical.choose hex, ?_, Classical.choose_spec hex⟩
        have hle : (if h : ∃ k, pseq k = q then Classical.choose h else 0) ≤ R :=
          Finset.le_sup (f := fun q => if h : ∃ k, pseq k = q then Classical.choose h else 0) hqF
        simpa [dif_pos hex] using hle
      exact (seq R).2.2.2 x y
        (hmem_R hx Finset.subset_union_left)
        (hmem_R hy Finset.subset_union_right) hcop hxy
    have hall_P := coprime_reduction hε hε1 hcop_P
    refine ⟨P, hP_inf, hP_pr, ?_⟩
    apply Asymptotics.IsBigO.of_bound 1
    filter_upwards with i
    have hx := a_mem_composedOf hP_ne hP_pr i
    have hy := a_mem_composedOf hP_ne hP_pr (i + 1)
    have hxy := a_strictMono hP_ne hP_pr (Nat.lt_succ_self i)
    have hbd := hall_P (a P i) (a P (i + 1)) hx hy hxy
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Nat.cast_nonneg _), one_mul,
      Nat.cast_sub hxy.le]
    exact hbd

/-- **Main Theorem — Erdős Problem #240 / JSP-000211** (`FormalConjectures/ErdosProblems/240.lean`,
verbatim): There exists an infinite set of primes `P` such that the consecutive gaps
`a_{i+1} - a_i` among integers all of whose prime factors lie in `P` tend to infinity. -/
theorem erdos_240 :
    ∃ P : Set ℕ, P.Infinite ∧ P ⊆ {p : ℕ | p.Prime} ∧
      Tendsto (fun i ↦ a P (i + 1) - a P i) atTop atTop := by
  rcases erdos_240.variants.tijdeman_epsilon (1 / 2) (by norm_num) with
    ⟨P, hP_inf, hP_pr, hO⟩
  refine ⟨P, hP_inf, hP_pr, ?_⟩
  rcases hO.exists_pos with ⟨C, hC_pos, hev⟩
  rw [Asymptotics.isBigOWith_iff, Filter.eventually_atTop] at hev
  rcases hev with ⟨I0, hI0⟩
  rw [Filter.tendsto_atTop_atTop]
  intro M
  let N0 : ℕ := ⌈(C * (M : ℝ)) ^ 2⌉₊ + 1
  rcases (Filter.tendsto_atTop_atTop.mp (a_tendsto_atTop hP_inf.nonempty hP_pr)) N0 with ⟨I1, hI1⟩
  refine ⟨max I0 I1, fun i hi => ?_⟩
  have hi0 : I0 ≤ i := le_trans (le_max_left _ _) hi
  have hi1 : I1 ≤ i := le_trans (le_max_right _ _) hi
  have hbd := hI0 i hi0
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)] at hbd
  have hge : (C * (M : ℝ)) ^ 2 ≤ (a P i : ℝ) := by
    calc (C * (M : ℝ)) ^ 2 ≤ (⌈(C * (M : ℝ)) ^ 2⌉₊ : ℝ) := Nat.le_ceil _
      _ ≤ (N0 : ℝ) := by dsimp only [N0]; push_cast; linarith
      _ ≤ (a P i : ℝ) := by exact_mod_cast hI1 i hi1
  have hsqrt : C * (M : ℝ) ≤ Real.sqrt (a P i : ℝ) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ C * (M : ℝ))]
    exact Real.sqrt_le_sqrt hge
  have hM : (M : ℝ) ≤ ((a P (i + 1) - a P i : ℕ) : ℝ) := by
    have : C * (M : ℝ) ≤ C * ((a P (i + 1) - a P i : ℕ) : ℝ) := hsqrt.trans hbd
    exact le_of_mul_le_mul_left this hC_pos
  exact_mod_cast hM

end Erdos240
