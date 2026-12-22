import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Maps that meet every large set early

There are maps `f i : Fin T → R` such that the first times at which they enter a set `A` with at least
`b` elements add up to at most `T`, for all such `A` at once.
-/

namespace DirectedGirth

open Finset

variable {R : Type*} [Fintype R] [DecidableEq R]

/-- The time of the first entry into `A`, or `T + 1` when there is none. -/
def cost (A : Finset R) : (T : ℕ) → (Fin T → R) → ℕ
  | 0, _ => 1
  | T + 1, φ => if φ 0 ∈ A then 1 else 1 + cost A T fun j => φ j.succ

omit [Fintype R] in
lemma cost_spec (A : Finset R) (T : ℕ) (φ : Fin T → R) (h : cost A T φ ≤ T) :
    ∃ p : Fin T, cost A T φ = p + 1 ∧ φ p ∈ A := by
  induction T with
  | zero => simp [cost] at h
  | succ T ih =>
    by_cases h0 : φ 0 ∈ A
    · exact ⟨0, by simp [cost, h0], h0⟩
    · simp only [cost, h0, ite_false] at h ⊢
      obtain ⟨p, hp, hA⟩ := ih (fun j => φ j.succ) (by omega)
      exact ⟨p.succ, by rw [hp]; simp; omega, hA⟩

lemma sum_cost (A : Finset R) (hR : 0 < Fintype.card R) (T : ℕ) :
    ∑ φ : Fin T → R, (1 + (#A : ℝ) / Fintype.card R / 2) ^ cost A T φ ≤
      2 * (Fintype.card R : ℝ) ^ T := by
  set c : ℝ := ((Fintype.card R : ℕ) : ℝ)
  have hc : 0 < c := by simp only [c]; exact_mod_cast hR
  have hA : (#A : ℝ) ≤ c := by simp only [c]; exact_mod_cast card_le_univ A
  set p := (#A : ℝ) / c
  have hp1 : p ≤ 1 := div_le_one_of_le₀ hA hc.le
  have hp0 : 0 ≤ p := by positivity
  have hpc : (#A : ℝ) = p * c := by simp only [p]; field_simp
  induction T with
  | zero => simp [cost]; linarith
  | succ T ih =>
    have split : ∑ φ : Fin (T + 1) → R, (1 + p / 2) ^ cost A (T + 1) φ =
        ∑ v : R, ∑ ψ : Fin T → R, (1 + p / 2) ^ (if v ∈ A then 1 else 1 + cost A T ψ) := by
      rw [← Fintype.sum_prod_type']
      exact (Fintype.sum_equiv (Fin.consEquiv fun _ => R) _ _ fun q => by
        simp [cost, Fin.consEquiv]).symm
    rw [split, ← sum_filter_add_sum_filter_not univ (fun v => v ∈ A)]
    have e1 : ∑ v ∈ univ.filter (fun v => v ∈ A), ∑ ψ : Fin T → R,
        (1 + p / 2) ^ (if v ∈ A then 1 else 1 + cost A T ψ) = #A * (c ^ T * (1 + p / 2)) := by
      rw [sum_congr rfl (g := fun _ => c ^ T * (1 + p / 2)) fun v hv => ?_]
      · simp
      · simp only [(mem_filter.1 hv).2, ite_true, pow_one, sum_const, card_univ, nsmul_eq_mul]
        simp [c]
    have e2 : ∑ v ∈ univ.filter (fun v => v ∉ A), ∑ ψ : Fin T → R,
        (1 + p / 2) ^ (if v ∈ A then 1 else 1 + cost A T ψ) ≤
        (c - #A) * ((1 + p / 2) * (2 * c ^ T)) := by
      rw [sum_congr rfl (g := fun _ => (1 + p / 2) * ∑ ψ : Fin T → R, (1 + p / 2) ^ cost A T ψ)
        fun v hv => ?_]
      · rw [sum_const, nsmul_eq_mul]
        have : (#(univ.filter fun v => v ∉ A) : ℝ) = c - #A := by
          rw [show (univ.filter fun v => v ∉ A) = Aᶜ by ext; simp, card_compl,
            Nat.cast_sub (card_le_univ A)]
        rw [this]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ih (by positivity))
          (by linarith)
      · simp only [(mem_filter.1 hv).2, ite_false, pow_add, pow_one, mul_sum]
    rw [e1]
    refine (add_le_add_right e2 _).trans ?_
    rw [hpc, pow_succ]
    have hcT : 0 < c ^ T * c := by positivity
    nlinarith [mul_nonneg hcT.le (mul_nonneg hp0 hp0)]

theorem exists_hits {I : Type*} [Fintype I] [DecidableEq I] (T b : ℕ) (hb : 0 < b)
    (hR : 0 < Fintype.card R)
    (hnum : ((Fintype.card R).choose b : ℝ) * 2 ^ Fintype.card I <
      (1 + (b : ℝ) / Fintype.card R / 2) ^ T) :
    ∃ f : I → Fin T → R, ∀ A : Finset R, b ≤ #A → ∃ p : I → Fin T,
      (∀ i, f i (p i) ∈ A ∧ ∀ j < p i, f i j ∉ A) ∧ ∑ i, ((p i : ℕ) + 1) ≤ T := by
  set c : ℝ := ((Fintype.card R : ℕ) : ℝ)
  have hc : 0 < c := by simp only [c]; exact_mod_cast hR
  set z : ℝ := 1 + (b : ℝ) / c / 2
  have hz : 1 < z := by
    have : (0 : ℝ) < b := by exact_mod_cast hb
    have : 0 < (b : ℝ) / c / 2 := by positivity
    simp only [z]; linarith
  have hsum : ∑ f : I → Fin T → R, ∑ A ∈ powersetCard b univ, z ^ ∑ i, cost A T (f i) ≤
      (Fintype.card R).choose b * (2 * c ^ T) ^ Fintype.card I := by
    rw [sum_comm]
    have : ∀ A ∈ powersetCard b (univ : Finset R), ∑ f : I → Fin T → R, z ^ ∑ i, cost A T (f i) ≤
        (2 * c ^ T) ^ Fintype.card I := by
      intro A hA
      have h1 : ∑ f : I → Fin T → R, z ^ ∑ i, cost A T (f i) =
          (∑ φ : Fin T → R, z ^ cost A T φ) ^ Fintype.card I := by
        simp_rw [← prod_pow_eq_pow_sum]
        rw [← Fintype.piFinset_univ,
          ← prod_univ_sum (fun _ => univ) fun _ φ => z ^ cost A T φ, prod_const, card_univ]
      rw [h1]
      have h2 := sum_cost A hR T
      rw [(mem_powersetCard.1 hA).2] at h2
      exact pow_le_pow_left₀ (sum_nonneg fun _ _ => by positivity) h2 _
    refine (sum_le_card_nsmul _ _ _ this).trans (le_of_eq ?_)
    rw [card_powersetCard, card_univ, nsmul_eq_mul]
  obtain ⟨f, hf⟩ : ∃ f : I → Fin T → R, ∑ A ∈ powersetCard b univ, z ^ ∑ i, cost A T (f i) < z ^ T := by
    by_contra hcon
    push Not at hcon
    have h1 := card_nsmul_le_sum (univ : Finset (I → Fin T → R)) _ _ fun f _ => hcon f
    have h2 := h1.trans hsum
    have h3 : (#(univ : Finset (I → Fin T → R)) : ℝ) = (c ^ T) ^ Fintype.card I := by
      simp [c]
    rw [nsmul_eq_mul, h3, mul_pow] at h2
    have h4 : 0 < (c ^ T) ^ Fintype.card I := by positivity
    nlinarith
  refine ⟨f, fun A hA => ?_⟩
  obtain ⟨B, hBA, hB⟩ := exists_subset_card_eq hA
  have h1 : z ^ ∑ i, cost B T (f i) < z ^ T :=
    (single_le_sum (f := fun A => z ^ ∑ i, cost A T (f i)) (fun _ _ => by positivity)
      (mem_powersetCard.2 ⟨subset_univ B, hB⟩)).trans_lt hf
  have h2 : ∑ i, cost B T (f i) < T := (pow_lt_pow_iff_right₀ hz).1 h1
  have h3 : ∀ i, ∃ p : Fin T, (f i p ∈ A ∧ ∀ j < p, f i j ∉ A) ∧ (p : ℕ) + 1 ≤ cost B T (f i) := by
    intro i
    obtain ⟨p, hp, hpB⟩ := cost_spec B T (f i)
      ((single_le_sum (f := fun i => cost B T (f i)) (fun _ _ => Nat.zero_le _)
        (mem_univ i)).trans h2.le)
    obtain ⟨q, hq, hmin⟩ := exists_min_image (univ.filter fun j => f i j ∈ A) id
      ⟨p, by simpa using hBA hpB⟩
    simp only [mem_filter, mem_univ, true_and, id] at hq hmin
    have := hmin p (hBA hpB)
    refine ⟨q, ⟨hq, fun j hj hjA => absurd (hmin j hjA) (not_le.2 hj)⟩, ?_⟩
    rw [hp]; exact Nat.succ_le_succ this
  choose p hp hp' using h3
  exact ⟨p, hp, (sum_le_sum fun i _ => hp' i).trans h2.le⟩

end DirectedGirth
