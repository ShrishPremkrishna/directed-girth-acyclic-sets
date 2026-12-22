import DirectedGirth.Cycles
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Acyclic sets in a power of the directed cycle

A set of points of `(ZMod g) ^ ι` with more than `(g - 1) ^ |ι|` elements contains a directed cycle
whose steps add a nonzero vector of zeros and ones.
-/

namespace DirectedGirth

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {g : ℕ}

/-- Every coordinate stays or increases by one, and the points differ. -/
def Up (a b : ι → ZMod g) : Prop := a ≠ b ∧ ∀ i, b i = a i ∨ b i = a i + 1

/-- The identity minus the shift. -/
def step (u v : ZMod g) : ℚ := (if v = u then 1 else 0) - if v = u + 1 then 1 else 0

lemma step_factor [NeZero g] (u v : ZMod g) :
    step u v = ∑ c : {c : ZMod g // c ≠ 0},
      step u c * ((if v = c then 1 else 0) - if v = 0 then 1 else 0) := by
  have h0 : ∑ c : ZMod g, step u c = 0 := by simp [step]
  have hs : ∑ c : {c : ZMod g // c ≠ 0}, step u c = -step u 0 := by
    have := Fintype.sum_subtype_add_sum_subtype (fun c : ZMod g => c ≠ 0) (step u)
    have h1 : ∑ c : {c : ZMod g // ¬c ≠ 0}, step u c = step u 0 := by
      rw [Fintype.sum_eq_single (⟨0, by simp⟩ : {c : ZMod g // ¬c ≠ 0})]
      rintro ⟨c, hc⟩ hne
      exact absurd (Subtype.ext (not_not.1 hc)) hne
    linarith
  simp only [mul_sub, sum_sub_distrib, ← sum_mul, hs]
  by_cases hv : v = 0
  · subst hv
    have : ∀ c : {c : ZMod g // c ≠ 0}, (0 : ZMod g) ≠ c := fun c => c.2.symm
    simp [this, sub_eq_add_neg]
  · rw [Finset.sum_eq_single (⟨v, hv⟩ : {c : ZMod g // c ≠ 0})] <;> simp [hv]

theorem card_le_of_isAcyclic (hg : 2 ≤ g) (A : Finset (ι → ZMod g)) (hA : IsAcyclic Up A) :
    #A ≤ (g - 1) ^ Fintype.card ι := by
  classical
  have : NeZero g := ⟨by omega⟩
  have : Fact (1 < g) := ⟨by omega⟩
  by_contra hlt
  push Not at hlt
  let C := ι → {c : ZMod g // c ≠ 0}
  have hC : Fintype.card C = (g - 1) ^ Fintype.card ι := by
    simp [C, Fintype.card_subtype_compl, ZMod.card]
  let L : (A → ℚ) →ₗ[ℚ] (C → ℚ) :=
    { toFun := fun w c => ∑ a : A, w a * ∏ i, step (a.1 i) (c i)
      map_add' := by intro u v; ext c; simp [add_mul, sum_add_distrib]
      map_smul' := by intro r v; ext c; simp [mul_assoc, mul_sum] }
  have hker : LinearMap.ker L ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    simpa [Module.finrank_fintype_fun_eq_card, hC] using hlt
  obtain ⟨w, hw, hw0⟩ := (Submodule.ne_bot_iff _).1 hker
  have hw' : ∀ c : C, ∑ a : A, w a * ∏ i, step (a.1 i) (c i) = 0 := fun c =>
    congrFun (LinearMap.mem_ker.1 hw) c
  have hall : ∀ b : ι → ZMod g, ∑ a : A, w a * ∏ i, step (a.1 i) (b i) = 0 := by
    intro b
    have : ∀ a : A, ∏ i, step (a.1 i) (b i) = ∑ c : C, (∏ i, step (a.1 i) (c i)) *
        ∏ i, ((if b i = c i then (1 : ℚ) else 0) - if b i = 0 then 1 else 0) := by
      intro a
      simp_rw [step_factor (a.1 _) (b _), Finset.prod_univ_sum, Fintype.piFinset_univ,
        prod_mul_distrib]
      rfl
    simp_rw [this, mul_sum]
    rw [sum_comm]
    simp_rw [← mul_assoc, ← sum_mul, hw', zero_mul, sum_const_zero]
  obtain ⟨a₀, ha₀⟩ : ∃ a, w a ≠ 0 := by
    by_contra h; push Not at h; exact hw0 (funext h)
  let S : Finset (ι → ZMod g) := (univ.filter fun a : A => w a ≠ 0).image Subtype.val
  have hSA : S ⊆ A := by
    intro x hx
    obtain ⟨a, -, rfl⟩ := mem_image.1 hx
    exact a.2
  obtain ⟨m, hm, hmin⟩ := (hA.mono hSA).exists_source
    ⟨a₀, mem_image.2 ⟨a₀, by simpa using ha₀, rfl⟩⟩
  obtain ⟨m, hm', rfl⟩ := mem_image.1 hm
  have h := hall m.1
  rw [Finset.sum_eq_single m] at h
  · have h1 : ∏ i, step (m.1 i) (m.1 i) = 1 := prod_eq_one fun i _ => by simp [step]
    rw [h1, mul_one] at h
    exact (mem_filter.1 hm').2 h
  · intro a _ hne
    by_cases ha : w a = 0
    · simp [ha]
    · have hnot := hmin a.1 (mem_image.2 ⟨a, by simpa using ha, rfl⟩)
      have : ∃ i, m.1 i ≠ a.1 i ∧ m.1 i ≠ a.1 i + 1 := by
        by_contra hc
        push Not at hc
        refine hnot ⟨fun e => hne (Subtype.ext e), fun i => ?_⟩
        by_cases e : m.1 i = a.1 i
        · exact Or.inl e
        · exact Or.inr (hc i e)
      obtain ⟨i, h1, h2⟩ := this
      rw [prod_eq_zero (mem_univ i) (by simp [step, h1, h2]), mul_zero]
  · simp

end DirectedGirth
