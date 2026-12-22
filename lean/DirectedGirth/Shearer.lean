import Mathlib.Analysis.MeanInequalities

/-!
# Events that depend on few coordinates

If every coordinate matters for exactly `h` of the events, the probability of their intersection is at
most the product of the probabilities to the power `1 / h` (Shearer, Finner).
-/

namespace DirectedGirth

open Finset Real

lemma holder {V ι : Type*} [Fintype V] (s : Finset ι) (hs : s.Nonempty) (f : ι → V → ℝ)
    (hf : ∀ i v, 0 ≤ f i v) :
    ∑ v, ∏ i ∈ s, f i v ^ (#s : ℝ)⁻¹ ≤ ∏ i ∈ s, (∑ v, f i v) ^ (#s : ℝ)⁻¹ := by
  have hc : (0 : ℝ) < #s := by exact_mod_cast hs.card_pos
  have hF : ∀ i, 0 ≤ ∑ v, f i v := fun i => sum_nonneg fun v _ => hf i v
  by_cases h0 : ∃ i ∈ s, ∑ v, f i v = 0
  · obtain ⟨i, hi, h0⟩ := h0
    have h1 : ∀ v, f i v = 0 := fun v =>
      (sum_eq_zero_iff_of_nonneg fun v _ => hf i v).1 h0 v (mem_univ v)
    have : ∀ v, ∏ i ∈ s, f i v ^ (#s : ℝ)⁻¹ = 0 := fun v =>
      prod_eq_zero hi (by rw [h1, zero_rpow (by positivity)])
    simp only [this, sum_const_zero]
    exact prod_nonneg fun i _ => rpow_nonneg (hF i) _
  · push Not at h0
    have hpos : ∀ i ∈ s, 0 < ∑ v, f i v := fun i hi => (hF i).lt_of_ne (h0 i hi).symm
    have hP : 0 < ∏ i ∈ s, (∑ v, f i v) ^ (#s : ℝ)⁻¹ :=
      prod_pos fun i hi => rpow_pos_of_pos (hpos i hi) _
    have key : ∀ v, ∏ i ∈ s, f i v ^ (#s : ℝ)⁻¹ ≤ (∏ i ∈ s, (∑ v, f i v) ^ (#s : ℝ)⁻¹) *
        ∑ i ∈ s, (#s : ℝ)⁻¹ * (f i v / ∑ v, f i v) := by
      intro v
      have := geom_mean_le_arith_mean_weighted s (fun _ => (#s : ℝ)⁻¹)
        (fun i => f i v / ∑ v, f i v) (fun _ _ => by positivity)
        (by rw [sum_const, nsmul_eq_mul, mul_inv_cancel₀ hc.ne'])
        (fun i _ => div_nonneg (hf i v) (hF i))
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left this hP.le)
      rw [← prod_mul_distrib]
      refine prod_congr rfl fun i hi => ?_
      rw [← mul_rpow (hF i) (div_nonneg (hf i v) (hF i)), mul_div_cancel₀ _ (hpos i hi).ne']
    refine (sum_le_sum fun v _ => key v).trans (le_of_eq ?_)
    rw [← mul_sum, sum_comm]
    have : ∀ i ∈ s, ∑ v, (#s : ℝ)⁻¹ * (f i v / ∑ v, f i v) = (#s : ℝ)⁻¹ := by
      intro i hi
      rw [← mul_sum, ← sum_div, div_self (hpos i hi).ne', mul_one]
    rw [sum_congr rfl this, sum_const, nsmul_eq_mul, mul_inv_cancel₀ hc.ne', mul_one]

lemma shearer_fun {V ι : Type*} [Fintype V] [Nonempty V] [Fintype ι] [DecidableEq ι] {h : ℕ}
    (hh : 0 < h) (m : ℕ) (F : Fin m → Finset ι) (hF : ∀ j, #(F j) = h) (f : ι → (Fin m → V) → ℝ)
    (hf : ∀ i x, 0 ≤ f i x) (hdep : ∀ i x y, (∀ j, i ∈ F j → x j = y j) → f i x = f i y) :
    (∑ x, ∏ i, f i x ^ (h : ℝ)⁻¹) / (Fintype.card V : ℝ) ^ m ≤
      ∏ i, ((∑ x, f i x) / (Fintype.card V : ℝ) ^ m) ^ (h : ℝ)⁻¹ := by
  induction m with
  | zero => simp
  | succ m ih =>
    set c : ℝ := ((Fintype.card V : ℕ) : ℝ)
    have hc : 0 < c := by simp only [c]; exact_mod_cast Fintype.card_pos
    have split : ∀ u : (Fin (m + 1) → V) → ℝ, ∑ x, u x = ∑ y : Fin m → V, ∑ v, u (Fin.cons v y) := by
      intro u
      rw [sum_comm, ← Fintype.sum_prod_type']
      exact (Fintype.sum_equiv (Fin.consEquiv fun _ => V) _ _ fun p => rfl).symm
    let G : ι → (Fin m → V) → ℝ := fun i y => (∑ v, f i (Fin.cons v y)) / c
    have hG : ∀ i y, 0 ≤ G i y := fun i y => div_nonneg (sum_nonneg fun v _ => hf _ _) hc.le
    have inner : ∀ y : Fin m → V,
        ∑ v, ∏ i, f i (Fin.cons v y) ^ (h : ℝ)⁻¹ ≤ c * ∏ i, G i y ^ (h : ℝ)⁻¹ := by
      intro y
      have hout : ∀ i ∈ (F 0)ᶜ, ∀ v, f i (Fin.cons v y) = G i y := by
        intro i hi v
        have : ∀ w, f i (Fin.cons w y) = f i (Fin.cons v y) := by
          intro w
          refine hdep _ _ _ fun j hj => ?_
          refine Fin.cases (fun h0 => absurd h0 (mem_compl.1 hi)) (fun j _ => by simp) j hj
        simp only [G, this, sum_const, card_univ, nsmul_eq_mul]
        exact (mul_div_cancel_left₀ _ hc.ne').symm
      have hF0 : (F 0).Nonempty := card_pos.1 (by rw [hF]; exact hh)
      have hhol := holder (F 0) hF0 (fun i v => f i (Fin.cons v y)) fun i v => hf _ _
      rw [hF 0] at hhol
      have e1 : ∏ i ∈ F 0, (∑ v, f i (Fin.cons v y)) ^ (h : ℝ)⁻¹ =
          c * ∏ i ∈ F 0, G i y ^ (h : ℝ)⁻¹ := by
        have : ∀ i ∈ F 0, (∑ v, f i (Fin.cons v y)) ^ (h : ℝ)⁻¹ =
            c ^ (h : ℝ)⁻¹ * G i y ^ (h : ℝ)⁻¹ := by
          intro i _
          rw [← mul_rpow hc.le (hG i y)]
          simp only [G]; rw [mul_div_cancel₀ _ hc.ne']
        rw [prod_congr rfl this, prod_mul_distrib, prod_const, hF 0, ← rpow_natCast, ← rpow_mul hc.le,
          inv_mul_cancel₀ (by positivity), rpow_one]
      calc ∑ v, ∏ i, f i (Fin.cons v y) ^ (h : ℝ)⁻¹
          = (∑ v, ∏ i ∈ F 0, f i (Fin.cons v y) ^ (h : ℝ)⁻¹) * ∏ i ∈ (F 0)ᶜ, G i y ^ (h : ℝ)⁻¹ := by
            rw [sum_mul]
            refine sum_congr rfl fun v _ => ?_
            rw [← prod_mul_prod_compl (F 0)]
            congr 1
            exact prod_congr rfl fun i hi => by rw [hout i hi v]
        _ ≤ (c * ∏ i ∈ F 0, G i y ^ (h : ℝ)⁻¹) * ∏ i ∈ (F 0)ᶜ, G i y ^ (h : ℝ)⁻¹ := by
            rw [← e1]
            exact mul_le_mul_of_nonneg_right hhol (prod_nonneg fun i _ => rpow_nonneg (hG i y) _)
        _ = _ := by rw [mul_assoc, prod_mul_prod_compl]
    have IH := ih (fun j => F j.succ) (fun j => hF _) G hG (fun i x y hxy => by
      simp only [G]
      congr 1
      refine sum_congr rfl fun v _ => hdep _ _ _ fun j => ?_
      refine Fin.cases (fun _ => rfl) (fun j hj => by simpa using hxy j hj) j)
    have e2 : ∀ i, (∑ x, f i x) / c ^ (m + 1) = (∑ y, G i y) / c ^ m := by
      intro i
      simp only [G]
      rw [split, ← sum_div, div_div, pow_succ, mul_comm]
    simp_rw [e2]
    refine le_trans ?_ IH
    rw [split, pow_succ', ← div_div]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    rw [div_le_iff₀ hc, sum_mul]
    refine sum_le_sum fun y _ => (inner y).trans (le_of_eq (mul_comm _ _))

theorem shearer {W X ι : Type*} [Fintype W] [DecidableEq W] [Fintype X] [DecidableEq X] [Nonempty X]
    [Fintype ι] [DecidableEq ι]
    {h : ℕ} (hh : 0 < h) (F : W → Finset ι) (hF : ∀ w, #(F w) = h) (E : ι → Finset (W → X))
    (hdep : ∀ i x y, (∀ w, i ∈ F w → x w = y w) → (x ∈ E i ↔ y ∈ E i)) :
    (#{x : W → X | ∀ i, x ∈ E i} : ℝ) / (Fintype.card X : ℝ) ^ Fintype.card W ≤
      ∏ i, ((#(E i) : ℝ) / (Fintype.card X : ℝ) ^ Fintype.card W) ^ (h : ℝ)⁻¹ := by
  let e := Fintype.equivFin W
  let q : (Fin (Fintype.card W) → X) ≃ (W → X) := e.symm.arrowCongr (Equiv.refl X)
  have hq : ∀ x w, q x w = x (e w) := fun x w => rfl
  have hh' : (h : ℝ)⁻¹ ≠ 0 := by positivity
  have main := shearer_fun hh _ (fun j => F (e.symm j)) (fun j => hF _)
    (fun i x => if q x ∈ E i then (1 : ℝ) else 0) (fun i x => by positivity) (fun i x y hxy => by
      have := hdep i (q x) (q y) fun w hw => by rw [hq, hq]; exact hxy (e w) (by simpa using hw)
      simp only [this])
  have e1 : ∀ i, ∑ x, (if q x ∈ E i then (1 : ℝ) else 0) = #(E i) := by
    intro i
    rw [Fintype.sum_equiv q (fun x => if q x ∈ E i then (1 : ℝ) else 0)
      (fun x => if x ∈ E i then 1 else 0) fun x => rfl]
    simp
  have e2 : ∑ x, ∏ i, (if q x ∈ E i then (1 : ℝ) else 0) ^ (h : ℝ)⁻¹ =
      #{x : W → X | ∀ i, x ∈ E i} := by
    rw [Fintype.sum_equiv q (fun x => ∏ i, (if q x ∈ E i then (1 : ℝ) else 0) ^ (h : ℝ)⁻¹)
      (fun x => if ∀ i, x ∈ E i then 1 else 0) fun x => ?_]
    · simp
    · by_cases hx : ∀ i, q x ∈ E i
      · simp [hx]
      · rw [ite_eq_right hx]
        push Not at hx
        obtain ⟨i, hi⟩ := hx
        exact prod_eq_zero (mem_univ i) (by rw [ite_eq_right hi, zero_rpow hh'])
  simp only [e1, e2] at main
  exact main

end DirectedGirth
