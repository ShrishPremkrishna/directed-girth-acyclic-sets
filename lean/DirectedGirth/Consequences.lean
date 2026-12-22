import DirectedGirth.ConsequencesStatement
import DirectedGirth.Lower
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Two consequences of the lower bound
-/

namespace DirectedGirth

open Filter Finset Real

lemma tendsto_log_log : Tendsto (fun N : ℕ => log (log N)) atTop atTop :=
  tendsto_log_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

lemma sharp_aux {C c : ℝ} (hC : 0 < C) (hc0 : 0 < c) (hc : c < exp (-2 / C)) :
    ∃ N₀ : ℕ, 3 ≤ N₀ ∧ ∀ (V : Type) [Fintype V] (D : V → V → Prop) (g : ℕ), N₀ ≤ Fintype.card V →
      C * log (log (Fintype.card V)) ≤ g → GirthAtLeast D g →
      ∃ A : Finset V, IsAcyclic D A ∧ (Fintype.card V : ℝ) ^ c ≤ #A := by
  have hlc : log c < -2 / C := (log_lt_iff_lt_exp hc0).2 hc
  have hκ : 2 < C * -log c := by
    rw [lt_div_iff₀ hC] at hlc; linarith
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 ((tendsto_log_log.eventually_ge_atTop (4 / C)).and
    (tendsto_log_log.eventually_gt_atTop ((log 4 + -log c / 2) / (C * -log c / 2 - 1))))
  refine ⟨max N₁ 3, le_max_right _ _, fun V _ D g hN hgC hg => ?_⟩
  obtain ⟨h1, h2⟩ := hN₁ _ ((le_max_left _ _).trans hN)
  have hN3 : 3 ≤ Fintype.card V := (le_max_right _ _).trans hN
  set X := log (Fintype.card V : ℝ)
  set Y := log X
  have hNr : (3 : ℝ) ≤ Fintype.card V := by exact_mod_cast hN3
  have hX : 0 < X := log_pos (by linarith)
  rw [div_le_iff₀' hC] at h1
  have h4 : 4 ≤ g := by exact_mod_cast h1.trans hgC
  obtain ⟨A, hA, ε, hε, he, hlow, -⟩ := exactLowerTheorem g h4 V D hN3 hg
  refine ⟨A, hA, ?_⟩
  rw [he]
  refine rpow_le_rpow_of_exponent_le (by linarith) ?_
  by_contra hcon
  push Not at hcon
  have h5 : -log 4 ≤ (g / 2 : ℕ) * log ε + Y := by
    have := log_le_log (by norm_num) (log_four_thirds.trans hlow)
    rwa [log_mul (by positivity) hX.ne', log_pow, one_div, log_inv] at this
  have h6 : log ε < log c := log_lt_log hε hcon
  have h7 : C * Y / 2 - 1 / 2 ≤ ((g / 2 : ℕ) : ℝ) := by
    have e1 : g ≤ 2 * (g / 2) + 1 := by omega
    have e2 : (g : ℝ) ≤ 2 * ((g / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast e1
    linarith
  rw [div_lt_iff₀ (by linarith)] at h2
  have hlc0 : 0 < -log c := by
    have : 0 < 2 / C := by positivity
    have : -2 / C = -(2 / C) := by ring
    linarith
  have h8 : (C * Y / 2 - 1 / 2) * -log c ≤ ((g / 2 : ℕ) : ℝ) * -log c :=
    mul_le_mul_of_nonneg_right h7 hlc0.le
  have h9 : ((g / 2 : ℕ) : ℝ) * log ε ≤ ((g / 2 : ℕ) : ℝ) * log c :=
    mul_le_mul_of_nonneg_left h6.le (Nat.cast_nonneg _)
  nlinarith

theorem sharpPolynomialTheorem : SharpPolynomialTheorem := by
  intro C hC c hc
  set c' := max c (exp (-2 / C) / 2)
  have he := exp_pos (-2 / C)
  obtain ⟨N₀, h3, h⟩ := sharp_aux hC (c := c') (lt_max_of_lt_right (by linarith))
    (max_lt hc (by linarith))
  filter_upwards [eventually_ge_atTop N₀] with N hN D hD
  obtain ⟨A, hA, hs⟩ := h (Fin N) D _ (by simpa using hN) (by simpa using Nat.le_ceil _) hD
  rw [Fintype.card_fin] at hs
  exact ⟨A, hA, (rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ N))
    (le_max_left _ _)).trans hs⟩

/-- The set `S` splits into `k` acyclic sets. -/
def Splits {V : Type*} [DecidableEq V] (D : V → V → Prop) (S : Finset V) (k : ℕ) : Prop :=
  ∃ f : V → ℕ, (∀ v ∈ S, f v < k) ∧ ∀ j, IsAcyclic D (S.filter fun v => f v = j)

lemma splits_rest {V : Type*} [DecidableEq V] {D : V → V → Prop} (S : Finset V) {M q : ℝ}
    (hq : q ≤ 1) (h : ∀ R ⊆ S, M < #R → ∃ A ⊆ R, IsAcyclic D A ∧ q * #R ≤ #A) (k : ℕ) :
    ∃ R ⊆ S, (#R : ℝ) ≤ max M (#S * (1 - q) ^ k) ∧ Splits D (S \ R) k := by
  induction k with
  | zero => exact ⟨S, subset_rfl, by simp, fun _ => 0, by simp, fun j => by
      simpa using isAcyclic_empty⟩
  | succ k ih =>
    obtain ⟨R, hR, hle, f, hf, hac⟩ := ih
    by_cases hM : (#R : ℝ) ≤ M
    · exact ⟨R, hR, hM.trans (le_max_left _ _), f, fun v hv => (hf v hv).trans k.lt_succ_self, hac⟩
    push Not at hM
    obtain ⟨A, hA, hAc, hAq⟩ := h R hR hM
    refine ⟨R \ A, sdiff_subset.trans hR, ?_, fun v => if v ∈ A then k else f v, ?_, ?_⟩
    · refine le_max_of_le_right ?_
      have h1 : (#R : ℝ) ≤ #S * (1 - q) ^ k := (le_max_iff.1 hle).resolve_left (not_le.2 hM)
      rw [card_sdiff_of_subset hA, Nat.cast_sub (card_le_card hA), pow_succ, ← mul_assoc]
      have := mul_le_mul_of_nonneg_right h1 (sub_nonneg.2 hq)
      linarith
    · intro v hv
      by_cases hvA : v ∈ A
      · simp [hvA]
      · simp only [hvA, ite_false]
        refine (hf v ?_).trans k.lt_succ_self
        simp only [Finset.mem_sdiff, not_and, not_not] at hv ⊢
        exact ⟨hv.1, fun hvR => hvA (hv.2 hvR)⟩
    · intro j
      by_cases hj : j = k
      · refine hAc.mono fun v hv => ?_
        obtain ⟨hv1, hv2⟩ := mem_filter.1 hv
        by_contra hvA
        simp only [hvA, ite_false] at hv2
        simp only [Finset.mem_sdiff, not_and, not_not] at hv1
        have := hf v (Finset.mem_sdiff.2 ⟨hv1.1, fun hvR => hvA (hv1.2 hvR)⟩)
        omega
      · refine (hac j).mono fun v hv => ?_
        obtain ⟨hv1, hv2⟩ := mem_filter.1 hv
        by_cases hvA : v ∈ A
        · simp only [hvA, ite_true] at hv2; exact absurd hv2.symm hj
        · simp only [hvA, ite_false] at hv2
          simp only [Finset.mem_sdiff, not_and, not_not] at hv1
          exact mem_filter.2 ⟨Finset.mem_sdiff.2 ⟨hv1.1, fun hvR => hvA (hv1.2 hvR)⟩, hv2⟩

/-- Single vertices take care of a small rest. -/
lemma splits_all {V : Type*} [Fintype V] [DecidableEq V] {D : V → V → Prop} {R : Finset V} {k : ℕ}
    (h : Splits D (univ \ R) k) (h1 : ∀ v, IsAcyclic D {v}) : DichromaticAtMost D (k + #R) := by
  obtain ⟨f, hf, hac⟩ := h
  let F : V → ℕ := fun v => if hv : v ∈ R then k + R.equivFin ⟨v, hv⟩ else f v
  have hF : ∀ v, F v < k + #R := by
    intro v
    by_cases hv : v ∈ R
    · simp only [F, hv, dite_true]; have := (R.equivFin ⟨v, hv⟩).2; omega
    · simp only [F, hv, dite_false]; have := hf v (by simpa using hv); omega
  refine ⟨fun v => ⟨F v, hF v⟩, fun j => ?_⟩
  by_cases hj : (j : ℕ) < k
  · refine (hac j).mono fun v hv => ?_
    have hv := congrArg Fin.val (mem_filter.1 hv).2
    by_cases hvR : v ∈ R
    · simp only [F, hvR, dite_true] at hv; omega
    · simp only [F, hvR, dite_false] at hv
      exact mem_filter.2 ⟨by simpa using hvR, hv⟩
  · rcases (univ.filter fun v => (⟨F v, hF v⟩ : Fin (k + #R)) = j).eq_empty_or_nonempty with he | ⟨u, hu⟩
    · rw [he]; exact isAcyclic_empty
    · refine (h1 u).mono fun v hv => mem_singleton.2 ?_
      have key : ∀ w ∈ univ.filter fun v => (⟨F v, hF v⟩ : Fin (k + #R)) = j,
          ∃ hw : w ∈ R, k + (R.equivFin ⟨w, hw⟩ : ℕ) = j := by
        intro w hw
        have hw := congrArg Fin.val (mem_filter.1 hw).2
        by_cases hwR : w ∈ R
        · simp only [F, hwR, dite_true] at hw; exact ⟨hwR, hw⟩
        · simp only [F, hwR, dite_false] at hw
          have := hf w (by simpa using hwR); omega
      obtain ⟨hu1, hu2⟩ := key u hu
      obtain ⟨hv1, hv2⟩ := key v hv
      have : R.equivFin ⟨v, hv1⟩ = R.equivFin ⟨u, hu1⟩ := Fin.ext (by omega)
      exact congrArg Subtype.val (R.equivFin.injective this)

lemma GirthAtLeast.induce {V : Type*} {D : V → V → Prop} {g : ℕ} (h : GirthAtLeast D g)
    (R : Finset V) : GirthAtLeast (fun u v : R => D u v) g := fun k hk hkg x hx =>
  h k hk hkg (fun i => x i) ⟨Subtype.val_injective.comp hx.1, hx.2⟩

lemma IsAcyclic.map_val {V : Type*} {D : V → V → Prop} {R : Finset V} {A : Finset R}
    (h : IsAcyclic (fun u v : R => D u v) A) :
    IsAcyclic D (A.map (Function.Embedding.subtype _)) := by
  intro k hk x hx hc
  have hx' : ∀ i, ∃ a ∈ A, (a : V) = x i := fun i => by simpa using hx i
  choose y hy hyx using hx'
  refine h k hk y hy ⟨fun i j hij => hc.1 ?_, fun i => ?_⟩
  · rw [← hyx i, ← hyx j, hij]
  · change D (y i) (y (i + 1))
    rw [hyx, hyx]; exact hc.2 i

theorem dichromaticTheorem : DichromaticTheorem := by
  classical
  intro δ hδ
  set d := min (δ / 4) (1 / 4)
  have hd0 : 0 < d := lt_min (by positivity) (by norm_num)
  have hd1 : d ≤ 1 / 4 := min_le_right _ _
  have hdδ : 4 * d ≤ δ := by have : d ≤ δ / 4 := min_le_left _ _; linarith
  set C := 2 / d
  have hC : 0 < C := by positivity
  have hC2 : 2 ≤ C := by rw [le_div_iff₀ hd0]; linarith
  have hexp : 1 - 2 * d < exp (-2 / C) := by
    have h1 : -2 / C = -d := by simp only [C]; field_simp
    rw [h1]
    have := add_one_le_exp (-d)
    linarith
  obtain ⟨N₀, h3, h⟩ := sharp_aux hC (by linarith) hexp
  have hpow : Tendsto (fun N : ℕ => (N : ℝ) ^ (2 * d)) atTop atTop :=
    (tendsto_rpow_atTop (by positivity)).comp tendsto_natCast_atTop_atTop
  have hlog := tendsto_natCast_atTop_atTop (R := ℝ) |>.eventually
    ((isLittleO_log_rpow_atTop (show 0 < 2 * d by positivity)).def (show (0 : ℝ) < 1 / 2 by norm_num))
  refine ⟨C, hC, ?_⟩
  filter_upwards [eventually_ge_atTop 3, hpow.eventually_ge_atTop (N₀ : ℝ),
    hpow.eventually_ge_atTop 4, hlog, tendsto_log_log.eventually_ge_atTop 1] with
    N hN hN₀ hM4 hlogN hll D hD
  have hNr : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  have hX : 0 < log (N : ℝ) := log_pos (by linarith)
  set M := (N : ℝ) ^ (2 * d)
  have hM0 : 0 < M := by linarith
  rw [norm_eq_abs, norm_eq_abs, abs_of_pos hX, abs_of_pos hM0] at hlogN
  set q := (N : ℝ) ^ (-(2 * d))
  have hqM : q * M = 1 := by rw [← rpow_add hN0]; simp
  have hq0 : 0 < q := by positivity
  have hq1 : q ≤ 1 := by nlinarith
  set k := ⌈M * log N⌉₊
  have hg2 : 1 < ⌈C * log (log N)⌉₊ := by
    have := Nat.le_ceil (C * log (log N))
    exact_mod_cast (show (1 : ℝ) < 2 by norm_num).trans_le ((by nlinarith : 2 ≤ C * log (log N)).trans this)
  obtain ⟨R, -, hR, hs⟩ := splits_rest (D := D) (univ : Finset (Fin N)) (M := M) hq1 (by
    intro R _ hMR
    have hRN : (#R : ℝ) ≤ N := by exact_mod_cast (card_le_univ R).trans (by simp)
    have hcard : Fintype.card R = #R := Fintype.card_coe R
    have hRN₀ : N₀ ≤ #R := by exact_mod_cast hN₀.trans hMR.le
    have hR3 : (3 : ℝ) ≤ #R := by exact_mod_cast h3.trans hRN₀
    obtain ⟨A, hA, hAs⟩ := h R (fun u v => D u v) _ (by rwa [hcard]) (by
      rw [hcard]
      refine le_trans (mul_le_mul_of_nonneg_left ?_ hC.le) (Nat.le_ceil _)
      exact log_le_log (log_pos (by linarith)) (log_le_log (by linarith) hRN)) (hD.induce R)
    refine ⟨A.map (Function.Embedding.subtype _), fun v hv => ?_, hA.map_val, ?_⟩
    · obtain ⟨a, -, rfl⟩ := mem_map.1 hv; exact a.2
    · rw [card_map]
      rw [hcard] at hAs
      refine le_trans ?_ hAs
      have h1 : q ≤ (#R : ℝ) ^ (-(2 * d)) :=
        rpow_le_rpow_of_nonpos (by linarith) hRN (by linarith)
      calc q * #R ≤ (#R : ℝ) ^ (-(2 * d)) * #R := mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = _ := by
          rw [sub_eq_neg_add, rpow_add (by linarith), rpow_one]) k
  have hRM : (#R : ℝ) ≤ M := by
    refine hR.trans (max_le le_rfl ?_)
    rw [card_univ, Fintype.card_fin]
    have h1 : (1 - q) ^ k ≤ exp (-log N) := by
      calc (1 - q) ^ k ≤ exp (-q) ^ k :=
            pow_le_pow_left₀ (by linarith) (by linarith [add_one_le_exp (-q)]) _
        _ = exp (k * -q) := (exp_natCast_mul _ _).symm
        _ ≤ _ := by
          rw [exp_le_exp]
          have := mul_le_mul_of_nonneg_left (Nat.le_ceil (M * log N)) hq0.le
          rw [← mul_assoc, hqM, one_mul] at this
          linarith
    calc (N : ℝ) * (1 - q) ^ k ≤ N * exp (-log N) := mul_le_mul_of_nonneg_left h1 hN0.le
      _ = 1 := by rw [exp_neg, exp_log hN0, mul_inv_cancel₀ hN0.ne']
      _ ≤ M := by linarith
  refine ⟨k + #R, ?_, splits_all hs fun v => hD.isAcyclic (by simpa using hg2)⟩
  have hk : (k : ℝ) ≤ M * log N + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  push_cast
  calc (k : ℝ) + #R ≤ M * M := by nlinarith
    _ = (N : ℝ) ^ (4 * d) := by rw [← rpow_add hN0]; ring_nf
    _ ≤ _ := rpow_le_rpow_of_exponent_le (by linarith) hdδ

end DirectedGirth
