import DirectedGirth.Parameters
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The two constructions
-/

namespace DirectedGirth

open Filter Finset Real

lemma GirthAtLeast.of_le {V : Type*} {D : V → V → Prop} {g g' : ℕ} (h : GirthAtLeast D g)
    (hg : g' ≤ g) : GirthAtLeast D g' := fun k hk hkg => h k hk (hkg.trans_le hg)

/-- The constructed digraph with acyclic sets of size at most `N ^ (1 / c)`. -/
lemma core' {g N : ℕ} (hg : 4 ≤ g) (hN : 0 < N) {c : ℝ} (hc : 1 ≤ c)
    (hL : 2048 * (g : ℝ) ^ 4 * log g ^ 2 * (100000 * c * g * log g ^ 2) ^ (g - 2) ≤ log N / c) :
    ∃ D : Fin N → Fin N → Prop, GirthAtLeast D g ∧
      ∀ A, IsAcyclic D A → (#A : ℝ) ≤ exp (log N / c) := by
  have hc0 : 0 < c := by linarith
  set n := ⌈exp (log N / c)⌉₊
  have hn1 : exp (log N / c) ≤ n := Nat.le_ceil _
  have hn : 0 < n := Nat.ceil_pos.2 (exp_pos _)
  have hlog : log N / c ≤ log n := (le_log_iff_exp_le (by exact_mod_cast hn)).2 hn1
  obtain ⟨D, hD, hA⟩ := core hg hN hn hc (by rwa [div_le_iff₀' hc0] at hlog) (hL.trans hlog)
  exact ⟨D, hD, fun A h => (Nat.lt_ceil.1 (hA A h)).le⟩

theorem fixedGirthTheorem : FixedGirthTheorem := by
  intro g hg
  obtain ⟨hl1, -, -⟩ := log_bounds hg
  have hgr : (4 : ℝ) ≤ g := by exact_mod_cast hg
  have hl2 : (1 : ℝ) ≤ log g ^ 2 := one_le_pow₀ hl1
  set B : ℝ := 100000 * g * log g ^ 2
  have hB : 1 ≤ B := by nlinarith
  set P : ℝ := 2048 * (g : ℝ) ^ 4 * log g ^ 2 * B ^ (g - 2)
  have hP : 1 ≤ P := by
    have h1 : (1 : ℝ) ≤ (g : ℝ) ^ 4 := one_le_pow₀ (by linarith)
    have h2 : (1 : ℝ) ≤ B ^ (g - 2) := one_le_pow₀ hB
    have h3 : (1 : ℝ) ≤ 2048 * (g : ℝ) ^ 4 * log g ^ 2 := by nlinarith
    exact one_le_mul_of_one_le_of_one_le h3 h2
  refine ⟨P, fun N hN => ?_⟩
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  set X := log (N : ℝ)
  have hX : 0 ≤ X := log_nonneg hN1
  have hg1 : (0 : ℝ) < (g : ℝ) - 1 := by linarith
  set p : ℝ := 1 / ((g : ℝ) - 1)
  have hp : 0 < p := by positivity
  have hsplit : 0 < X → X = X ^ p * X ^ (1 - p) := fun h => by
    rw [← rpow_add h, add_sub_cancel, rpow_one]
  by_cases hc : P ≤ X ^ p
  · have hXpos : 0 < X := by
      refine hX.lt_of_ne fun h => ?_
      rw [← h, zero_rpow hp.ne'] at hc
      linarith
    set c := X ^ p / P
    have hc1 : 1 ≤ c := (one_le_div (by linarith)).2 hc
    have hXc : X / c = P * X ^ (1 - p) := by
      have : X ^ p ≠ 0 := (rpow_pos_of_pos hXpos p).ne'
      have hP0 : P ≠ 0 := by linarith
      rw [div_eq_iff (by positivity)]
      calc X = X ^ p * X ^ (1 - p) := hsplit hXpos
        _ = _ := by simp only [c]; field_simp
    have hpow : c ^ (g - 1) * P ≤ X := by
      have h1 : (X ^ p) ^ (g - 1) = X := by
        rw [← rpow_natCast, ← rpow_mul hX, Nat.cast_sub (by omega), Nat.cast_one,
          one_div_mul_cancel hg1.ne', rpow_one]
      have h2 : P ≤ P ^ (g - 1) := le_self_pow₀ hP (by omega)
      simp only [c]
      rw [div_pow, h1, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      exact mul_le_mul_of_nonneg_left h2 hX
    obtain ⟨D, hD, hA⟩ := core' hg hN hc1 (by
      rw [le_div_iff₀ (by linarith)]
      refine le_trans (le_of_eq ?_) hpow
      have e : 100000 * c * g * log g ^ 2 = c * B := by simp only [B]; ring
      rw [e, mul_pow, show g - 1 = g - 2 + 1 by omega, pow_succ]
      simp only [P]; ring)
    exact ⟨D, hD, fun A h => (hA A h).trans (le_of_eq (by rw [hXc]))⟩
  · push Not at hc
    refine ⟨fun _ _ => False, fun k _ _ x h => h.2 0, fun A _ => ?_⟩
    have h1 : (#A : ℝ) ≤ N := by exact_mod_cast (card_le_univ A).trans (by simp)
    refine h1.trans ?_
    rw [← exp_log (show (0 : ℝ) < N by linarith), exp_le_exp]
    change X ≤ P * X ^ (1 - p)
    rcases hX.eq_or_lt with h | h
    · rw [← h]; positivity
    · calc X = X ^ p * X ^ (1 - p) := hsplit h
        _ ≤ _ := mul_le_mul_of_nonneg_right hc.le (by positivity)

theorem constructionTheorem : ConstructionTheorem := by
  have main : ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ᶠ N : ℕ in atTop, ∃ D : Fin N → Fin N → Prop,
      (∀ g : ℕ, (g : ℝ) ≤ (1 - ε) * (log (log N) / log (log (log N))) → GirthAtLeast D g) ∧
      ∀ A : Finset (Fin N), IsAcyclic D A → (A.card : ℝ) ≤ (N : ℝ) ^ ε := by
    intro ε hε hε1
    have hY : Tendsto (fun N : ℕ => log (log N)) atTop atTop :=
      tendsto_log_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    have hZ := tendsto_log_atTop.comp hY
    have hlo := fun r (hr : 0 < r) => (isLittleO_log_id_atTop.def hr : ∀ᶠ x : ℝ in atTop, _)
    set K := log (100000 * ε⁻¹)
    set K' := log 2048 + log ε⁻¹
    have hδ : 0 < (1 - ε) / 4 := by linarith
    filter_upwards [eventually_gt_atTop 0, hY.eventually_ge_atTop 1, hZ.eventually_ge_atTop 1,
      hZ.eventually (hlo (ε / 4) (by positivity)), hZ.eventually_ge_atTop (4 * K / ε),
      hY.eventually (hlo (ε / 24) (by positivity)), hY.eventually_ge_atTop (4 * K' / ε),
      hY.eventually (hlo ((1 - ε) / 4) hδ)] with N hN0 hY1 hZ1 h1 h2 h3 h4 h5
    simp only [Function.comp_apply, id, norm_eq_abs] at h1 h2 h3 h4 h5 hZ1
    set Y := log (log (N : ℝ))
    set Z := log Y
    have hY0 : 0 < Y := by linarith
    have hZ0 : 0 < Z := by linarith
    rw [abs_of_nonneg (log_nonneg hZ1), abs_of_pos hZ0] at h1
    rw [abs_of_pos hZ0, abs_of_pos hY0] at h3 h5
    have hlZ : 0 ≤ log Z := log_nonneg hZ1
    rw [div_le_iff₀ hε] at h2 h4
    have hN0r : (0 : ℝ) < N := by exact_mod_cast hN0
    have hX0 : 0 < log (N : ℝ) := by
      by_contra hcon
      have h0 : 0 ≤ log (N : ℝ) := log_nonneg (by exact_mod_cast hN0)
      have : log (N : ℝ) = 0 := le_antisymm (not_lt.1 hcon) h0
      simp only [Y, this, log_zero] at hY1
      linarith
    set r := (1 - ε) * (Y / Z)
    have hr4 : 4 ≤ r := by
      simp only [r]
      rw [← mul_div_assoc, le_div_iff₀ hZ0]; linarith
    set g := ⌊r⌋₊
    have hg : 4 ≤ g := Nat.le_floor hr4
    have hgr : (g : ℝ) ≤ r := Nat.floor_le (by linarith)
    have hg4 : (4 : ℝ) ≤ g := by exact_mod_cast hg
    have hrYZ : r ≤ Y / Z := mul_le_of_le_one_left (by positivity) (by linarith)
    have hgY : (g : ℝ) ≤ Y := (hgr.trans hrYZ).trans (div_le_self hY0.le hZ1)
    obtain ⟨hl1, -, -⟩ := log_bounds hg
    have hlZ' : log (g : ℝ) ≤ Z := log_le_log (by linarith) hgY
    have hinv : 1 ≤ ε⁻¹ := (one_le_inv₀ hε).2 hε1.le
    set B := 100000 * ε⁻¹ * Y * Z
    have hBpos : 0 < B := by positivity
    have hB1 : 1 ≤ B := by
      have := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hinv hY1) hZ1
      simp only [B]; nlinarith
    have hbase : 100000 * ε⁻¹ * g * log g ^ 2 ≤ B := by
      calc 100000 * ε⁻¹ * g * log g ^ 2 ≤ 100000 * ε⁻¹ * (Y / Z) * Z ^ 2 := by
            have : (g : ℝ) ≤ Y / Z := hgr.trans hrYZ
            gcongr
        _ = B := by simp only [B]; field_simp
    have hBlog : log B = K + Z + log Z := by
      simp only [B]
      rw [log_mul (by positivity) hZ0.ne', log_mul (by positivity) hY0.ne']
    have hpow : (100000 * ε⁻¹ * g * log g ^ 2) ^ (g - 2) ≤ exp (r * log B) := by
      calc (100000 * ε⁻¹ * g * log g ^ 2) ^ (g - 2) ≤ B ^ (g - 2) :=
            pow_le_pow_left₀ (by positivity) hbase _
        _ ≤ B ^ g := pow_le_pow_right₀ hB1 (by omega)
        _ = exp (g * log B) := by rw [exp_natCast_mul, exp_log hBpos]
        _ ≤ _ := exp_le_exp.2 (mul_le_mul_of_nonneg_right hgr (log_nonneg hB1))
    have hfront : 2048 * (g : ℝ) ^ 4 * log g ^ 2 ≤ exp (log 2048 + 4 * Z + 2 * log Z) := by
      have e1 : exp (log 2048 + 4 * Z + 2 * log Z) = 2048 * Y ^ 4 * Z ^ 2 := by
        rw [exp_add, exp_add, exp_log (by norm_num), show 4 * Z = ((4 : ℕ) : ℝ) * Z by norm_num,
          show 2 * log Z = ((2 : ℕ) : ℝ) * log Z by norm_num, exp_natCast_mul, exp_natCast_mul, exp_log hY0,
          exp_log hZ0]
      rw [e1]; gcongr
    have hrB : r * log B ≤ (1 - ε) * Y + ε / 2 * Y := by
      have h6 : log B ≤ Z * (1 + ε / 2) := by rw [hBlog]; linarith
      calc r * log B ≤ r * (Z * (1 + ε / 2)) := mul_le_mul_of_nonneg_left h6 (by linarith)
        _ = (1 - ε) * Y * (1 + ε / 2) := by simp only [r]; field_simp
        _ ≤ _ := by nlinarith [mul_pos (mul_pos hε hε) hY0]
    have hlZZ : log Z ≤ Z := (log_le_sub_one_of_pos hZ0).trans (by linarith)
    obtain ⟨D, hD, hA⟩ := core' hg hN0 hinv (by
      calc 2048 * (g : ℝ) ^ 4 * log g ^ 2 * (100000 * ε⁻¹ * g * log g ^ 2) ^ (g - 2)
          ≤ exp (log 2048 + 4 * Z + 2 * log Z) * exp (r * log B) :=
            mul_le_mul hfront hpow (by positivity) (exp_pos _).le
        _ = exp (log 2048 + 4 * Z + 2 * log Z + r * log B) := (exp_add _ _).symm
        _ ≤ exp (Y - log ε⁻¹) := exp_le_exp.2 (by linarith)
        _ = log N / ε⁻¹ := by rw [exp_sub, exp_log hX0, exp_log (by positivity)])
    refine ⟨D, fun g' hg' => hD.of_le (Nat.le_floor hg'), fun A h => (hA A h).trans (le_of_eq ?_)⟩
    rw [rpow_def_of_pos hN0r, div_inv_eq_mul]
  intro ε hε
  rcases lt_or_ge ε 1 with h | h
  · exact main ε hε h
  · have hY : Tendsto (fun N : ℕ => log (log N)) atTop atTop :=
      tendsto_log_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    filter_upwards [main (1 / 2) (by norm_num) (by norm_num), hY.eventually_ge_atTop 1,
      eventually_gt_atTop 0] with N ⟨D, hD, hA⟩ h1 h2
    refine ⟨D, fun g hg => hD g (hg.trans ?_), fun A hAc => (hA A hAc).trans ?_⟩
    · exact mul_le_mul_of_nonneg_right (by linarith)
        (div_nonneg (by linarith) (log_nonneg h1))
    · exact rpow_le_rpow_of_exponent_le (by exact_mod_cast h2) (by linarith)

end DirectedGirth
