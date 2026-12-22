import DirectedGirth.Product
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Choice of the parameters
-/

namespace DirectedGirth

open Finset Real

lemma exp_half_le {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : exp (x / 2) ≤ 1 + x := by
  have h2 := add_one_le_exp (-(x / 2))
  have h3 : exp (x / 2) * exp (-(x / 2)) = 1 := by rw [← exp_add]; simp
  have h4 := exp_pos (x / 2)
  nlinarith

lemma log_bounds {g : ℕ} (hg : 4 ≤ g) :
    1 ≤ log g ∧ 2 * log 2 ≤ log g ∧ log g ≤ g / 2 := by
  have hgr : (4 : ℝ) ≤ g := by exact_mod_cast hg
  have h1 : log 4 ≤ log g := log_le_log (by norm_num) hgr
  have h2 : log 4 = 2 * log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]; norm_num
  have h3 := log_two_gt_d9
  refine ⟨by linarith, by linarith, ?_⟩
  have h4 := log_le_sub_one_of_pos (show (0 : ℝ) < g / 4 by linarith)
  rw [log_div (by linarith) (by norm_num), h2] at h4
  have h5 := log_two_lt_d9
  linarith

lemma cylinder_cost {g s T ρ : ℕ} {l L : ℝ} (hgr : (4 : ℝ) ≤ g) (hl2 : 2 * log 2 ≤ l) (hl1 : 1 ≤ l)
    (hgl : exp l = g) (hsT : (s : ℝ) ≤ T) (hρ0 : (0 : ℝ) < ρ) (hT2 : (T : ℝ) ≤ 33 * ρ * l)
    (f3 : ρ * l ^ 2 ≤ L / 1024) :
    (2 : ℝ) ^ (2 * T + s) * (g : ℝ) ^ (2 * T) * exp (-(L / 2)) ≤ exp (-(ρ / (2 * g))) := by
  have hl0 : 0 < l := by linarith
  have hlog2 : 0 < log 2 := log_pos (by norm_num)
  have e1 : (2 : ℝ) ^ (2 * T + s) = exp ((2 * T + s) * log 2) := by
    rw [show (2 * (T : ℝ) + s) = ((2 * T + s : ℕ) : ℝ) by push_cast; ring, exp_natCast_mul,
      exp_log (by norm_num)]
  have e2 : (g : ℝ) ^ (2 * T) = exp (2 * T * l) := by
    rw [show 2 * (T : ℝ) = ((2 * T : ℕ) : ℝ) by push_cast; ring, exp_natCast_mul, hgl]
  rw [e1, e2, ← exp_add, ← exp_add, exp_le_exp]
  have f1 : (2 * (T : ℝ) + s) * log 2 ≤ 3 * T * (l / 2) :=
    mul_le_mul (by linarith) (by linarith) hlog2.le (by positivity)
  have f2 : (T : ℝ) * l ≤ 33 * ρ * l * l := mul_le_mul_of_nonneg_right hT2 hl0.le
  have f4 : (ρ : ℝ) / (2 * g) ≤ ρ * l ^ 2 := by
    rw [div_le_iff₀ (by positivity)]
    have : (1 : ℝ) ≤ l ^ 2 := one_le_pow₀ hl1
    nlinarith [mul_pos hρ0 (show (0 : ℝ) < l ^ 2 by positivity)]
  have f5 : 0 ≤ ρ * l ^ 2 := by positivity
  linarith

lemma code_size {g b ρ k : ℕ} {l : ℝ} (hgr : (4 : ℝ) ≤ g) (hlg : l ≤ g / 2) (hl0 : 0 < l)
    (hρ0 : (0 : ℝ) < ρ) (hb2 : (b : ℝ) ≤ 2 * (ρ / g ^ 4))
    (hKcard : (g : ℝ) ^ ρ * exp (-(4 * b * l)) ≤ k * (1 + ((g : ℝ) - 1) * ((g : ℝ) ^ 4)⁻¹) ^ ρ) :
    ((g : ℝ) - 1) ^ ρ ≤ k * exp (-(ρ / (2 * g))) := by
  set z : ℝ := ((g : ℝ) ^ 4)⁻¹
  have hz0 : 0 < z := by positivity
  set d := exp (-((ρ : ℝ) / (2 * g)))
  have e0 : ((g : ℝ) - 1) ^ ρ ≤ (g : ℝ) ^ ρ * exp (-(ρ / g)) := by
    have : (g : ℝ) - 1 ≤ g * exp (-(1 / g)) := by
      have := add_one_le_exp (-(1 / (g : ℝ)))
      calc (g : ℝ) - 1 = g * (-(1 / g) + 1) := by field_simp; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left this (by positivity)
    calc _ ≤ (g * exp (-(1 / g)) : ℝ) ^ ρ := pow_le_pow_left₀ (by linarith) this _
      _ = _ := by rw [mul_pow, ← exp_natCast_mul]; ring_nf
  have e1 : (1 + ((g : ℝ) - 1) * z) ^ ρ ≤ exp (ρ / g ^ 3) := by
    have : 1 + ((g : ℝ) - 1) * z ≤ exp (1 / g ^ 3) := by
      have h1 := add_one_le_exp (1 / (g : ℝ) ^ 3)
      have h2 : ((g : ℝ) - 1) * z ≤ 1 / g ^ 3 := by
        calc ((g : ℝ) - 1) * z ≤ g * z := mul_le_mul_of_nonneg_right (by linarith) hz0.le
          _ = _ := by simp only [z]; field_simp
      linarith
    calc _ ≤ (exp (1 / (g : ℝ) ^ 3)) ^ ρ := pow_le_pow_left₀ (by nlinarith) this _
      _ = _ := by rw [← exp_natCast_mul]; ring_nf
  have e2 : (g : ℝ) ^ ρ * exp (-(4 * b * l)) ≤ k * exp (ρ / g ^ 3) := by
    exact hKcard.trans (mul_le_mul_of_nonneg_left e1 (by positivity))
  have e3 : (ρ : ℝ) / g ^ 3 + ρ / (2 * g) + 4 * b * l ≤ ρ / g := by
    have h1 : 4 * b * l ≤ 4 * ρ / g ^ 3 := by
      calc 4 * b * l ≤ 4 * (2 * (ρ / g ^ 4)) * (g / 2) :=
            mul_le_mul (by linarith) hlg hl0.le (by positivity)
        _ = _ := by field_simp
    have h2 : 5 * (ρ : ℝ) / g ^ 3 ≤ ρ / (2 * g) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : (16 : ℝ) ≤ g ^ 2 := by nlinarith
      have h3 : (g : ℝ) ^ 3 = g ^ 2 * g := by ring
      rw [h3]
      nlinarith [mul_pos hρ0 (show (0 : ℝ) < g by linarith)]
    have h3 : (ρ : ℝ) / g = ρ / (2 * g) + ρ / (2 * g) := by field_simp; ring
    have h4 : 5 * (ρ : ℝ) / g ^ 3 = 4 * ρ / g ^ 3 + ρ / g ^ 3 := by ring
    linarith
  calc ((g : ℝ) - 1) ^ ρ ≤ (g : ℝ) ^ ρ * exp (-(ρ / g)) := e0
    _ ≤ (g : ℝ) ^ ρ * exp (-(4 * b * l) + -(ρ / g ^ 3) + -(ρ / (2 * g))) :=
        mul_le_mul_of_nonneg_left (exp_le_exp.2 (by linarith)) (by positivity)
    _ = (g : ℝ) ^ ρ * exp (-(4 * b * l)) * (exp (-(ρ / g ^ 3)) * d) := by
        rw [exp_add, exp_add]; ring
    _ ≤ k * exp (ρ / g ^ 3) * (exp (-(ρ / g ^ 3)) * d) :=
        mul_le_mul_of_nonneg_right e2 (by positivity)
    _ = k * (exp (ρ / g ^ 3) * exp (-(ρ / g ^ 3))) * d := by ring
    _ = k * d := by rw [← exp_add]; simp

lemma final_exponent {g m ρ : ℕ} {n l L : ℝ} (hgr : (4 : ℝ) ≤ g) (hl1 : 1 ≤ l) (hl0 : 0 < l)
    (hnr : 0 ≤ n) (hL0 : 0 < L) (hL : 2048 * ((g : ℝ) ^ 4 * l ^ 2) ≤ L) (hnL : exp L = n)
    (hm2 : (m : ℝ) ≤ 2 * exp (L / 2)) (hρ0 : (0 : ℝ) < ρ) (hρg : 64 * g ≤ (ρ : ℝ))
    (hρq : L / (1024 * l ^ 2) / 2 ≤ ρ) :
    (m : ℝ) * (ρ * l) + n * (log 2 - ρ / (2 * g)) ≤ -(n * L / (16384 * g * l ^ 2)) := by
  have f1 : 8 * g * l ≤ exp (L / 2) := by
    have h1 := add_one_le_exp (L / 2)
    have h2 : 16 * g * l ≤ L := by
      have a1 : (g : ℝ) ≤ g ^ 4 := le_self_pow₀ (by linarith) (by norm_num)
      have a2 : l ≤ l ^ 2 := le_self_pow₀ hl1 (by norm_num)
      have a3 : g * l ≤ (g : ℝ) ^ 4 * l ^ 2 := mul_le_mul a1 a2 hl0.le (by positivity)
      have a5 : 0 ≤ g * l := by positivity
      linarith
    linarith
  have f2 : exp (L / 2) * exp (L / 2) = n := by rw [← exp_add, add_halves, hnL]
  have f3 : (m : ℝ) * l ≤ n / (4 * g) := by
    rw [le_div_iff₀ (by positivity)]
    have : (m : ℝ) * (8 * g * l) ≤ 2 * exp (L / 2) * exp (L / 2) :=
      mul_le_mul hm2 f1 (by positivity) (by positivity)
    linarith
  have f4 : (m : ℝ) * (ρ * l) ≤ n * (ρ / (4 * g)) := by
    calc (m : ℝ) * (ρ * l) = m * l * ρ := by ring
      _ ≤ n / (4 * g) * ρ := mul_le_mul_of_nonneg_right f3 hρ0.le
      _ = _ := by ring
  have f5 : log 2 ≤ ρ / (8 * g) := by
    rw [le_div_iff₀ (by positivity)]
    have := log_two_lt_d9
    nlinarith
  have f6 : L / (16384 * g * l ^ 2) ≤ ρ / (8 * g) := by
    calc L / (16384 * g * l ^ 2) = L / (1024 * l ^ 2) / 2 / (8 * g) := by field_simp; norm_num
      _ ≤ _ := div_le_div_of_nonneg_right hρq (by positivity)
  have f7 : (ρ : ℝ) / (2 * g) = ρ / (4 * g) + ρ / (8 * g) + ρ / (8 * g) := by field_simp; ring
  calc (m : ℝ) * (ρ * l) + n * (log 2 - ρ / (2 * g))
      ≤ n * (ρ / (4 * g)) + n * (ρ / (8 * g) - ρ / (2 * g)) := by
        have := mul_le_mul_of_nonneg_left (sub_le_sub_right f5 (ρ / (2 * g))) (by linarith : (0 : ℝ) ≤ n)
        linarith
    _ = -(n * (ρ / (8 * g))) := by rw [f7]; ring
    _ ≤ -(n * (L / (16384 * g * l ^ 2))) :=
        neg_le_neg (mul_le_mul_of_nonneg_left f6 (by linarith))
    _ = _ := by ring

open Classical in
theorem tuple_bound {g s n : ℕ} [NeZero g] (hg : 4 ≤ g) (hs : 1 ≤ s) (hn : 0 < n)
    (hL : 2048 * (g : ℝ) ^ 4 * log g ^ 2 * s ≤ log n) :
    ∃ T, ∀ (I : Type) [Fintype I] [DecidableEq I], Fintype.card I = s →
      (#{y : Fin n → I → Fin T → ZMod g | IndexAcyclic FamArc y} : ℝ) ≤
        exp (-(n * log n / (16384 * g * log g ^ 2))) *
          (Fintype.card (I → Fin T → ZMod g) : ℝ) ^ n := by
  obtain ⟨hl1, hl2, hlg⟩ := log_bounds hg
  have hgr : (4 : ℝ) ≤ g := by exact_mod_cast hg
  have hsr : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hgl : exp (log g) = g := exp_log (by linarith)
  have hnL : exp (log n) = n := exp_log (by linarith)
  set l := log (g : ℝ)
  set L := log (n : ℝ)
  have hl0 : 0 < l := by linarith
  have hlog2 : 0 < log 2 := log_pos (by norm_num)
  have hg4 : (0 : ℝ) < (g : ℝ) ^ 4 := by positivity
  -- the length of the seed
  set q := L / (1024 * l ^ 2)
  have hq : 2 * ((g : ℝ) ^ 4 * s) ≤ q := by
    rw [le_div_iff₀ (by positivity)]; linarith
  have hg4s : 256 ≤ (g : ℝ) ^ 4 * s := by
    have : (4 : ℝ) ^ 4 ≤ (g : ℝ) ^ 4 := pow_le_pow_left₀ (by norm_num) hgr 4
    nlinarith
  have hq0 : 0 ≤ q := by linarith
  set ρ := ⌊q⌋₊
  have hρ1 : (ρ : ℝ) ≤ q := Nat.floor_le hq0
  have hρ2 : q < ρ + 1 := Nat.lt_floor_add_one q
  have hρs : (g : ℝ) ^ 4 * s ≤ ρ := by linarith
  have hρq : q / 2 ≤ ρ := by linarith
  have hρ0 : (0 : ℝ) < ρ := by linarith
  have hρg : 64 * g ≤ (ρ : ℝ) := by
    have h3 : (4 : ℝ) ^ 3 ≤ (g : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) hgr 3
    have : (g : ℝ) ^ 4 = g ^ 3 * g := by ring
    nlinarith
  have hqL : q * (1024 * l ^ 2) = L := by simp only [q]; field_simp
  have hqpos : 0 < q := by linarith
  have hL0 : 0 < L := by rw [← hqL]; positivity
  -- the distance of the code
  set b := ⌈(ρ : ℝ) / g ^ 4⌉₊
  have hb1 : (ρ : ℝ) / g ^ 4 ≤ b := Nat.le_ceil _
  have hsb' : (s : ℝ) ≤ ρ / g ^ 4 := by rw [le_div_iff₀ hg4]; linarith
  have hb2 : (b : ℝ) ≤ 2 * (ρ / g ^ 4) := by
    have := Nat.ceil_lt_add_one (show 0 ≤ (ρ : ℝ) / g ^ 4 by positivity)
    linarith
  have hsb : (s : ℝ) ≤ b := hsb'.trans hb1
  have hb0 : (0 : ℝ) < b := by linarith
  have hbρ : (b : ℝ) ≤ ρ := by
    refine hb2.trans ?_
    rw [← mul_div_assoc, div_le_iff₀ hg4]
    have : (4 : ℝ) ^ 4 ≤ (g : ℝ) ^ 4 := pow_le_pow_left₀ (by norm_num) hgr 4
    nlinarith
  -- the length of the words
  set T := ⌈32 * ρ * l⌉₊
  have hT1 : 32 * ρ * l ≤ T := Nat.le_ceil _
  have hρl : 1 ≤ ρ * l := by nlinarith
  have hT2 : (T : ℝ) ≤ 33 * ρ * l := by
    have := Nat.ceil_lt_add_one (show 0 ≤ 32 * ρ * l by positivity)
    linarith
  have hsT : (s : ℝ) ≤ T := by nlinarith
  set z : ℝ := ((g : ℝ) ^ 4)⁻¹
  have hz0 : 0 < z := by positivity
  have hz1 : z ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith [pow_le_pow_left₀ (by norm_num) hgr 4])
  have hzexp : ∀ m : ℕ, z ^ m = exp (-(4 * m * l)) := by
    intro m
    have : z = exp (-(4 * l)) := by
      rw [exp_neg, show 4 * l = ((4 : ℕ) : ℝ) * l by norm_num, exp_natCast_mul, hgl]
    rw [this, ← exp_natCast_mul]; ring_nf
  have hρz : ρ * z = ρ / g ^ 4 := rfl
  -- hitting maps exist
  have hhit : ((Fintype.card (Fin ρ)).choose b : ℝ) * 2 ^ s <
      (1 + (b : ℝ) / Fintype.card (Fin ρ) / 2) ^ T := by
    rw [Fintype.card_fin]
    have h1 := choose_mul_pow_le ρ b hz0.le
    have h2 : (1 + z) ^ ρ ≤ exp (ρ * z) := by
      rw [exp_natCast_mul]; exact pow_le_pow_left₀ (by positivity) (by linarith [add_one_le_exp z]) _
    have h3 : (ρ.choose b : ℝ) ≤ exp (b + 4 * b * l) := by
      have h4 : (ρ.choose b : ℝ) * exp (-(4 * b * l)) ≤ exp b := by
        rw [← hzexp]; exact h1.trans (h2.trans (exp_le_exp.2 (by rw [hρz]; exact hb1)))
      calc (ρ.choose b : ℝ) = ρ.choose b * exp (-(4 * b * l)) * exp (4 * b * l) := by
            rw [mul_assoc, ← exp_add]; simp
        _ ≤ exp b * exp (4 * b * l) := mul_le_mul_of_nonneg_right h4 (exp_pos _).le
        _ = _ := (exp_add _ _).symm
    have h5 : (2 : ℝ) ^ s = exp (s * log 2) := by
      rw [exp_natCast_mul, exp_log (by norm_num)]
    have hx1 : (b : ℝ) / ρ / 2 ≤ 1 := by
      have := div_le_one_of_le₀ hbρ hρ0.le
      linarith
    have h6 : exp (T * ((b : ℝ) / ρ / 2 / 2)) ≤ (1 + (b : ℝ) / ρ / 2) ^ T := by
      rw [exp_natCast_mul]
      exact pow_le_pow_left₀ (exp_pos _).le (exp_half_le (by positivity) hx1) _
    refine lt_of_lt_of_le ?_ h6
    rw [h5]
    refine (mul_le_mul_of_nonneg_right h3 (exp_pos _).le).trans_lt ?_
    rw [← exp_add, exp_lt_exp]
    have h7 : 8 * b * l ≤ T * ((b : ℝ) / ρ / 2 / 2) := by
      calc 8 * b * l = 32 * ρ * l * ((b : ℝ) / ρ / 2 / 2) := by field_simp; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hT1 (by positivity)
    have h8 : (s : ℝ) * log 2 ≤ b * l := mul_le_mul hsb (by linarith) hlog2.le hb0.le
    have h9 : (b : ℝ) ≤ b * l := le_mul_of_one_le_right hb0.le hl1
    have h10 : 0 < b * l := by positivity
    linarith
  have hb0' : 0 < b := by exact_mod_cast hb0
  have hρ0' : 0 < ρ := by exact_mod_cast hρ0
  obtain ⟨K, hK, hKcard⟩ := exists_code (ι := Fin ρ) (g := g) b hz0 hz1
  rw [Fintype.card_fin] at hKcard
  set d := exp (-(ρ / (2 * g)))
  set ζ := exp (-(L / 2))
  refine ⟨T, fun I _ _ hI => ?_⟩
  obtain ⟨f, hf⟩ := exists_hits (R := Fin ρ) (I := I) T b hb0' (by simpa using hρ0')
    (by rw [hI]; exact hhit)
  have hrob := robust_words (I := I) (g := g) (by omega) K hK f hf (ζ := ζ) (δ := 2 * d)
    (exp_pos _).le (by
      rw [hI]
      have k1 := cylinder_cost (T := T) hgr hl2 hl1 hgl hsT hρ0 hT2 (L := L) (by
        have : (ρ : ℝ) * l ^ 2 ≤ q * l ^ 2 := mul_le_mul_of_nonneg_right hρ1 (by positivity)
        linarith)
      have k2 : ((g : ℝ) - 1) ^ ρ ≤ #K * d :=
        code_size hgr hlg hl0 hρ0 hb2 (by rw [← hzexp]; exact hKcard)
      refine k2.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity)))
  set m := ⌈exp (L / 2)⌉₊
  have hm1 : exp (L / 2) ≤ m := Nat.le_ceil _
  have hm2 : (m : ℝ) ≤ 2 * exp (L / 2) := by
    have h1 := Nat.ceil_lt_add_one (exp_pos (L / 2)).le
    have h2 := one_le_exp (show 0 ≤ L / 2 by positivity)
    linarith
  have hcount := hrob.card_le (Nat.pow_pos (by omega)) (by positivity) n m (by
    calc (1 : ℝ) = exp (L / 2) * ζ := by rw [← exp_add]; simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hm1 (exp_pos _).le)
  refine hcount.trans ?_
  rw [mul_pow (2 * d), ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have e1 : (((g ^ ρ : ℕ) : ℝ)) ^ m = exp (m * (ρ * l)) := by
    rw [exp_natCast_mul, exp_natCast_mul, hgl]; push_cast; rfl
  have e2 : (2 * d) ^ n = exp (n * (log 2 - ρ / (2 * g))) := by
    rw [exp_natCast_mul, sub_eq_add_neg, exp_add, exp_log (by norm_num)]
  rw [e1, e2, ← exp_add, exp_le_exp]
  exact final_exponent hgr hl1 hl0 (by linarith) hL0
    (by
      have a4 : (g : ℝ) ^ 4 * l ^ 2 ≤ (g : ℝ) ^ 4 * l ^ 2 * s :=
        le_mul_of_one_le_right (by positivity) hsr
      linarith) hnL hm2 hρ0 hρg hρq

/-- Digraphs on `N ≤ n ^ c` vertices without cycles shorter than `g` and without acyclic sets of size
`n`, once `n` is large enough for `g` and `c`. -/
theorem core {g n N : ℕ} (hg : 4 ≤ g) (hN : 0 < N) (hn : 0 < n) {c : ℝ} (hc : 1 ≤ c)
    (hNn : log N ≤ c * log n)
    (hL : 2048 * (g : ℝ) ^ 4 * log g ^ 2 * (100000 * c * g * log g ^ 2) ^ (g - 2) ≤ log n) :
    ∃ D : Fin N → Fin N → Prop, GirthAtLeast D g ∧ ∀ A, IsAcyclic D A → #A < n := by
  obtain ⟨h, rfl⟩ : ∃ h, g = h + 2 := ⟨g - 2, by omega⟩
  obtain ⟨hl1, -, -⟩ := log_bounds hg
  have hgr : (4 : ℝ) ≤ ((h + 2 : ℕ) : ℝ) := by exact_mod_cast hg
  have hh2 : 2 ≤ h := by omega
  have hhr : (2 : ℝ) ≤ h := by exact_mod_cast hh2
  have hgh : ((h + 2 : ℕ) : ℝ) = h + 2 := by push_cast; ring
  set G : ℝ := ((h + 2 : ℕ) : ℝ)
  set l := log G
  have hl0 : 0 < l := by linarith
  have hl2 : (1 : ℝ) ≤ l ^ 2 := one_le_pow₀ hl1
  set a : ℝ := c * (16384 * G ^ 2 * l ^ 2)
  have hG2 : G ≤ G ^ 2 := le_self_pow₀ (by linarith) (by norm_num)
  have haG : G ≤ a := by
    have h1 : G ^ 2 ≤ G ^ 2 * l ^ 2 := le_mul_of_one_le_right (by positivity) hl2
    have h2 : 16384 * G ^ 2 * l ^ 2 ≤ a := le_mul_of_one_le_left (by positivity) hc
    nlinarith [sq_nonneg G]
  have ha0 : 0 ≤ a := by linarith
  set η := ⌊a⌋₊ + 1
  have hη1 : a < (η : ℝ) := by simpa [η] using Nat.lt_floor_add_one a
  have hη2 : ((η - 1 : ℕ) : ℝ) ≤ a := by simpa [η] using Nat.floor_le ha0
  have hηh : h + 2 ≤ η - 1 := by
    simp only [η, Nat.add_sub_cancel]; exact Nat.le_floor haG
  set s := (η - 1).choose h
  have hs1 : 1 ≤ s := Nat.choose_pos (by omega)
  have hs2 : (s : ℝ) ≤ (100000 * c * G * l ^ 2) ^ h := by
    have h1 : (s : ℝ) ≤ ((η - 1 : ℕ) : ℝ) ^ h / (h.factorial : ℝ) := Nat.choose_le_pow_div _ _
    have h2 := pow_div_factorial_le_exp (h : ℝ) (Nat.cast_nonneg h) h
    have h3 : ((η - 1 : ℕ) : ℝ) ^ h ≤ a ^ h := pow_le_pow_left₀ (by positivity) hη2 h
    have hf : (0 : ℝ) < h.factorial := by exact_mod_cast h.factorial_pos
    have h4 : a ^ h / (h.factorial : ℝ) ≤ (a / h) ^ h * exp h := by
      calc a ^ h / (h.factorial : ℝ) = (a / h) ^ h * ((h : ℝ) ^ h / h.factorial) := by
            rw [div_pow]; field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)
    have h5 : exp (h : ℝ) = exp 1 ^ h := by rw [← exp_natCast_mul, mul_one]
    refine h1.trans ((div_le_div_of_nonneg_right h3 hf.le).trans (h4.trans ?_))
    rw [h5, ← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ h
    have h6 : a / h ≤ 32768 * c * G * l ^ 2 := by
      rw [div_le_iff₀ (by linarith)]
      have : G ≤ 2 * h := by linarith
      calc a = 16384 * c * G * l ^ 2 * G := by simp only [a]; ring
        _ ≤ 16384 * c * G * l ^ 2 * (2 * h) := mul_le_mul_of_nonneg_left this (by positivity)
        _ = _ := by ring
    calc a / h * exp 1 ≤ 32768 * c * G * l ^ 2 * 3 :=
          mul_le_mul h6 (by linarith [exp_one_lt_d9]) (exp_pos _).le (by positivity)
      _ ≤ _ := by
          have : 0 ≤ c * G * l ^ 2 := by positivity
          linarith
  have hLs : 2048 * G ^ 4 * l ^ 2 * s ≤ log n := by
    refine le_trans (mul_le_mul_of_nonneg_left hs2 (by positivity)) ?_
    simpa using hL
  have hL0 : 0 < log (n : ℝ) := by
    have : (1 : ℝ) ≤ s := by exact_mod_cast hs1
    have : 0 < 2048 * G ^ 4 * l ^ 2 * s := by positivity
    linarith
  obtain ⟨T, hT⟩ := tuple_bound hg hs1 hn hLs
  refine exists_digraph (T := T) (η := η) (s := s) (by omega) rfl
    (exp (-(n * log n / (16384 * G * l ^ 2)))) (exp_pos _).le hT ?_
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  rw [← exp_log hNr, ← exp_natCast_mul, ← exp_mul, ← exp_natCast_mul, ← exp_add, exp_lt_one_iff]
  have hh1 : (0 : ℝ) < ((h + 1 : ℕ) : ℝ) := by positivity
  have hh1' : ((h + 1 : ℕ) : ℝ) ≤ G := by rw [hgh]; push_cast; linarith
  have key : c < η * (((h + 1 : ℕ) : ℝ)⁻¹ / (16384 * G * l ^ 2)) := by
    rw [show (η : ℝ) * (((h + 1 : ℕ) : ℝ)⁻¹ / (16384 * G * l ^ 2)) =
      η / (((h + 1 : ℕ) : ℝ) * (16384 * G * l ^ 2)) by field_simp, lt_div_iff₀ (by positivity)]
    refine lt_of_le_of_lt ?_ hη1
    calc c * (((h + 1 : ℕ) : ℝ) * (16384 * G * l ^ 2)) ≤ c * (G * (16384 * G * l ^ 2)) := by
          gcongr
      _ = a := by simp only [a]; ring
  have h1 : (n : ℝ) * log N ≤ n * (c * log n) := mul_le_mul_of_nonneg_left hNn hnr.le
  have h2 : (n : ℝ) * log n * c <
      n * log n * (η * (((h + 1 : ℕ) : ℝ)⁻¹ / (16384 * G * l ^ 2))) :=
    mul_lt_mul_of_pos_left key (by positivity)
  have h3 : (η : ℝ) * (-(n * log n / (16384 * G * l ^ 2)) * ((h + 1 : ℕ) : ℝ)⁻¹) =
      -(n * log n * (η * (((h + 1 : ℕ) : ℝ)⁻¹ / (16384 * G * l ^ 2)))) := by ring
  rw [h3]; linarith

end DirectedGirth
