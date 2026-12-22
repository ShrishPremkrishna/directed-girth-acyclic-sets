import DirectedGirth.Cycles
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The lower bound

Balls around a vertex grow inside a set where acyclic subsets are as small as possible for their size.
-/

namespace DirectedGirth

open Finset Real

variable {V : Type*}

/-- `b` is the largest size of an acyclic subset of `U`, and every nonempty subset of `U` of relative
size `p` has an acyclic subset of size at least `p ^ ε * b`. -/
structure Tight (D : V → V → Prop) (U : Finset V) (ε b : ℝ) : Prop where
  pos : 0 < ε
  le_one : ε ≤ 1
  three : 3 ≤ #U
  two : 2 ≤ b
  upper : ∀ A ⊆ U, IsAcyclic D A → (#A : ℝ) ≤ b
  lower : ∀ A ⊆ U, A.Nonempty → ∃ B ⊆ A, IsAcyclic D B ∧ ((#A : ℝ) / #U) ^ ε * b ≤ #B

variable {D : V → V → Prop} {U : Finset V} {ε b : ℝ}

lemma Tight.flip (h : Tight D U ε b) : Tight (fun a b => D b a) U ε b where
  pos := h.pos
  le_one := h.le_one
  three := h.three
  two := h.two
  upper A hA hc := h.upper A hA hc.flip
  lower A hA hn := by
    obtain ⟨B, hB, hc, hl⟩ := h.lower A hA hn
    exact ⟨B, hB, hc.flip, hl⟩

open Classical in
/-- Ball of radius `n` around `v` inside `U`, following the arcs. -/
noncomputable def ball (D : V → V → Prop) (U : Finset V) (v : V) : ℕ → Finset V
  | 0 => {v}
  | n + 1 => U.filter fun u => u ∈ ball D U v n ∨ ∃ s ∈ ball D U v n, D s u

lemma mem_ball_succ {v u : V} {n : ℕ} :
    u ∈ ball D U v (n + 1) ↔ u ∈ U ∧ (u ∈ ball D U v n ∨ ∃ s ∈ ball D U v n, D s u) := by
  classical
  simp [ball]

lemma ball_subset {v : V} (hv : v ∈ U) (n : ℕ) : ball D U v n ⊆ U := by
  cases n with
  | zero => simpa [ball] using hv
  | succ n => exact fun u hu => (mem_ball_succ.1 hu).1

lemma mem_ball_self {v : V} (hv : v ∈ U) (n : ℕ) : v ∈ ball D U v n := by
  induction n with
  | zero => simp [ball]
  | succ n ih => exact mem_ball_succ.2 ⟨hv, Or.inl ih⟩

lemma walk_of_mem_ball {v u : V} {n : ℕ} (h : u ∈ ball D U v n) : ∃ m ≤ n, Walk D m v u := by
  induction n generalizing u with
  | zero => exact ⟨0, le_rfl, (mem_singleton.1 h).symm⟩
  | succ n ih =>
    rcases (mem_ball_succ.1 h).2 with h | ⟨s, hs, hd⟩
    · obtain ⟨m, hm, hw⟩ := ih h; exact ⟨m, by omega, hw⟩
    · obtain ⟨m, hm, hw⟩ := ih hs; exact ⟨m + 1, by omega, s, hw, hd⟩

/-- One step from a set of relative size `p` reaches relative size `1 - (1 - p ^ ε) ^ (1 / ε)`. -/
lemma Tight.expand (h : Tight D U ε b) {v : V} (hv : v ∈ U) (n : ℕ) :
    1 - (1 - ((#(ball D U v n) : ℝ) / #U) ^ ε) ^ (1 / ε) ≤ (#(ball D U v (n + 1)) : ℝ) / #U := by
  classical
  set A := ball D U v n
  set C := ball D U v (n + 1)
  have hU : (0 : ℝ) < #U := by exact_mod_cast (by have := h.three; omega : 0 < #U)
  have hC : C ⊆ U := ball_subset hv _
  have hA : A ⊆ U := ball_subset hv _
  have hb : 0 < b := by linarith [h.two]
  obtain ⟨A', hA', hac, hle⟩ := h.lower A hA ⟨v, mem_ball_self hv n⟩
  have hq : ((#(U \ C) : ℝ) / #U) = 1 - (#C : ℝ) / #U := by
    rw [card_sdiff_of_subset hC, Nat.cast_sub (card_le_card hC)]; field_simp
  have hq0 : 0 ≤ 1 - (#C : ℝ) / #U := by rw [← hq]; positivity
  have key : ((#A : ℝ) / #U) ^ ε + (1 - (#C : ℝ) / #U) ^ ε ≤ 1 := by
    rcases (U \ C).eq_empty_or_nonempty with he | hne
    · have : 1 - (#C : ℝ) / #U = 0 := by rw [← hq, he]; simp
      rw [this, zero_rpow h.pos.ne', add_zero]
      exact rpow_le_one (by positivity)
        (div_le_one_of_le₀ (by exact_mod_cast card_le_card hA) hU.le) h.pos.le
    · obtain ⟨B', hB', hbc, hle'⟩ := h.lower _ sdiff_subset hne
      rw [hq] at hle'
      have hun := hac.union hbc (fun a ha b hb hd => (mem_sdiff.1 (hB' hb)).2
        (mem_ball_succ.2 ⟨(mem_sdiff.1 (hB' hb)).1, Or.inr ⟨a, hA' ha, hd⟩⟩))
      have hdis : Disjoint A' B' := by
        rw [Finset.disjoint_left]
        intro x hx hx'
        exact (mem_sdiff.1 (hB' hx')).2
          (mem_ball_succ.2 ⟨(mem_sdiff.1 (hB' hx')).1, Or.inl (hA' hx)⟩)
      have := h.upper _ (union_subset (hA'.trans hA) (hB'.trans sdiff_subset)) hun
      rw [card_union_of_disjoint hdis] at this
      push_cast at this
      nlinarith
  have h1 : ((1 - (#C : ℝ) / #U) ^ ε) ^ (1 / ε) ≤ (1 - ((#A : ℝ) / #U) ^ ε) ^ (1 / ε) :=
    rpow_le_rpow (by positivity) (by linarith) (by have := h.pos; positivity)
  rw [← rpow_mul hq0, mul_one_div_cancel h.pos.ne', rpow_one] at h1
  linarith

lemma Tight.expand' (h : Tight D U ε b) {v : V} (hv : v ∈ U) (n : ℕ) :
    ((#(ball D U v n) : ℝ) / #U) ^ ε ≤ (#(ball D U v (n + 1)) : ℝ) / #U := by
  refine le_trans ?_ (h.expand hv n)
  have hU : (0 : ℝ) < #U := by exact_mod_cast (by have := h.three; omega : 0 < #U)
  have h1 : ((#(ball D U v n) : ℝ) / #U) ^ ε ≤ 1 := rpow_le_one (by positivity)
    (div_le_one_of_le₀ (by exact_mod_cast card_le_card (ball_subset hv n)) hU.le) h.pos.le
  have h0 : 0 ≤ ((#(ball D U v n) : ℝ) / #U) ^ ε := by positivity
  have := rpow_le_rpow_of_exponent_ge' (sub_nonneg.2 h1) (by linarith) zero_le_one
    ((one_le_div h.pos).2 h.le_one)
  rw [rpow_one] at this
  linarith

lemma Tight.ball_size (h : Tight D U ε b) {v : V} (hv : v ∈ U) (n : ℕ) :
    (#U : ℝ) ^ (-ε ^ n) ≤ (#(ball D U v n) : ℝ) / #U := by
  have hU : (0 : ℝ) < #U := by exact_mod_cast (by have := h.three; omega : 0 < #U)
  induction n with
  | zero => simp [ball, rpow_neg_one]
  | succ n ih =>
    refine le_trans ?_ (h.expand' hv n)
    calc (#U : ℝ) ^ (-ε ^ (n + 1)) = ((#U : ℝ) ^ (-ε ^ n)) ^ ε := by
          rw [← rpow_mul hU.le]; ring_nf
      _ ≤ _ := rpow_le_rpow (by positivity) ih h.pos.le

/-- The out-ball and the in-ball meet only in the centre while a closed walk would be too short. -/
lemma card_inter_balls [DecidableEq V] {g m : ℕ} (hg : GirthAtLeast D g) (hm : 2 * m < g) (v : V) :
    #(ball D U v m ∩ ball (fun a b => D b a) U v m) ≤ 1 := by
  have : Nonempty V := ⟨v⟩
  refine card_le_one_iff_subset_singleton.2 ⟨v, fun u hu => mem_singleton.2 ?_⟩
  obtain ⟨h1, h2⟩ := mem_inter.1 hu
  obtain ⟨i, hi, hw⟩ := walk_of_mem_ball h1
  obtain ⟨j, hj, hw'⟩ := walk_of_mem_ball h2
  have := hw.trans hw'.flip
  rcases Nat.eq_zero_or_pos i with rfl | h0
  · exact hw.symm
  · exact absurd this (hg.no_walk (by omega) (by omega) v)

theorem Tight.even (h : Tight D U ε b) {g k : ℕ} (hg : GirthAtLeast D g) (hk : 2 * (k + 1) ≤ g) :
    (#U : ℝ) ^ (-ε ^ (k + 1)) ≤ 3 / 4 := by
  classical
  have hU : (0 : ℝ) < #U := by exact_mod_cast (by have := h.three; omega : 0 < #U)
  obtain ⟨v, hv⟩ : U.Nonempty := card_pos.1 (by have := h.three; omega)
  have hb := h.two
  have size : ∀ D' : V → V → Prop, Tight D' U ε b →
      (#U : ℝ) ^ (-ε ^ (k + 1)) * b ≤ ((#(ball D' U v k) : ℝ) / #U) ^ ε * b := by
    intro D' h'
    refine mul_le_mul_of_nonneg_right ?_ (by linarith)
    calc (#U : ℝ) ^ (-ε ^ (k + 1)) = ((#U : ℝ) ^ (-ε ^ k)) ^ ε := by
          rw [← rpow_mul hU.le]; ring_nf
      _ ≤ _ := rpow_le_rpow (by positivity) (h'.ball_size hv k) h.pos.le
  obtain ⟨A, hA, hac, hal⟩ := h.lower _ (ball_subset (D := D) hv k) ⟨v, mem_ball_self hv k⟩
  obtain ⟨B, hB, hbc, hbl⟩ :=
    h.lower _ (ball_subset (D := fun a b => D b a) hv k) ⟨v, mem_ball_self hv k⟩
  have hun := hac.union hbc (fun a ha b hb hd => by
    obtain ⟨i, hi, hw⟩ := walk_of_mem_ball (hA ha)
    obtain ⟨j, hj, hw'⟩ := walk_of_mem_ball (hB hb)
    exact hg.no_walk (by omega) (by omega) v ((hw.trans (Walk.single hd)).trans hw'.flip))
  have h1 := h.upper _ (union_subset (hA.trans (ball_subset hv k)) (hB.trans (ball_subset hv k))) hun
  have h2 : #(A ∩ B) ≤ 1 :=
    (card_le_card (inter_subset_inter hA hB)).trans (card_inter_balls hg (by omega) v)
  have h3 : (#(A ∪ B) : ℝ) + #(A ∩ B) = #A + #B := by exact_mod_cast card_union_add_card_inter A B
  have h4 : (#(A ∩ B) : ℝ) ≤ 1 := by exact_mod_cast h2
  have h5 := size _ h
  have h6 := size _ h.flip
  nlinarith

theorem Tight.odd (h : Tight D U ε b) {g k : ℕ} (hg : GirthAtLeast D g) (hk : 2 * (k + 1) < g) :
    (#U : ℝ) ^ (-ε ^ (k + 1)) ≤ ε * log 3 := by
  classical
  have hU3 : (3 : ℝ) ≤ #U := by exact_mod_cast h.three
  have hU : (0 : ℝ) < #U := by linarith
  obtain ⟨v, hv⟩ : U.Nonempty := card_pos.1 (by have := h.three; omega)
  set r := (#U : ℝ) ^ (-ε ^ (k + 1))
  have size : ∀ D' : V → V → Prop, Tight D' U ε b →
      1 - exp (-r / ε) ≤ (#(ball D' U v (k + 1)) : ℝ) / #U := by
    intro D' h'
    refine le_trans ?_ (h'.expand hv k)
    have h1 : r ≤ ((#(ball D' U v k) : ℝ) / #U) ^ ε := by
      calc r = ((#U : ℝ) ^ (-ε ^ k)) ^ ε := by
            rw [← rpow_mul hU.le, neg_mul, ← pow_succ]
        _ ≤ _ := rpow_le_rpow (by positivity) (h'.ball_size hv k) h.pos.le
    have h2 : ((#(ball D' U v k) : ℝ) / #U) ^ ε ≤ 1 := rpow_le_one (by positivity)
      (div_le_one_of_le₀ (by exact_mod_cast card_le_card (ball_subset hv k)) hU.le) h.pos.le
    have h3 : (1 - ((#(ball D' U v k) : ℝ) / #U) ^ ε) ^ (1 / ε) ≤ exp (-r) ^ (1 / ε) :=
      rpow_le_rpow (by linarith) (by linarith [add_one_le_exp (-r)]) (by have := h.pos; positivity)
    rw [← exp_mul, mul_one_div] at h3
    linarith
  have h1 := size _ h
  have h2 := size _ h.flip
  have h3 := card_union_add_card_inter (ball D U v (k + 1)) (ball (fun a b => D b a) U v (k + 1))
  have h4 := card_inter_balls (U := U) hg hk v
  have h5 := card_le_card (union_subset (ball_subset (D := D) hv (k + 1))
    (ball_subset (D := fun a b => D b a) hv (k + 1)))
  have h6 : (#(ball D U v (k + 1)) : ℝ) + #(ball (fun a b => D b a) U v (k + 1)) ≤ #U + 1 := by
    exact_mod_cast (by omega : #(ball D U v (k + 1)) + #(ball (fun a b => D b a) U v (k + 1)) ≤ #U + 1)
  have h7 : 2 * (1 - exp (-r / ε)) ≤ (#U + 1) / #U := by
    calc 2 * (1 - exp (-r / ε)) ≤ (#(ball D U v (k + 1)) : ℝ) / #U +
          (#(ball (fun a b => D b a) U v (k + 1)) : ℝ) / #U := by linarith
      _ ≤ _ := by rw [← add_div]; gcongr
  have h8 : ((#U : ℝ) + 1) / #U ≤ 4 / 3 := by rw [div_le_div_iff₀ hU (by norm_num)]; linarith
  have h9 : exp (-log 3) ≤ exp (-r / ε) := by
    rw [exp_neg, exp_log (by norm_num)]; linarith
  have h10 := exp_le_exp.1 h9
  rw [neg_div, neg_le_neg_iff, div_le_iff₀ h.pos] at h10
  linarith

open Classical in
/-- The largest size of an acyclic subset. -/
noncomputable def acyclicNumber (D : V → V → Prop) (A : Finset V) : ℕ :=
  (A.powerset.filter (IsAcyclic D)).sup card

lemma le_acyclicNumber {A B : Finset V} (hB : B ⊆ A) (hc : IsAcyclic D B) :
    #B ≤ acyclicNumber D A := by
  classical
  exact le_sup (f := card) (mem_filter.2 ⟨mem_powerset.2 hB, hc⟩)

lemma isAcyclic_empty : IsAcyclic D ∅ := fun k _ x hx _ => by simpa using hx 0

lemma exists_acyclicNumber (D : V → V → Prop) (A : Finset V) :
    ∃ B ⊆ A, IsAcyclic D B ∧ #B = acyclicNumber D A := by
  classical
  obtain ⟨B, hB, he⟩ := exists_mem_eq_sup (A.powerset.filter (IsAcyclic D))
    ⟨∅, mem_filter.2 ⟨mem_powerset.2 (empty_subset _), isAcyclic_empty⟩⟩ card
  obtain ⟨h1, h2⟩ := mem_filter.1 hB
  exact ⟨B, mem_powerset.1 h1, h2, he.symm⟩

/-- A set minimising `β(U) / |U| ^ ε`. -/
lemma exists_tight [Fintype V] {g : ℕ} (hg : GirthAtLeast D g) (h4 : 4 ≤ g)
    (hN : 3 ≤ Fintype.card V) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (he : (acyclicNumber D univ : ℝ) = (Fintype.card V : ℝ) ^ ε) :
    ∃ U b, Tight D U ε b := by
  let f : Finset V → ℝ := fun A => acyclicNumber D A / (#A : ℝ) ^ ε
  have hsmall : ∀ A : Finset V, #A ≤ 3 → acyclicNumber D A = #A := by
    intro A hA
    refine le_antisymm ?_ (le_acyclicNumber subset_rfl (hg.isAcyclic (by omega)))
    obtain ⟨B, hB, -, e⟩ := exists_acyclicNumber D A
    rw [← e]; exact card_le_card hB
  have hNr : (0 : ℝ) < Fintype.card V := by exact_mod_cast (by omega : 0 < Fintype.card V)
  have huniv : f univ = 1 := by
    simp only [f, card_univ, he]; exact div_self (by positivity)
  obtain ⟨U, hU, hmin, h3⟩ : ∃ U : Finset V, U.Nonempty ∧ (∀ A : Finset V, A.Nonempty → f U ≤ f A) ∧
      3 ≤ #U := by
    have hne : (univ.filter fun A : Finset V => A.Nonempty).Nonempty :=
      ⟨univ, by simp; exact card_pos.1 (by rw [card_univ]; omega)⟩
    obtain ⟨U, hU, hmin⟩ := exists_min_image _ f hne
    simp only [mem_filter, mem_univ, true_and] at hU hmin
    by_cases h3 : 3 ≤ #U
    · exact ⟨U, hU, hmin, h3⟩
    · refine ⟨univ, card_pos.1 (by rw [card_univ]; omega), fun A hA => ?_, by rwa [card_univ]⟩
      refine le_trans ?_ (hmin A hA)
      rw [huniv]
      have h1 : (1 : ℝ) ≤ #U := by exact_mod_cast hU.card_pos
      simp only [f, hsmall U (by omega)]
      rw [one_le_div (by positivity)]
      calc (#U : ℝ) ^ ε ≤ (#U : ℝ) ^ (1 : ℝ) := rpow_le_rpow_of_exponent_le h1 hε1
        _ = #U := rpow_one _
  have hUr : (0 : ℝ) < #U := by exact_mod_cast hU.card_pos
  refine ⟨U, acyclicNumber D U, hε, hε1, h3, ?_, fun A hA hc => ?_, fun A hA hne => ?_⟩
  · obtain ⟨P, hP, hP2⟩ := exists_subset_card_eq (s := U) (n := 2) (by omega)
    have := le_acyclicNumber (D := D) hP (hg.isAcyclic (by omega))
    rw [hP2] at this; exact_mod_cast this
  · exact_mod_cast le_acyclicNumber hA hc
  · obtain ⟨B, hB, hc, e⟩ := exists_acyclicNumber D A
    refine ⟨B, hB, hc, ?_⟩
    have hAr : (0 : ℝ) < #A := by exact_mod_cast hne.card_pos
    have := hmin A hne
    simp only [f] at this
    rw [div_le_div_iff₀ (by positivity) (by positivity)] at this
    rw [e, div_rpow hAr.le hUr.le, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith

theorem exactLowerTheorem : ExactLowerTheorem := by
  classical
  intro g h4 V _ D hN hg
  obtain ⟨A, -, hA, he⟩ := exists_acyclicNumber D univ
  set N := Fintype.card V
  have hNr : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have hlogN : 0 < log N := log_pos (by linarith)
  have hA2 : 2 ≤ #A := by
    obtain ⟨P, -, hP2⟩ := exists_subset_card_eq (s := (univ : Finset V)) (n := 2)
      (by rw [card_univ]; omega)
    have := le_acyclicNumber (D := D) (subset_univ P) (hg.isAcyclic (by omega))
    omega
  have hAN : #A ≤ N := card_le_univ A
  have hAr : (2 : ℝ) ≤ #A := by exact_mod_cast hA2
  set ε := log #A / log N
  have hε : 0 < ε := div_pos (log_pos (by linarith)) hlogN
  have hε1 : ε ≤ 1 := div_le_one_of_le₀ (log_le_log (by linarith) (by exact_mod_cast hAN)) hlogN.le
  have hpow : (#A : ℝ) = (N : ℝ) ^ ε := by
    rw [rpow_def_of_pos (by linarith), mul_div_cancel₀ _ hlogN.ne', exp_log (by linarith)]
  obtain ⟨U, b, ht⟩ := exists_tight hg h4 hN hε hε1 (by rw [← he]; exact hpow)
  have hU3 : (3 : ℝ) ≤ #U := by exact_mod_cast ht.three
  obtain ⟨k, hk⟩ : ∃ k, g / 2 = k + 1 := ⟨g / 2 - 1, by omega⟩
  have hUN : ε ^ (g / 2) * log #U ≤ ε ^ (g / 2) * log N :=
    mul_le_mul_of_nonneg_left (log_le_log (by linarith) (by exact_mod_cast card_le_univ U))
      (by positivity)
  have hlog : log ((#U : ℝ) ^ (-ε ^ (k + 1))) = -(ε ^ (g / 2) * log #U) := by
    rw [log_rpow (by linarith), hk]; ring
  have hpos : 0 < (#U : ℝ) ^ (-ε ^ (k + 1)) := rpow_pos_of_pos (by linarith) _
  refine ⟨A, hA, ε, hε, hpow, ?_, fun hodd => ?_⟩
  · have := log_le_log hpos (ht.even hg (k := k) (by omega))
    rw [hlog, show (3 / 4 : ℝ) = (4 / 3)⁻¹ by norm_num, log_inv] at this
    linarith
  · obtain ⟨m, hm⟩ := hodd
    have := log_le_log hpos (ht.odd hg (k := k) (by omega))
    rw [hlog] at this
    rw [one_div, log_inv]
    linarith

lemma log_four_thirds : 1 / 4 ≤ log (4 / 3 : ℝ) := by
  have := one_sub_inv_le_log_of_pos (show (0 : ℝ) < 4 / 3 by norm_num)
  norm_num at this ⊢
  linarith

/-- The logarithm of the largest acyclic set, for `N ≥ 3`. -/
lemma lower_log {g : ℕ} (h4 : 4 ≤ g) {V : Type} [Fintype V] {D : V → V → Prop}
    (hN : 3 ≤ Fintype.card V) (hg : GirthAtLeast D g) :
    ∃ A : Finset V, IsAcyclic D A ∧ 0 < #A ∧
      1 / 4 * log (Fintype.card V) ^ (1 - 1 / ((g / 2 : ℕ) : ℝ)) ≤ log #A := by
  obtain ⟨A, hA, ε, hε, he, h1, -⟩ := exactLowerTheorem g h4 V D hN hg
  have hNr : (3 : ℝ) ≤ Fintype.card V := by exact_mod_cast hN
  set X := log (Fintype.card V : ℝ)
  have hX : 0 < X := log_pos (by linarith)
  have hAr : (0 : ℝ) < #A := by rw [he]; positivity
  refine ⟨A, hA, by exact_mod_cast hAr, ?_⟩
  set h := g / 2
  have hh : 2 ≤ h := by omega
  have hhr : (2 : ℝ) ≤ h := by exact_mod_cast hh
  have hh0 : (h : ℝ) ≠ 0 := by positivity
  have h2 : 1 / 4 ≤ ε ^ h * X := log_four_thirds.trans h1
  have h3 : (1 / 4 : ℝ) ^ (h : ℝ)⁻¹ ≤ ε * X ^ (h : ℝ)⁻¹ := by
    have := rpow_le_rpow (by norm_num) h2 (inv_nonneg.2 (Nat.cast_nonneg h))
    rwa [mul_rpow (by positivity) hX.le, ← rpow_natCast, ← rpow_mul hε.le,
      mul_inv_cancel₀ hh0, rpow_one] at this
  have h4' : (1 / 4 : ℝ) ≤ (1 / 4 : ℝ) ^ (h : ℝ)⁻¹ := by
    conv_lhs => rw [← rpow_one (1 / 4 : ℝ)]
    exact rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num)
      (inv_le_one_of_one_le₀ (by linarith))
  rw [he, log_rpow (by linarith)]
  have h5 : ε * X = ε * X ^ (h : ℝ)⁻¹ * X ^ (1 - 1 / (h : ℝ)) := by
    rw [mul_assoc, ← rpow_add hX, one_div, add_sub_cancel, rpow_one]
  rw [h5]
  exact mul_le_mul_of_nonneg_right (h4'.trans h3) (by positivity)

theorem lowerTheorem : LowerTheorem := by
  classical
  intro g h4 V _ _ D hg
  have hN0 : 0 < Fintype.card V := Fintype.card_pos
  by_cases hN : 3 ≤ Fintype.card V
  · obtain ⟨A, hA, h0, h⟩ := lower_log h4 hN hg
    exact ⟨A, hA, (le_log_iff_exp_le (by exact_mod_cast h0)).1 h⟩
  · refine ⟨univ, hg.isAcyclic (by rw [card_univ]; omega), ?_⟩
    rw [card_univ]
    have hh : (2 : ℝ) ≤ ((g / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ g / 2)
    have he : 0 < 1 - 1 / ((g / 2 : ℕ) : ℝ) := by
      have := one_div_le_one_div_of_le (by norm_num) hh
      linarith
    rcases (by omega : Fintype.card V = 1 ∨ Fintype.card V = 2) with h | h
    · rw [h, Nat.cast_one, log_one, zero_rpow he.ne']; simp
    · rw [h, ← le_log_iff_exp_le (by norm_num)]
      have h2 := log_two_gt_d9
      have h3 : log ((2 : ℕ) : ℝ) ^ (1 - 1 / ((g / 2 : ℕ) : ℝ)) ≤ 1 :=
        rpow_le_one (by positivity) (by have := log_two_lt_d9; push_cast; linarith) he.le
      push_cast at h3 ⊢
      linarith

theorem polynomialTheorem : PolynomialTheorem := by
  intro C hC
  refine ⟨1 / 4 * exp (-(4 / C)), by positivity, ?_⟩
  have hlim : Filter.Tendsto (fun N : ℕ => log (log N)) Filter.atTop Filter.atTop :=
    tendsto_log_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [hlim.eventually_ge_atTop (4 / C), hlim.eventually_ge_atTop 1,
    Filter.eventually_ge_atTop 3] with N h1 h1' h3 D hg
  set Y := log (log N)
  have hNr : (3 : ℝ) ≤ N := by exact_mod_cast h3
  have hX : 0 < log (N : ℝ) := log_pos (by linarith)
  have hCY : 4 ≤ C * Y := by rwa [div_le_iff₀' hC] at h1
  have h4 : 4 ≤ ⌈C * Y⌉₊ := by
    have := hCY.trans (Nat.le_ceil (C * Y)); exact_mod_cast this
  obtain ⟨A, hA, h0, h⟩ := lower_log h4 (by simpa using h3) hg
  refine ⟨A, hA, ?_⟩
  rw [Fintype.card_fin] at h
  rw [← log_le_log_iff (by positivity) (by exact_mod_cast h0), log_rpow (by linarith)]
  refine le_trans ?_ h
  set m := ⌈C * Y⌉₊ / 2
  have hm : C * Y / 4 ≤ (m : ℝ) := by
    have e1 : ⌈C * Y⌉₊ ≤ 2 * m + 1 := by omega
    have e2 : (⌈C * Y⌉₊ : ℝ) ≤ 2 * m + 1 := by exact_mod_cast e1
    have := Nat.le_ceil (C * Y)
    linarith
  have hYpos : 0 < Y := by linarith
  have hm0 : (0 : ℝ) < m := by nlinarith
  have hXe : log (N : ℝ) = exp Y := (exp_log hX).symm
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  rw [hXe, ← exp_mul, ← exp_add, exp_le_exp]
  have : Y / m ≤ 4 / C := by
    rw [div_le_div_iff₀ hm0 hC]; linarith
  calc -(4 / C) + Y ≤ Y - Y / m := by linarith
    _ = _ := by ring

end DirectedGirth
