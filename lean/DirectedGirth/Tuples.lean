import DirectedGirth.Code
import DirectedGirth.Hits
import DirectedGirth.Seed
import DirectedGirth.Words
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Few tuples of words are acyclic

Points are families of words, one for each `i : I`, with an arc when every word makes a
lexicographic step. A dense set contains the vertices of a directed cycle robustly: each vertex may be
moved inside a cylinder that still meets the set in many points. Deleting one of these intersections at a
time bounds the number of tuples whose arcs form no directed cycle.
-/

namespace DirectedGirth

open Finset

/-- The tuple `y` has no directed cycle among its indices. -/
def IndexAcyclic {U : Type*} (E : U → U → Prop) {n : ℕ} (y : Fin n → U) : Prop :=
  IsAcyclic (fun a b => E (y a) (y b)) univ

/-- Every dense set contains a closed walk whose vertices can be chosen freely in large sets. -/
def Robust {U : Type*} [Fintype U] (E : U → U → Prop) (r : ℕ) (ζ δ : ℝ) : Prop :=
  ∀ X : Finset U, δ * Fintype.card U < #X → ∃ k, 0 < k ∧ k ≤ r ∧ ∃ Z : ZMod k → Finset U,
    (∀ t, Z t ⊆ X ∧ ζ * Fintype.card U ≤ #(Z t)) ∧ ∀ t, ∀ u ∈ Z t, ∀ v ∈ Z (t + 1), E u v

open Classical in
lemma Robust.branch {U : Type*} [Fintype U] {E : U → U → Prop} {r : ℕ} {ζ δ : ℝ}
    (h : Robust E r ζ δ) (hr : 0 < r) (hδ : 0 ≤ δ) (n m : ℕ) (X : Finset U)
    (hX : (#X : ℝ) ≤ (m * ζ + δ) * Fintype.card U) :
    (#{y : Fin n → U | IndexAcyclic E y ∧ ∀ i, y i ∈ X} : ℝ) ≤
      (r : ℝ) ^ m * (δ * Fintype.card U) ^ n := by
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have small : ∀ (m : ℕ) (X : Finset U), (#X : ℝ) ≤ δ * Fintype.card U →
      (#{y : Fin n → U | IndexAcyclic E y ∧ ∀ i, y i ∈ X} : ℝ) ≤
        (r : ℝ) ^ m * (δ * Fintype.card U) ^ n := by
    intro m X hX
    have h1 : #{y : Fin n → U | IndexAcyclic E y ∧ ∀ i, y i ∈ X} ≤ #X ^ n := by
      refine (card_le_card (t := Fintype.piFinset fun _ : Fin n => X) fun y hy => ?_).trans
        (by simp)
      exact Fintype.mem_piFinset.2 (mem_filter.1 hy).2.2
    calc (#{y : Fin n → U | IndexAcyclic E y ∧ ∀ i, y i ∈ X} : ℝ) ≤ (#X : ℝ) ^ n := by
          exact_mod_cast h1
      _ ≤ (δ * Fintype.card U) ^ n := pow_le_pow_left₀ (by positivity) hX n
      _ ≤ _ := le_mul_of_one_le_left (by positivity) (one_le_pow₀ hr1)
  induction m generalizing X with
  | zero => exact small 0 X (by simpa using hX)
  | succ m ih =>
    by_cases hd : (#X : ℝ) ≤ δ * Fintype.card U
    · exact small _ X hd
    · obtain ⟨k, hk, hkr, Z, hZ, hE⟩ := h X (not_le.1 hd)
      have : NeZero k := ⟨hk.ne'⟩
      have hcov : (univ.filter fun y : Fin n → U => IndexAcyclic E y ∧ ∀ i, y i ∈ X) ⊆
          univ.biUnion fun t => univ.filter fun y : Fin n → U =>
            IndexAcyclic E y ∧ ∀ i, y i ∈ X \ Z t := by
        intro y hy
        obtain ⟨hac, hyX⟩ := (mem_filter.1 hy).2
        simp only [mem_biUnion, mem_univ, true_and, mem_filter, mem_sdiff]
        by_contra hcon
        push Not at hcon
        have hz : ∀ t, ∃ i, y i ∈ Z t := by
          intro t
          obtain ⟨i, hi⟩ := hcon t hac
          exact ⟨i, hi (hyX i)⟩
        choose i hi using hz
        obtain ⟨k', hk', -, x, hx, -⟩ := exists_cycle (D := fun a b => E (y a) (y b)) k hk
          (fun s => i s) (fun s _ => by
            have := hE s _ (hi s) _ (hi (s + 1))
            simpa using this) (by simp)
        exact hac k' hk' x (fun _ => mem_univ _) hx
      have hsum := (card_le_card hcov).trans card_biUnion_le
      have hU : (0 : ℝ) ≤ Fintype.card U := by positivity
      have each : ∀ t ∈ (univ : Finset (ZMod k)),
          (#{y : Fin n → U | IndexAcyclic E y ∧ ∀ i, y i ∈ X \ Z t} : ℝ) ≤
          (r : ℝ) ^ m * (δ * Fintype.card U) ^ n := by
        intro t _
        refine ih _ ?_
        have h1 : (#(X \ Z t) : ℝ) = #X - #(Z t) := by
          rw [card_sdiff_of_subset (hZ t).1, Nat.cast_sub (card_le_card (hZ t).1)]
        have h2 := (hZ t).2
        push_cast at hX
        rw [h1]; linarith
      calc (#{y : Fin n → U | IndexAcyclic E y ∧ ∀ i, y i ∈ X} : ℝ)
          ≤ ∑ t : ZMod k, (#{y : Fin n → U | IndexAcyclic E y ∧ ∀ i, y i ∈ X \ Z t} : ℝ) := by
            exact_mod_cast hsum
        _ ≤ k * ((r : ℝ) ^ m * (δ * Fintype.card U) ^ n) := by
            refine (sum_le_card_nsmul _ _ _ each).trans (le_of_eq ?_)
            rw [card_univ, ZMod.card, nsmul_eq_mul]
        _ ≤ r * ((r : ℝ) ^ m * (δ * Fintype.card U) ^ n) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hkr) (by positivity)
        _ = _ := by ring

open Classical in
lemma Robust.card_le {U : Type*} [Fintype U] {E : U → U → Prop} {r : ℕ} {ζ δ : ℝ}
    (h : Robust E r ζ δ) (hr : 0 < r) (hδ : 0 ≤ δ) (n m : ℕ) (hm : 1 ≤ m * ζ) :
    (#{y : Fin n → U | IndexAcyclic E y} : ℝ) ≤ (r : ℝ) ^ m * (δ * Fintype.card U) ^ n := by
  have := h.branch hr hδ n m univ (by
    rw [card_univ]
    exact le_mul_of_one_le_left (by positivity) (by linarith))
  simpa using this

section Words

variable {I : Type*} [Fintype I] [DecidableEq I] {T g : ℕ}

/-- The words agree in the first `l i` letters, for every `i`. -/
def Pre (l : I → ℕ) (u v : I → Fin T → ZMod g) : Prop := ∀ i (j : Fin T), (j : ℕ) < l i → u i j = v i j

/-- Vectors of lengths with sum at most `S`. -/
def lengths (I : Type*) [Fintype I] [DecidableEq I] (S : ℕ) : Finset (I → ℕ) :=
  (Fintype.piFinset fun _ : I => range (S + 1)).filter fun l => ∑ i, l i ≤ S

lemma mem_lengths {S : ℕ} {l : I → ℕ} (h : ∑ i, l i ≤ S) : l ∈ lengths I S := by
  refine mem_filter.2 ⟨Fintype.mem_piFinset.2 fun i => mem_range.2 (Nat.lt_succ_of_le ?_), h⟩
  exact (single_le_sum (f := l) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans h

lemma card_lengths (S : ℕ) : (#(lengths I S) : ℝ) ≤ 2 ^ (S + Fintype.card I) := by
  have h1 : (#(lengths I S) : ℝ) * (1 / 2) ^ S ≤ 2 ^ Fintype.card I := by
    calc (#(lengths I S) : ℝ) * (1 / 2) ^ S = ∑ l ∈ lengths I S, (1 / 2 : ℝ) ^ S := by simp
      _ ≤ ∑ l ∈ lengths I S, ∏ i, (1 / 2 : ℝ) ^ l i := by
          refine sum_le_sum fun l hl => ?_
          rw [prod_pow_eq_pow_sum]
          exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (mem_filter.1 hl).2
      _ ≤ ∑ l ∈ Fintype.piFinset fun _ : I => range (S + 1), ∏ i, (1 / 2 : ℝ) ^ l i :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
      _ = (∑ a ∈ range (S + 1), (1 / 2 : ℝ) ^ a) ^ Fintype.card I := by
          rw [← prod_univ_sum (fun _ : I => range (S + 1)) fun _ a => (1 / 2 : ℝ) ^ a, prod_const,
            card_univ]
      _ ≤ _ := pow_le_pow_left₀ (by positivity) (sum_geometric_two_le _) _
  have h2 : (0 : ℝ) < 2 ^ S := by positivity
  rw [one_div, inv_pow, ← div_eq_mul_inv, div_le_iff₀ h2] at h1
  rw [pow_add]; linarith

variable [NeZero g]

open Classical in
/-- Few points lie in a cylinder that meets `X` in fewer than `M` points. -/
lemma card_bad (X : Finset (I → Fin T → ZMod g)) (l : I → ℕ) (M : ℝ) (hM : 0 ≤ M) :
    (#{v ∈ X | (#{u ∈ X | Pre l v u} : ℝ) < M} : ℝ) ≤ (g : ℝ) ^ (∑ i, l i) * M := by
  let J := Σ i : I, {j : Fin T // (j : ℕ) < l i}
  let π : (I → Fin T → ZMod g) → (J → ZMod g) := fun v q => v q.1 q.2.1
  have hπ : ∀ u v, π u = π v → Pre l u v := fun u v h i j hj => congrFun h ⟨i, j, hj⟩
  have hπ' : ∀ u v, Pre l u v → π u = π v := fun u v h => funext fun q => h q.1 q.2.1 q.2.2
  set B := X.filter fun v => (#{u ∈ X | Pre l v u} : ℝ) < M
  have hJ : Fintype.card J ≤ ∑ i, l i := by
    rw [Fintype.card_sigma]
    refine sum_le_sum fun i _ => ?_
    have : Fintype.card {j : Fin T // (j : ℕ) < l i} ≤ Fintype.card (Fin (l i)) :=
      Fintype.card_le_of_injective (fun j => (⟨j.1, j.2⟩ : Fin (l i))) fun a b h =>
        Subtype.ext (Fin.ext (by simpa using h))
    simpa using this
  have h1 : (#B : ℝ) = ∑ w : J → ZMod g, (#{v ∈ B | π v = w} : ℝ) := by
    exact_mod_cast card_eq_sum_card_fiberwise fun v _ => mem_coe.2 (mem_univ (π v))
  have h2 : ∀ w ∈ (univ : Finset (J → ZMod g)), (#{v ∈ B | π v = w} : ℝ) ≤ M := by
    intro w _
    rcases (B.filter fun v => π v = w).eq_empty_or_nonempty with he | ⟨v, hv⟩
    · rw [he]; simpa using hM
    · obtain ⟨hvB, hvw⟩ := mem_filter.1 hv
      refine le_trans ?_ (mem_filter.1 hvB).2.le
      exact_mod_cast card_le_card fun u hu => by
        obtain ⟨huB, huw⟩ := mem_filter.1 hu
        exact mem_filter.2 ⟨(mem_filter.1 huB).1, hπ _ _ (hvw.trans huw.symm)⟩
  rw [h1]
  refine (sum_le_card_nsmul _ _ _ h2).trans ?_
  rw [nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ hM
  have hg : 1 ≤ g := NeZero.pos g
  have : Fintype.card (J → ZMod g) ≤ g ^ ∑ i, l i := by
    rw [Fintype.card_fun, ZMod.card]
    exact Nat.pow_le_pow_right hg hJ
  rw [card_univ]; exact_mod_cast this

open Classical in
/-- Points all of whose cylinders of total length at most `S` meet `X` often. -/
lemma card_good (X : Finset (I → Fin T → ZMod g)) (S : ℕ) (M : ℝ) (hM : 0 ≤ M) :
    (#X : ℝ) - 2 ^ (S + Fintype.card I) * (g : ℝ) ^ S * M ≤
      #{v ∈ X | ∀ l : I → ℕ, ∑ i, l i ≤ S → M ≤ #{u ∈ X | Pre l v u}} := by
  set G := X.filter fun v => ∀ l : I → ℕ, ∑ i, l i ≤ S → M ≤ #{u ∈ X | Pre l v u}
  have hcov : X ⊆ G ∪ (lengths I S).biUnion fun l =>
      X.filter fun v => (#{u ∈ X | Pre l v u} : ℝ) < M := by
    intro v hv
    by_cases h : ∀ l : I → ℕ, ∑ i, l i ≤ S → M ≤ #{u ∈ X | Pre l v u}
    · exact mem_union_left _ (mem_filter.2 ⟨hv, h⟩)
    · push Not at h
      obtain ⟨l, hl, hlt⟩ := h
      exact mem_union_right _ (mem_biUnion.2 ⟨l, mem_lengths hl, mem_filter.2 ⟨hv, hlt⟩⟩)
  have h1 : #X ≤ #G + ∑ l ∈ lengths I S, #{v ∈ X | (#{u ∈ X | Pre l v u} : ℝ) < M} :=
    (card_le_card hcov).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _))
  have h2 : ∑ l ∈ lengths I S, (#{v ∈ X | (#{u ∈ X | Pre l v u} : ℝ) < M} : ℝ) ≤
      2 ^ (S + Fintype.card I) * ((g : ℝ) ^ S * M) := by
    have hg : (1 : ℝ) ≤ g := by exact_mod_cast NeZero.pos g
    refine (sum_le_card_nsmul _ _ ((g : ℝ) ^ S * M) fun l hl => ?_).trans ?_
    · exact (card_bad X l M hM).trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ hg (mem_filter.1 hl).2) hM)
    · rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (card_lengths S) (by positivity)
  have h3 : (#X : ℝ) ≤ #G + ∑ l ∈ lengths I S, (#{v ∈ X | (#{u ∈ X | Pre l v u} : ℝ) < M} : ℝ) := by
    exact_mod_cast h1
  linarith

/-- The arcs between families of words. -/
def FamArc (u v : I → Fin T → ZMod g) : Prop := ∀ i, LexArc (u i) (v i)

theorem robust_words (hg : 2 ≤ g) {ρ m : ℕ} (K : Finset (Fin ρ → ZMod g))
    (hK : ∀ a ∈ K, ∀ b ∈ K, a ≠ b → m ≤ hammingDist a b) (f : I → Fin T → Fin ρ)
    (hf : ∀ A : Finset (Fin ρ), m ≤ #A → ∃ p : I → Fin T,
      (∀ i, f i (p i) ∈ A ∧ ∀ j < p i, f i j ∉ A) ∧ ∑ i, ((p i : ℕ) + 1) ≤ T)
    {ζ δ : ℝ} (hζ : 0 ≤ ζ)
    (hnum : ((g : ℝ) - 1) ^ ρ ≤
      #K * (δ - 2 ^ (2 * T + Fintype.card I) * (g : ℝ) ^ (2 * T) * ζ)) :
    Robust (FamArc (I := I) (T := T) (g := g)) (g ^ ρ) ζ δ := by
  classical
  let U := I → Fin T → ZMod g
  intro (X : Finset U) hX
  change δ * (Fintype.card U : ℝ) < #X at hX
  have hU : (0 : ℝ) < Fintype.card U := by exact_mod_cast Fintype.card_pos
  set M : ℝ := ζ * Fintype.card U
  set G := X.filter fun v => ∀ l : I → ℕ, ∑ i, l i ≤ 2 * T → M ≤ #{u ∈ X | Pre l v u}
  set κ : ℝ := 2 ^ (2 * T + Fintype.card I) * (g : ℝ) ^ (2 * T) * ζ
  have hG : (δ - κ) * Fintype.card U < #G := by
    have := card_good X (2 * T) M (by positivity)
    have e : 2 ^ (2 * T + Fintype.card I) * (g : ℝ) ^ (2 * T) * M = κ * Fintype.card U := by
      simp only [κ, M]; ring
    change (#X : ℝ) - 2 ^ (2 * T + Fintype.card I) * (g : ℝ) ^ (2 * T) * M ≤ #G at this
    rw [e] at this
    linarith
  have hKpos : (0 : ℝ) < #K := by
    have h1 : (1 : ℝ) ≤ (g : ℝ) - 1 := by
      have : (2 : ℝ) ≤ g := by exact_mod_cast hg
      linarith
    have h2 : (0 : ℝ) < ((g : ℝ) - 1) ^ ρ := by positivity
    rcases (Nat.cast_nonneg (α := ℝ) #K).eq_or_lt with h | h
    · rw [← h, zero_mul] at hnum; linarith
    · exact h
  -- translate the seed
  let Φ : U → (Fin ρ → ZMod g) → U := fun d a i j => a (f i j) + d i j
  have havg : ∑ d : U, (#{a ∈ K | Φ d a ∈ G} : ℝ) = #K * #G := by
    have h1 : ∀ a ∈ K, #{d : U | Φ d a ∈ G} = #G := by
      intro a _
      refine card_bij (fun d _ => Φ d a) (fun d hd => (mem_filter.1 hd).2) ?_ ?_
      · intro d _ d' _ h
        funext i j
        have := congrFun (congrFun h i) j
        simpa [Φ] using this
      · intro v hv
        have e : Φ (fun i j => v i j - a (f i j)) a = v := by funext i j; simp [Φ]
        exact ⟨_, mem_filter.2 ⟨mem_univ _, by rw [e]; exact hv⟩, e⟩
    have h2 := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := (univ : Finset U)) (t := K)
      (fun d a => Φ d a ∈ G)
    simp only [bipartiteAbove, bipartiteBelow] at h2
    rw [sum_congr rfl h1, sum_const, smul_eq_mul] at h2
    exact_mod_cast h2
  obtain ⟨d, hd⟩ : ∃ d : U, ((g : ℝ) - 1) ^ ρ < #{a ∈ K | Φ d a ∈ G} := by
    by_contra hcon
    push Not at hcon
    have h1 := sum_le_card_nsmul (univ : Finset U) _ _ fun d _ => hcon d
    rw [havg, nsmul_eq_mul, card_univ] at h1
    have h2 : #K * ((δ - κ) * Fintype.card U) < #K * #G := mul_lt_mul_of_pos_left hG hKpos
    have h3 := mul_le_mul_of_nonneg_left hnum hU.le
    linarith
  set Kd := K.filter fun a => Φ d a ∈ G
  have hnot : ¬IsAcyclic Up Kd := by
    intro hac
    have h1 := card_le_of_isAcyclic hg Kd hac
    rw [Fintype.card_fin] at h1
    have h2 : (#Kd : ℝ) ≤ ((g : ℝ) - 1) ^ ρ := by
      have : (#Kd : ℝ) ≤ (((g - 1) ^ ρ : ℕ) : ℝ) := by exact_mod_cast h1
      rwa [Nat.cast_pow, Nat.cast_sub (by omega), Nat.cast_one] at this
    linarith
  unfold IsAcyclic at hnot
  push Not at hnot
  obtain ⟨k, hk, x, hx, hc⟩ := hnot
  have : NeZero k := ⟨hk.ne'⟩
  have hkr : k ≤ g ^ ρ := by
    have h1 := Fintype.card_le_of_injective x hc.1
    simpa [ZMod.card] using h1
  -- first differences along the cycle
  have hfirst : ∀ t, ∃ p : I → Fin T, (∀ i, x (t + 1) (f i (p i)) = x t (f i (p i)) + 1 ∧
      ∀ j < p i, x (t + 1) (f i j) = x t (f i j)) ∧ ∑ i, ((p i : ℕ) + 1) ≤ T := by
    intro t
    obtain ⟨hne, hup⟩ := hc.2 t
    let A := univ.filter fun c => x (t + 1) c = x t c + 1
    have hA : m ≤ #A := by
      refine (hK _ (mem_filter.1 (hx t)).1 _ (mem_filter.1 (hx (t + 1))).1 hne).trans ?_
      refine card_le_card fun c hc => ?_
      have hne := (mem_filter.1 hc).2
      exact mem_filter.2 ⟨mem_univ _, (hup c).resolve_left fun h => hne h.symm⟩
    obtain ⟨p, hp, hs⟩ := hf A hA
    refine ⟨p, fun i => ⟨(mem_filter.1 (hp i).1).2, fun j hj => ?_⟩, hs⟩
    exact (hup _).resolve_right fun h => (hp i).2 j hj (mem_filter.2 ⟨mem_univ _, h⟩)
  choose p hp hsum using hfirst
  let l : ZMod k → I → ℕ := fun t i => max ((p (t - 1) i : ℕ) + 1) ((p t i : ℕ) + 1)
  have hl : ∀ t, ∑ i, l t i ≤ 2 * T := by
    intro t
    calc ∑ i, l t i ≤ ∑ i, (((p (t - 1) i : ℕ) + 1) + ((p t i : ℕ) + 1)) :=
          sum_le_sum fun i _ => max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)
      _ ≤ _ := by rw [sum_add_distrib]; have := hsum (t - 1); have := hsum t; omega
  refine ⟨k, hk, hkr, fun t => X.filter fun u => Pre (l t) (Φ d (x t)) u, fun t =>
    ⟨filter_subset _ _, ?_⟩, fun t u hu v hv i => ⟨p t i, fun j hj => ?_, ?_⟩⟩
  · exact (mem_filter.1 (mem_filter.1 (hx t)).2).2 _ (hl t)
  · have h1 := (mem_filter.1 hu).2 i j (lt_max_of_lt_right (by
      have : (j : ℕ) < p t i := hj
      omega))
    have h2 := (mem_filter.1 hv).2 i j (lt_max_of_lt_left (by
      have : (j : ℕ) < p t i := hj
      simp only [add_sub_cancel_right]; omega))
    rw [← h1, ← h2]
    simp only [Φ, ((hp t i).2 j hj)]
  · have h1 := (mem_filter.1 hu).2 i (p t i) (lt_max_of_lt_right (Nat.lt_succ_self _))
    have h2 := (mem_filter.1 hv).2 i (p t i) (lt_max_of_lt_left (by
      simp only [add_sub_cancel_right]; exact Nat.lt_succ_self _))
    rw [← h1, ← h2]
    simp only [Φ, (hp t i).1]
    ring

end Words

end DirectedGirth
