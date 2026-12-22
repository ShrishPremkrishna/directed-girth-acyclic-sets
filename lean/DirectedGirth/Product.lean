import DirectedGirth.Shearer
import DirectedGirth.Tuples

/-!
# Random points of a product

The columns are the `(g - 1)`-subsets `w` of `Fin η` and an arc needs a step in every column containing
some row `i`. Fewer than `g` arcs share a column, so there are no short cycles. A random sample of points
has no large acyclic set.
-/

namespace DirectedGirth

open Finset Function

lemma card_comp {A B X : Type*} [Fintype A] [Fintype B] [Fintype X] [DecidableEq A] [DecidableEq B]
    (t : A → B) (ht : Injective t) (P : (A → X) → Prop) [DecidablePred P] :
    (#{x : B → X | P (x ∘ t)} : ℝ) * (Fintype.card X : ℝ) ^ Fintype.card A =
      #{y : A → X | P y} * (Fintype.card X : ℝ) ^ Fintype.card B := by
  classical
  let C := {b : B // b ∉ Set.range t}
  let e : A ⊕ C ≃ B := (Equiv.sumCongr (Equiv.ofInjective t ht) (Equiv.refl C)).trans
    (Equiv.sumCompl fun b => b ∈ Set.range t)
  have he : ∀ a, e (Sum.inl a) = t a := fun a => rfl
  let q : (B → X) ≃ (A → X) × (C → X) :=
    (Equiv.arrowCongr e.symm (Equiv.refl X)).trans (Equiv.sumArrowEquivProdArrow A C X)
  have hq : ∀ x, (q x).1 = x ∘ t := fun x => rfl
  have h1 : #{x : B → X | P (x ∘ t)} =
      #((univ.filter fun y : A → X => P y) ×ˢ (univ : Finset (C → X))) :=
    card_equiv q fun x => by simp [hq]
  have h2 : Fintype.card B = Fintype.card A + Fintype.card C := by
    rw [← Fintype.card_congr e, Fintype.card_sum]
  rw [h1, card_product, card_univ, Fintype.card_fun, h2]
  push_cast
  ring

lemma card_column {η h : ℕ} (i : Fin η) :
    Fintype.card {w : {S : Finset (Fin η) // #S = h + 1} // i ∈ w.1} = (η - 1).choose h := by
  classical
  have h1 : #(powersetCard h (univ.erase i)) = (η - 1).choose h := by
    rw [card_powersetCard, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]
  rw [← h1, ← card_univ]
  refine card_bij (fun w _ => w.1.1.erase i) ?_ ?_ ?_
  · intro w _
    refine mem_powersetCard.2 ⟨erase_subset_erase _ (subset_univ _), ?_⟩
    rw [card_erase_of_mem w.2, w.1.2]; rfl
  · intro w _ w' _ h
    apply Subtype.ext; apply Subtype.ext
    rw [← insert_erase w.2, ← insert_erase w'.2, h]
  · intro S hS
    obtain ⟨hS1, hS2⟩ := mem_powersetCard.1 hS
    have hi : i ∉ S := fun h => by simpa using hS1 h
    exact ⟨⟨⟨insert i S, by rw [card_insert_of_notMem hi, hS2]⟩, mem_insert_self i S⟩, mem_univ _,
      erase_insert hi⟩

lemma IsAcyclic.anti {V : Type*} {D D' : V → V → Prop} {A : Finset V} (h : IsAcyclic D A)
    (hD : ∀ u v, D' u v → D u v) : IsAcyclic D' A :=
  fun k hk x hx hc => h k hk x hx ⟨hc.1, fun i => hD _ _ (hc.2 i)⟩

open Classical in
theorem exists_digraph {h T η n N s : ℕ} (hη : h + 1 ≤ η)
    (hs : (η - 1).choose h = s) (θ : ℝ) (hθ : 0 ≤ θ)
    (hP : ∀ (I : Type) [Fintype I] [DecidableEq I], Fintype.card I = s →
      (#{y : Fin n → I → Fin T → ZMod (h + 2) | IndexAcyclic FamArc y} : ℝ) ≤
        θ * (Fintype.card (I → Fin T → ZMod (h + 2)) : ℝ) ^ n)
    (hN : (N : ℝ) ^ n * (θ ^ ((h + 1 : ℕ) : ℝ)⁻¹) ^ η < 1) :
    ∃ D : Fin N → Fin N → Prop, GirthAtLeast D (h + 2) ∧ ∀ A, IsAcyclic D A → #A < n := by
  let Q := Fin T → ZMod (h + 2)
  let W := {S : Finset (Fin η) // #S = h + 1}
  let X := Fin n → Q
  let Ω := W → Q
  let Arc : Ω → Ω → Prop := fun u v => ∃ i, ∀ w : W, i ∈ w.1 → LexArc (u w) (v w)
  let E : Fin η → Finset (W → X) := fun i =>
    univ.filter fun z => IsAcyclic (fun a b => ∀ w : W, i ∈ w.1 → LexArc (z w a) (z w b)) univ
  have hX : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos
  have hΩ : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  -- one row
  have hE : ∀ i, (#(E i) : ℝ) / (Fintype.card X : ℝ) ^ Fintype.card W ≤ θ := by
    intro i
    let J := {w : W // i ∈ w.1}
    let P : (J → X) → Prop := fun z =>
      IsAcyclic (fun a b => ∀ w : J, LexArc (z w a) (z w b)) univ
    have h1 := card_comp (X := X) (Subtype.val : J → W) Subtype.val_injective P
    have h2 : (univ.filter fun x : W → X => P (x ∘ Subtype.val)) = E i := by
      refine filter_congr fun z _ => ?_
      have : (fun a b => ∀ w : J, LexArc ((z ∘ Subtype.val) w a) ((z ∘ Subtype.val) w b)) =
          fun a b => ∀ w : W, i ∈ w.1 → LexArc (z w a) (z w b) := by
        funext a b; exact propext ⟨fun h w hw => h ⟨w, hw⟩, fun h w => h w.1 w.2⟩
      simp only [P, this]
    have h3 : #{z : J → X | P z} = #{y : Fin n → J → Q | IndexAcyclic FamArc y} :=
      card_equiv (Equiv.piComm fun _ _ => Q) fun z => by
        simp only [mem_filter, mem_univ, true_and]; rfl
    have h4 := hP J ((card_column i).trans hs)
    have h5 : (Fintype.card (J → Q) : ℝ) ^ n = (Fintype.card X : ℝ) ^ Fintype.card J := by
      simp only [X, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, ← pow_mul]
      rw [Nat.mul_comm]
    rw [h2, h3] at h1
    have h6 : (0 : ℝ) < (Fintype.card X : ℝ) ^ Fintype.card J := by positivity
    rw [div_le_iff₀ (by positivity)]
    refine le_of_mul_le_mul_right ?_ h6
    rw [h1]
    calc _ ≤ θ * (Fintype.card X : ℝ) ^ Fintype.card J * (Fintype.card X : ℝ) ^ Fintype.card W :=
          mul_le_mul_of_nonneg_right (by rw [← h5]; exact h4) (by positivity)
      _ = _ := by ring
  -- all rows
  have hall : (#{y : Fin n → Ω | IndexAcyclic Arc y} : ℝ) ≤
      (θ ^ ((h + 1 : ℕ) : ℝ)⁻¹) ^ η * (Fintype.card Ω : ℝ) ^ n := by
    have h1 := shearer (X := X) h.succ_pos (fun w : W => w.1) (fun w => w.2) E (by
      intro i x y hxy
      have : (fun a b => ∀ w : W, i ∈ w.1 → LexArc (x w a) (x w b)) =
          fun a b => ∀ w : W, i ∈ w.1 → LexArc (y w a) (y w b) := by
        funext a b
        exact propext ⟨fun h w hw => by rw [← hxy w hw]; exact h w hw,
          fun h w hw => by rw [hxy w hw]; exact h w hw⟩
      simp only [E, mem_filter, mem_univ, true_and, this])
    have h2 : #{y : Fin n → Ω | IndexAcyclic Arc y} ≤ #{z : W → X | ∀ i, z ∈ E i} := by
      refine card_le_card_of_injOn (Equiv.piComm fun _ _ => Q) (fun y hy => ?_)
        (Equiv.injective _).injOn
      simp only [coe_filter, Set.mem_ofPred_eq, mem_univ, true_and] at hy ⊢
      exact fun i => mem_filter.2 ⟨mem_univ _, hy.anti fun a b hab => ⟨i, hab⟩⟩
    have h3 : (Fintype.card Ω : ℝ) ^ n = (Fintype.card X : ℝ) ^ Fintype.card W := by
      simp only [X, Ω, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, ← pow_mul]
      rw [Nat.mul_comm]
    have h4 : ∏ i, ((#(E i) : ℝ) / (Fintype.card X : ℝ) ^ Fintype.card W) ^ ((h + 1 : ℕ) : ℝ)⁻¹ ≤
        (θ ^ ((h + 1 : ℕ) : ℝ)⁻¹) ^ η := by
      refine (prod_le_prod₀ (g := fun _ => θ ^ ((h + 1 : ℕ) : ℝ)⁻¹) (fun i _ => by positivity)
        fun i _ => Real.rpow_le_rpow (by positivity) (hE i) (by positivity)).trans (le_of_eq ?_)
      rw [prod_const, card_univ, Fintype.card_fin]
    rw [h3, ← div_le_iff₀ (by positivity)]
    refine le_trans ?_ (h1.trans h4)
    exact div_le_div_of_nonneg_right ((Nat.cast_le.2 h2).trans (le_of_eq (by congr!))) (by positivity)
  -- a sample without large acyclic sets
  obtain ⟨x, hx⟩ : ∃ x : Fin N → Ω, ∀ t : Fin n ↪ Fin N, ¬IndexAcyclic Arc (x ∘ t) := by
    by_contra hcon
    push Not at hcon
    have h1 : (univ : Finset (Fin N → Ω)) ⊆ univ.biUnion fun t : Fin n ↪ Fin N =>
        univ.filter fun x : Fin N → Ω => IndexAcyclic Arc (x ∘ t) := fun x _ => by
      obtain ⟨t, ht⟩ := hcon x
      exact mem_biUnion.2 ⟨t, mem_univ _, mem_filter.2 ⟨mem_univ _, ht⟩⟩
    have h2 := (card_le_card h1).trans card_biUnion_le
    set κ := (θ ^ ((h + 1 : ℕ) : ℝ)⁻¹) ^ η
    have h3 : ∀ t ∈ (univ : Finset (Fin n ↪ Fin N)),
        (#{x : Fin N → Ω | IndexAcyclic Arc (x ∘ t)} : ℝ) ≤ κ * (Fintype.card Ω : ℝ) ^ N := by
      intro t _
      have e := card_comp (X := Ω) t t.injective (IndexAcyclic Arc)
      rw [Fintype.card_fin, Fintype.card_fin] at e
      refine le_of_mul_le_mul_right ?_ (by positivity : (0 : ℝ) < (Fintype.card Ω : ℝ) ^ n)
      rw [e]
      calc _ ≤ κ * (Fintype.card Ω : ℝ) ^ n * (Fintype.card Ω : ℝ) ^ N :=
            mul_le_mul_of_nonneg_right hall (by positivity)
        _ = _ := by ring
    have h4 : (Fintype.card (Fin n ↪ Fin N) : ℝ) ≤ (N : ℝ) ^ n := by
      have := Fintype.card_le_of_injective (fun t : Fin n ↪ Fin N => (t : Fin n → Fin N))
        DFunLike.coe_injective
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at this
      exact_mod_cast this
    have h5 : (Fintype.card Ω : ℝ) ^ N ≤
        ∑ t : Fin n ↪ Fin N, (#{x : Fin N → Ω | IndexAcyclic Arc (x ∘ t)} : ℝ) := by
      rw [card_univ, Fintype.card_fun, Fintype.card_fin] at h2
      exact_mod_cast h2
    have h6 := h5.trans (sum_le_card_nsmul _ _ _ h3)
    rw [card_univ, nsmul_eq_mul] at h6
    have h7 : (0 : ℝ) < (Fintype.card Ω : ℝ) ^ N := by positivity
    have hκ : 0 ≤ κ := by positivity
    have h8 : (Fintype.card (Fin n ↪ Fin N) : ℝ) * (κ * (Fintype.card Ω : ℝ) ^ N) ≤
        (N : ℝ) ^ n * κ * (Fintype.card Ω : ℝ) ^ N := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_right h4 (by positivity)
    nlinarith
  refine ⟨fun u v => Arc (x u) (x v), fun k hk hkg y hc => ?_, fun A hA => ?_⟩
  · have : NeZero k := ⟨hk.ne'⟩
    choose i hi using hc.2
    have h1 : #(univ.image i) ≤ h + 1 :=
      card_image_le.trans (by rw [card_univ, ZMod.card]; omega)
    obtain ⟨S, hS, hS2⟩ := exists_superset_card_eq h1 (by simpa using hη)
    exact lexArc_no_closed hk hkg (fun t => x (y t) ⟨S, hS2⟩) fun t =>
      hi t ⟨S, hS2⟩ (hS (mem_image_of_mem i (mem_univ t)))
  · by_contra hn
    push Not at hn
    obtain ⟨B, hB, hBn⟩ := exists_subset_card_eq hn
    let t : Fin n ↪ Fin N := (B.equivFinOfCardEq hBn).symm.toEmbedding.trans (Embedding.subtype _)
    refine hx t fun k hk c _ hc => hA k hk (fun j => t (c j)) (fun j => hB ?_)
      ⟨t.injective.comp hc.1, hc.2⟩
    exact ((B.equivFinOfCardEq hBn).symm (c j)).2

end DirectedGirth
