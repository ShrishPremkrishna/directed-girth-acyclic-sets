import DirectedGirth.Statement
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Order.WellFounded

/-!
# Closed walks and cycles
-/

namespace DirectedGirth

open Function Relation

variable {V : Type*} {D : V → V → Prop}

/-- A closed walk contains a cycle that is no longer. -/
lemma exists_cycle (k : ℕ) (hk : 0 < k) (y : ℕ → V) (hy : ∀ i < k, D (y i) (y (i + 1)))
    (h0 : y k = y 0) :
    ∃ k', 0 < k' ∧ k' ≤ k ∧ ∃ x : ZMod k' → V, IsCycle D x ∧ ∀ i, ∃ j < k, x i = y j := by
  induction k using Nat.strong_induction_on generalizing y with
  | _ k ih =>
  by_cases hinj : ∀ a b, a < b → b < k → y a ≠ y b
  · have : NeZero k := ⟨hk.ne'⟩
    refine ⟨k, hk, le_rfl, fun i => y i.val, ⟨?_, ?_⟩, fun i => ⟨i.val, i.val_lt, rfl⟩⟩
    · intro a b hab
      apply ZMod.val_injective k
      rcases lt_trichotomy a.val b.val with h | h | h
      · exact absurd hab (hinj _ _ h b.val_lt)
      · exact h
      · exact absurd hab.symm (hinj _ _ h a.val_lt)
    · intro i
      have hi := hy i.val i.val_lt
      have hv : y (i + 1).val = y (i.val + 1) := by
        rcases Nat.lt_or_ge (i.val + 1) k with h | h
        · rw [show i + 1 = ((i.val + 1 : ℕ) : ZMod k) by simp, ZMod.val_natCast, Nat.mod_eq_of_lt h]
        · have h1 : i.val + 1 = k := le_antisymm i.val_lt h
          have h2 : i + 1 = 0 := by
            have : ((i.val + 1 : ℕ) : ZMod k) = 0 := by rw [h1]; simp
            simpa using this
          rw [h2, h1, h0, ZMod.val_zero]
      change D (y i.val) (y (i + 1).val)
      rw [hv]; exact hi
  · push Not at hinj
    obtain ⟨a, b, hab, hbk, he⟩ := hinj
    obtain ⟨k', h1, h2, x, hx, hm⟩ := ih (b - a) (by omega) (by omega) (fun i => y (a + i))
      (fun i hi => hy (a + i) (by omega)) (by simp [Nat.add_sub_cancel' hab.le, he])
    refine ⟨k', h1, by omega, x, hx, fun i => ?_⟩
    obtain ⟨j, hj, e⟩ := hm i
    exact ⟨a + j, by omega, e⟩

/-- Walks of length `n`. -/
def Walk (D : V → V → Prop) : ℕ → V → V → Prop
  | 0, u, v => u = v
  | n + 1, u, v => ∃ w, Walk D n u w ∧ D w v

lemma Walk.seq {n : ℕ} {u v : V} (h : Walk D n u v) :
    ∃ y : ℕ → V, y 0 = u ∧ y n = v ∧ ∀ i < n, D (y i) (y (i + 1)) := by
  induction n generalizing v with
  | zero => exact ⟨fun _ => u, rfl, h, by simp⟩
  | succ n ih =>
    obtain ⟨w, hw, hd⟩ := h
    obtain ⟨y, h0, hn, hy⟩ := ih hw
    refine ⟨fun i => if i ≤ n then y i else v, by simp [h0], by simp, fun i hi => ?_⟩
    rcases Nat.lt_or_ge i n with h | h
    · simpa [h.le, Nat.succ_le_iff.2 h] using hy i h
    · obtain rfl : i = n := by omega
      simpa [hn] using hd

lemma Walk.trans {m n : ℕ} {u v w : V} (h : Walk D m u v) (h' : Walk D n v w) :
    Walk D (m + n) u w := by
  induction n generalizing w with
  | zero => obtain rfl := h'; exact h
  | succ n ih => obtain ⟨z, hz, hd⟩ := h'; exact ⟨z, ih hz, hd⟩

lemma Walk.single {u v : V} (h : D u v) : Walk D 1 u v := ⟨u, rfl, h⟩

lemma Walk.flip {n : ℕ} {u v : V} (h : Walk (fun a b => D b a) n u v) : Walk D n v u := by
  induction n generalizing v with
  | zero => exact h.symm
  | succ n ih =>
    obtain ⟨w, hw, hd⟩ := h
    have := (Walk.single (D := D) hd).trans (ih hw)
    rwa [Nat.add_comm] at this

lemma GirthAtLeast.no_walk {g n : ℕ} (h : GirthAtLeast D g) (hn : 0 < n) (hg : n < g) (v : V) :
    ¬Walk D n v v := by
  intro hw
  obtain ⟨y, h0, h1, hy⟩ := hw.seq
  obtain ⟨k, hk, hkn, x, hx, -⟩ := exists_cycle n hn y hy (h1.trans h0.symm)
  exact h k hk (by omega) x hx

lemma walk_of_transGen {u v : V} (h : TransGen D u v) : ∃ n, 0 < n ∧ Walk D n u v := by
  induction h with
  | single h => exact ⟨1, one_pos, Walk.single h⟩
  | tail _ h ih => obtain ⟨n, _, hw⟩ := ih; exact ⟨n + 1, n.succ_pos, _, hw, h⟩

/-- A finite nonempty set in which every vertex has a predecessor contains a cycle. -/
lemma IsAcyclic.exists_source {A : Finset V} (hA : IsAcyclic D A) (hne : A.Nonempty) :
    ∃ a ∈ A, ∀ b ∈ A, ¬D b a := by
  classical
  let R : A → A → Prop := fun u v => D u v
  have hirr : ∀ v, ¬TransGen R v v := by
    intro v hv
    obtain ⟨n, hn, hw⟩ := walk_of_transGen hv
    obtain ⟨y, h0, h1, hy⟩ := hw.seq
    obtain ⟨k, hk, -, x, hx, hm⟩ := exists_cycle n hn (fun i => (y i : V)) (D := D)
      (fun i hi => hy i hi) (by rw [h0, h1])
    refine hA k hk x (fun i => ?_) hx
    obtain ⟨j, -, e⟩ := hm i
    rw [e]; exact (y j).2
  have : Std.Irrefl (TransGen R) := ⟨hirr⟩
  have hwf : WellFounded (TransGen R) := Finite.wellFounded_of_trans_of_irrefl _
  obtain ⟨a, ha⟩ := hne
  obtain ⟨m, -, hm⟩ := hwf.has_min Set.univ ⟨⟨a, ha⟩, trivial⟩
  exact ⟨m, m.2, fun b hb hd => hm ⟨b, hb⟩ trivial (TransGen.single hd)⟩

lemma IsAcyclic.mono {A B : Finset V} (hB : IsAcyclic D B) (h : A ⊆ B) : IsAcyclic D A :=
  fun k hk x hx => hB k hk x fun i => h (hx i)

lemma IsAcyclic.flip {A : Finset V} (hA : IsAcyclic D A) : IsAcyclic (fun a b => D b a) A := by
  intro k hk x hx hc
  refine hA k hk (fun i => x (-i)) (fun i => hx _) ⟨hc.1.comp neg_injective, fun i => ?_⟩
  have := hc.2 (-(i + 1))
  rwa [show -(i + 1) + 1 = -i by ring] at this

lemma GirthAtLeast.flip {g : ℕ} (h : GirthAtLeast D g) : GirthAtLeast (fun a b => D b a) g := by
  intro k hk hg x hc
  refine h k hk hg (fun i => x (-i)) ⟨hc.1.comp neg_injective, fun i => ?_⟩
  have := hc.2 (-(i + 1))
  rwa [show -(i + 1) + 1 = -i by ring] at this

/-- Two acyclic sets can be united when no arc leads from the first to the rest of the second. -/
lemma IsAcyclic.union [DecidableEq V] {A B : Finset V} (hA : IsAcyclic D A) (hB : IsAcyclic D B)
    (h : ∀ a ∈ A, ∀ b ∈ B, ¬D a b) : IsAcyclic D (A ∪ B) := by
  intro k hk x hx hc
  have : NeZero k := ⟨hk.ne'⟩
  by_cases hi : ∃ i, x i ∈ A
  · obtain ⟨i, hi⟩ := hi
    have key : ∀ n : ℕ, x (i + n) ∈ A := by
      intro n
      induction n with
      | zero => simpa using hi
      | succ n ih =>
        have hd := hc.2 (i + n)
        rcases Finset.mem_union.1 (hx (i + n + 1)) with h' | h'
        · simpa [add_assoc] using h'
        · exact absurd hd (h _ ih _ h')
    refine hA k hk x (fun j => ?_) hc
    simpa using key (j - i).val
  · push Not at hi
    exact hB k hk x (fun i => (Finset.mem_union.1 (hx i)).resolve_left (hi i)) hc

/-- A set with fewer than `g` vertices is acyclic when the directed girth is at least `g`. -/
lemma GirthAtLeast.isAcyclic {g : ℕ} (h : GirthAtLeast D g) {A : Finset V} (hA : A.card < g) :
    IsAcyclic D A := by
  intro k hk x hx hc
  have : NeZero k := ⟨hk.ne'⟩
  have : k ≤ A.card := by
    simpa [ZMod.card] using Finset.card_le_card_of_injOn (s := Finset.univ) x (fun i _ => hx i)
      hc.1.injOn
  exact h k hk (by omega) x hc

end DirectedGirth
