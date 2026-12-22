import DirectedGirth.Cycles
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# The lexicographic power of a directed cycle
-/

namespace DirectedGirth

open Finset

/-- The first letter where the words differ increases by one. -/
def LexArc {T g : ℕ} (u v : Fin T → ZMod g) : Prop :=
  ∃ p : Fin T, (∀ j < p, v j = u j) ∧ v p = u p + 1

/-- Closed walks in the lexicographic power have length at least `g`. -/
lemma lexArc_no_closed {T g k : ℕ} (hk : 0 < k) (hkg : k < g) (y : ZMod k → Fin T → ZMod g)
    (hy : ∀ t, LexArc (y t) (y (t + 1))) : False := by
  classical
  have : NeZero k := ⟨hk.ne'⟩
  choose p hp hp' using hy
  obtain ⟨t₀, -, hmin⟩ := exists_min_image univ p univ_nonempty
  have hstep : ∀ t, y (t + 1) (p t₀) - y t (p t₀) = if p t = p t₀ then 1 else 0 := by
    intro t
    split_ifs with h
    · rw [← h, hp' t]; ring
    · rw [hp t _ (lt_of_le_of_ne (hmin t (mem_univ t)) (Ne.symm h)), sub_self]
  have hsum : ∑ t, (y (t + 1) (p t₀) - y t (p t₀)) = 0 := by
    rw [sum_sub_distrib, sub_eq_zero]
    exact Fintype.sum_equiv (Equiv.addRight (1 : ZMod k)) _ _ fun t => rfl
  simp_rw [hstep] at hsum
  rw [sum_boole, ZMod.natCast_eq_zero_iff] at hsum
  have h1 : 0 < #{t | p t = p t₀} := card_pos.2 ⟨t₀, by simp⟩
  have h2 : #{t | p t = p t₀} ≤ k := by
    simpa [ZMod.card] using card_le_univ (univ.filter fun t => p t = p t₀)
  exact absurd (Nat.le_of_dvd h1 hsum) (by omega)

end DirectedGirth
