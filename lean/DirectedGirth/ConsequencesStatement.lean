import DirectedGirth.Statement

/-!
# Two consequences of the lower bound, statements only
-/

namespace DirectedGirth

open Filter Real

/-- The vertices can be split into `k` acyclic sets, some of which may be empty. -/
def DichromaticAtMost {V : Type*} [Fintype V] (D : V → V → Prop) (k : ℕ) : Prop :=
  ∃ f : V → Fin k, ∀ j, IsAcyclic D (Finset.univ.filter fun v => f v = j)

/-- Directed girth `C log log N` forces an acyclic set of size `N ^ c` for every `c < exp (-2 / C)`. -/
def SharpPolynomialTheorem : Prop :=
  ∀ C : ℝ, 0 < C → ∀ c : ℝ, c < exp (-2 / C) → ∀ᶠ N : ℕ in atTop, ∀ D : Fin N → Fin N → Prop,
    GirthAtLeast D ⌈C * log (log N)⌉₊ → ∃ A : Finset (Fin N), IsAcyclic D A ∧ (N : ℝ) ^ c ≤ A.card

/-- The dichromatic number is at most `N ^ δ` when the directed girth is at least `C log log N` and `C` is
large enough for `δ`. So it is `N ^ o(1)` when the directed girth divided by `log log N` tends to
infinity. -/
def DichromaticTheorem : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ D : Fin N → Fin N → Prop,
    GirthAtLeast D ⌈C * log (log N)⌉₊ → ∃ k : ℕ, (k : ℝ) ≤ (N : ℝ) ^ δ ∧ DichromaticAtMost D k

end DirectedGirth
