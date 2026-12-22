import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.ZMod.Basic

/-!
# Acyclic sets in digraphs without short directed cycles

Definitions and statements only. A digraph on `V` is a relation `D : V → V → Prop`, where `D u v` says
that there is an arc from `u` to `v`. Loops are cycles of length one and pairs of opposite arcs are
cycles of length two, so a digraph of directed girth at least three is an oriented graph.
Logarithms are natural and `N` is the number of vertices.
-/

namespace DirectedGirth

open Filter Function Real

/-- The distinct vertices `x 0, …, x (k - 1)` form a directed cycle of length `k`, for `0 < k`.
Indices are taken modulo `k`. -/
def IsCycle {V : Type*} (D : V → V → Prop) {k : ℕ} (x : ZMod k → V) : Prop :=
  Injective x ∧ ∀ i, D (x i) (x (i + 1))

/-- No directed cycle is shorter than `g`. -/
def GirthAtLeast {V : Type*} (D : V → V → Prop) (g : ℕ) : Prop :=
  ∀ k, 0 < k → k < g → ∀ x : ZMod k → V, ¬IsCycle D x

/-- No directed cycle has all its vertices in `A`. -/
def IsAcyclic {V : Type*} (D : V → V → Prop) (A : Finset V) : Prop :=
  ∀ k, 0 < k → ∀ x : ZMod k → V, (∀ i, x i ∈ A) → ¬IsCycle D x

/-- The lower bound with its constants. Let `|A| = N ^ ε` for a largest acyclic set `A` and let
`h = ⌊g / 2⌋`. Then `ε ^ h log N ≥ log (4 / 3)`, and `ε ^ h log N ≥ log (1 / (ε log 3))` for odd `g`. -/
def ExactLowerTheorem : Prop :=
  ∀ g : ℕ, 4 ≤ g → ∀ (V : Type) [Fintype V] (D : V → V → Prop), 3 ≤ Fintype.card V →
    GirthAtLeast D g → ∃ A : Finset V, IsAcyclic D A ∧ ∃ ε : ℝ, 0 < ε ∧
      (A.card : ℝ) = (Fintype.card V : ℝ) ^ ε ∧
      log (4 / 3) ≤ ε ^ (g / 2) * log (Fintype.card V) ∧
      (Odd g → log (1 / (ε * log 3)) ≤ ε ^ (g / 2) * log (Fintype.card V))

/-- Directed girth `g ≥ 4` forces an acyclic set of size `exp (c (log N) ^ (1 - 1 / ⌊g / 2⌋))`, with
`c = 1 / 4` for every `g`. -/
def LowerTheorem : Prop :=
  ∀ g : ℕ, 4 ≤ g → ∀ (V : Type) [Fintype V] [Nonempty V] (D : V → V → Prop), GirthAtLeast D g →
    ∃ A : Finset V, IsAcyclic D A ∧
      exp (1 / 4 * log (Fintype.card V) ^ (1 - 1 / ((g / 2 : ℕ) : ℝ))) ≤ A.card

/-- Directed girth `C log log N` forces an acyclic set of size `N ^ c`. -/
def PolynomialTheorem : Prop :=
  ∀ C : ℝ, 0 < C → ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop, ∀ D : Fin N → Fin N → Prop,
    GirthAtLeast D ⌈C * log (log N)⌉₊ → ∃ A : Finset (Fin N), IsAcyclic D A ∧ (N : ℝ) ^ c ≤ A.card

/-- Directed girth `(1 - o(1)) log log N / log log log N` does not force acyclic sets larger than
`N ^ o(1)`. -/
def ConstructionTheorem : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∃ D : Fin N → Fin N → Prop,
    (∀ g : ℕ, (g : ℝ) ≤ (1 - ε) * (log (log N) / log (log (log N))) → GirthAtLeast D g) ∧
    ∀ A : Finset (Fin N), IsAcyclic D A → (A.card : ℝ) ≤ (N : ℝ) ^ ε

/-- For fixed `g ≥ 4` there are digraphs of directed girth at least `g` in which every acyclic set has at
most `exp (C (log N) ^ (1 - 1 / (g - 1)))` vertices. -/
def FixedGirthTheorem : Prop :=
  ∀ g : ℕ, 4 ≤ g → ∃ C : ℝ, ∀ N : ℕ, 0 < N → ∃ D : Fin N → Fin N → Prop, GirthAtLeast D g ∧
    ∀ A : Finset (Fin N), IsAcyclic D A →
      (A.card : ℝ) ≤ exp (C * log N ^ (1 - 1 / ((g : ℝ) - 1)))

end DirectedGirth
