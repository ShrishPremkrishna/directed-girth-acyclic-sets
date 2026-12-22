import Mathlib.InformationTheory.Hamming
import Mathlib.Data.ZMod.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic

/-!
# A large code with a given distance
-/

namespace DirectedGirth

open Finset

lemma sum_pow_hammingDist {ι : Type*} [Fintype ι] [DecidableEq ι] {g : ℕ} [NeZero g]
    (a : ι → ZMod g) (z : ℝ) :
    ∑ x : ι → ZMod g, z ^ hammingDist a x = (1 + ((g : ℝ) - 1) * z) ^ Fintype.card ι := by
  have h1 : ∀ x : ι → ZMod g, z ^ hammingDist a x = ∏ i, if a i = x i then 1 else z := by
    intro x
    rw [prod_ite, prod_const_one, one_mul, prod_const]
    rfl
  have h2 : ∀ u : ZMod g, ∑ v, (if u = v then 1 else z) = 1 + ((g : ℝ) - 1) * z := by
    intro u
    rw [← add_sum_erase _ _ (mem_univ u), ite_eq_left rfl,
      sum_congr rfl (g := fun _ => z) fun v hv => ite_eq_right (ne_of_mem_erase hv).symm, sum_const,
      card_erase_of_mem (mem_univ u), card_univ, ZMod.card, nsmul_eq_mul,
      Nat.cast_sub (NeZero.pos g), Nat.cast_one]
  simp_rw [h1]
  rw [← Fintype.piFinset_univ, ← prod_univ_sum (fun _ => univ) fun i v => if a i = v then 1 else z]
  simp_rw [h2]
  rw [prod_const, card_univ]

theorem exists_code {ι : Type*} [Fintype ι] [DecidableEq ι] {g : ℕ} [NeZero g] (m : ℕ)
    {z : ℝ} (hz : 0 < z) (hz1 : z ≤ 1) :
    ∃ K : Finset (ι → ZMod g), (∀ a ∈ K, ∀ b ∈ K, a ≠ b → m ≤ hammingDist a b) ∧
      (g : ℝ) ^ Fintype.card ι * z ^ m ≤ #K * (1 + ((g : ℝ) - 1) * z) ^ Fintype.card ι := by
  classical
  obtain ⟨K, hK, hmax⟩ := exists_max_image
    (univ.filter fun K : Finset (ι → ZMod g) => ∀ a ∈ K, ∀ b ∈ K, a ≠ b → m ≤ hammingDist a b) card
    ⟨∅, by simp⟩
  simp only [mem_filter, mem_univ, true_and] at hK hmax
  refine ⟨K, hK, ?_⟩
  have hcov : ∀ x, ∃ a ∈ K, hammingDist a x ≤ m := by
    intro x
    by_contra hc
    push Not at hc
    have hx : x ∉ K := fun h => by simpa using hc x h
    have := hmax (insert x K) (by
      intro a ha b hb hab
      rcases mem_insert.1 ha with rfl | ha' <;> rcases mem_insert.1 hb with rfl | hb'
      · exact absurd rfl hab
      · rw [hammingDist_comm]; exact (hc b hb').le
      · exact (hc a ha').le
      · exact hK a ha' b hb' hab)
    rw [card_insert_of_notMem hx] at this
    omega
  calc (g : ℝ) ^ Fintype.card ι * z ^ m = ∑ x : ι → ZMod g, z ^ m := by simp [ZMod.card]
    _ ≤ ∑ x : ι → ZMod g, ∑ a ∈ K, z ^ hammingDist a x := by
        refine sum_le_sum fun x _ => ?_
        obtain ⟨a, ha, hd⟩ := hcov x
        exact (pow_le_pow_of_le_one hz.le hz1 hd).trans
          (single_le_sum (f := fun a => z ^ hammingDist a x) (fun _ _ => by positivity) ha)
    _ = _ := by rw [sum_comm]; simp_rw [sum_pow_hammingDist]; rw [sum_const, nsmul_eq_mul]

lemma choose_mul_pow_le (n k : ℕ) {y : ℝ} (hy : 0 ≤ y) : (n.choose k : ℝ) * y ^ k ≤ (1 + y) ^ n := by
  rcases Nat.lt_or_ge n k with h | h
  · rw [Nat.choose_eq_zero_of_lt h]; simp; positivity
  · rw [add_comm, add_pow]
    have := single_le_sum (s := range (n + 1)) (f := fun m => y ^ m * 1 ^ (n - m) * (n.choose m : ℝ))
      (fun _ _ => by positivity) (mem_range.2 (Nat.lt_succ_of_le h))
    simpa [mul_comm] using this

end DirectedGirth
