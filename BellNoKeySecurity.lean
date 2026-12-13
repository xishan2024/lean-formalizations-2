
module

public import BellNoKeyResult

@[expose] public section
noncomputable section
open scoped BigOperators
namespace BellNoKey

/-- Difference on one event is at most total variation.  No relation to
    computational assumptions is used. -/
theorem event_diff_le_TV {X : Type*} [Fintype X]
    (p q : X → ℝ) (ev : X → Bool)
    (heq : (∑ x, p x) = ∑ x, q x) :
    (∑ x, if ev x then p x else 0) - (∑ x, if ev x then q x else 0) ≤
      (∑ x, |p x - q x|) / 2 := by
  have hz : (∑ x, (p x - q x)) = 0 := by rw [Finset.sum_sub_distrib, heq, sub_self]
  calc
    (∑ x, if ev x then p x else 0) - (∑ x, if ev x then q x else 0) =
        ∑ x, ((if ev x then p x else 0) - (if ev x then q x else 0)) := by
      rw [Finset.sum_sub_distrib]
    _ ≤ ∑ x, ((|p x - q x| + (p x - q x)) / 2) := by
      apply Finset.sum_le_sum
      intro x _
      cases h : ev x
      · have hx := neg_abs_le (p x - q x)
        simp only [h, Bool.false_eq_true, if_false, sub_self]
        linarith
      · have hx := le_abs_self (p x - q x)
        simp only [h, if_true]
        linarith
    _ = (∑ x, |p x - q x|) / 2 := by
      rw [← Finset.sum_div, Finset.sum_add_distrib, hz, add_zero]

/-- An Eve guessing rule has ideal success probability 1/|K| when the
    delivered key is uniform and independent of Eve. -/
theorem deterministic_guess_TV {Z K : Type*} [Fintype Z] [Fintype K] [DecidableEq K]
    (p : Z × K → ℝ) (q : Z → ℝ) (g : Z → K)
    (hP : (∑ x, p x) = 1) (hQ : (∑ z, q z) = 1) :
    (∑ z, p (z,g z)) ≤
      1 / (Fintype.card K : ℝ) +
      (∑ x : Z × K, |p x - q x.1 / (Fintype.card K : ℝ)|) / 2 := by
  classical
  by_cases hK : Nonempty K
  · letI := hK
    have hk : (Fintype.card K : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    have hq : (∑ x : Z × K, q x.1 / (Fintype.card K : ℝ)) = 1 := by
      simp only [Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      convert hQ using 1
      apply Finset.sum_congr rfl
      intro z _
      field_simp
    have h := event_diff_le_TV p (fun x => q x.1 / (Fintype.card K : ℝ))
      (fun x => decide (x.2 = g x.1)) (hP.trans hq.symm)
    simp only [Fintype.sum_prod_type, decide_eq_true_eq, Finset.sum_ite_eq',
      Finset.mem_univ, if_true, ← Finset.sum_div, hQ] at h
    rw [Fintype.sum_prod_type]
    linarith
  · letI : IsEmpty K := not_nonempty_iff.mp hK
    have hx : (∑ x : Z × K, p x) = 0 := by simp [Fintype.sum_prod_type]
    linarith

end BellNoKey
end
end

