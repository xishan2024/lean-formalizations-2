module

public import BellNoKeyViolation

@[expose] public section
noncomputable section
open scoped BigOperators
namespace BellNoKey

/-- The two outcomes of a fixed setting have consecutive local labels. -/
def port (x a : Bool) : Fin 4 :=
  if x then (if a then 3 else 2) else (if a then 1 else 0)

def joint (i j : Fin 4) (z : Fin 9) : ℝ := actualWeights (inputCell i j) z

def labelLaw (z : Fin 9) : ℝ :=
  ((if z.val = 8 then 24 else 2999997 : Int) : ℝ) / (mDen : ℝ)

theorem joint_behavior (i j : Fin 4) : (∑ z, joint i j z) = counterexampleBehavior i j := by
  have h := exact_all_cell_data (inputCell i j)
  simp only [cellsOK, Bool.and_eq_true] at h
  have hs := beq_iff_eq.mp h.1.1
  rw [summation_eq_sum_fin] at hs
  simp only [joint, actualWeights, counterexampleBehavior, ← Finset.sum_div, ← Int.cast_sum, hs]

/-- Nonsignalling holds separately at each value of Eve's flag. -/
theorem joint_marginals (x : Bool) (i : Fin 4) (z : Fin 9) :
    joint (port x false) i z + joint (port x true) i z = joint 0 i z + joint 1 i z ∧
    joint i (port x false) z + joint i (port x true) z = joint i 0 z + joint i 1 z := by
  have h : ∀ (x : Bool) (i : Fin 4) (z : Fin 9),
      let m := fun a b => mNum (cellAt (inputCell a b)) z
      m (port x false) i + m (port x true) i = m 0 i + m 1 i ∧
      m i (port x false) + m i (port x true) = m i 0 + m i 1 := by decide +kernel
  simp only [joint, actualWeights, ← add_div, ← Int.cast_add, (h x i z).1, (h x i z).2,
    and_self]

theorem joint_label (x y : Bool) (z : Fin 9) :
    (∑ a : Bool, ∑ b : Bool, joint (port x a) (port y b) z) = labelLaw z := by
  have h : ∀ (x y : Bool) (z : Fin 9),
      (∑ a : Bool, ∑ b : Bool, mNum (cellAt (inputCell (port x a) (port y b))) z) =
        (if z.val = 8 then 24 else 2999997) := by decide +kernel
  simp only [joint, actualWeights, labelLaw, ← Finset.sum_div, ← Int.cast_sum, h]

theorem labelLaw_total : (∑ z, labelLaw z) = 1 := by
  have h : (∑ z : Fin 9, (if z.val = 8 then 24 else 2999997 : Int)) = mDen := by decide +kernel
  simp only [labelLaw, ← Finset.sum_div, ← Int.cast_sum, h]
  norm_num [mDen]

theorem behavior_total (x y : Bool) :
    (∑ a : Bool, ∑ b : Bool, counterexampleBehavior (port x a) (port y b)) = 1 := by
  simp only [← joint_behavior]
  conv_lhs =>
    enter [2, a]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  simp only [joint_label, labelLaw_total]

theorem chsh_exact : bellCHSH counterexampleBehavior = 2 + 1 / 1500000 := by
  simp only [bellCHSH, counterexampleBehavior, ← mul_div_assoc, ← Finset.sum_div,
    ← Int.cast_mul, ← Int.cast_sum]
  rw [actual_CHSH_numerator, strictCHSH.1]
  norm_num [mDen]

end BellNoKey
end
end
