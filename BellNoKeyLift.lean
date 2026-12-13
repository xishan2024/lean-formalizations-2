
module

public import BellNoKeyTyped
public import BellNoKeyCopies
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum

@[expose] public section
open Matrix
open scoped BigOperators
namespace BellNoKey

theorem summation_eq_sum_fin (n : Nat) (f : Nat → Int) :
    summation n f = ∑ i : Fin n, f i := by
  induction n with
  | zero => simp [summation]
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, ← ih]
    simp only [summation, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

noncomputable def actualEll (i : Fin 12) : ℝ := (ellNum i : ℝ) / (ellDen : ℝ)
noncomputable def actualW (z : Fin 9) (i : Fin 12) : ℝ := (wNum z i : ℝ) / (wDen : ℝ)
noncomputable def actualWeights (k : Fin 16) (z : Fin 9) : ℝ :=
  (mNum (cellAt k) z : ℝ) / (mDen : ℝ)
noncomputable def actualD (k : Fin 16) : Matrix (Fin 12) (Fin 12) ℝ :=
  fun i j => (dNum (cellAt k) i j : ℝ) / (dDen : ℝ)

theorem exact_all_cell_data (k : Fin 16) : cellsOK k = true := by
  fin_cases k
  · exact data0
  · exact data1
  · exact data2
  · exact data3
  · exact data4
  · exact data5
  · exact data6
  · exact data7
  · exact data8
  · exact data9
  · exact data10
  · exact data11
  · exact data12
  · exact data13
  · exact data14
  · exact data15

theorem actualWeights_nonnegative (k : Fin 16) (z : Fin 9) :
    0 ≤ actualWeights k z := by
  have h := exact_all_cell_data k
  simp only [cellsOK, Bool.and_eq_true] at h
  have h' := List.all_eq_true.mp h.1.2 z (List.mem_range.mpr z.isLt)
  have hz := of_decide_eq_true (Bool.and_eq_true_iff.mp h').1
  apply div_nonneg
  · exact_mod_cast hz
  · norm_num [mDen]

theorem actualW_norm (z : Fin 9) : actualEll ⬝ᵥ actualW z = 1 := by
  have h := exact_all_cell_data (0 : Fin 16)
  simp only [cellsOK, Bool.and_eq_true] at h
  have h' := List.all_eq_true.mp h.1.2 z (List.mem_range.mpr z.isLt)
  have hz := beq_iff_eq.mp (Bool.and_eq_true_iff.mp h').2
  simp only [dotProduct, actualEll, actualW, div_mul_div_comm, ← Finset.sum_div,
    ← Int.cast_mul, ← Int.cast_sum]
  rw [summation_eq_sum_fin] at hz
  rw [hz]
  norm_num [ellDen, wDen]

theorem actual_first_moment (k : Fin 16) (i : Fin 12) :
    (actualD k *ᵥ actualEll) i = ∑ z, actualWeights k z * actualW z i := by
  have h := exact_all_cell_data k
  simp only [cellsOK, Bool.and_eq_true] at h
  have hi := beq_iff_eq.mp (List.all_eq_true.mp h.2 i (List.mem_range.mpr i.isLt))
  simp only [Matrix.mulVec, dotProduct, actualD, actualEll, actualWeights, actualW,
    div_mul_div_comm, ← Finset.sum_div, ← Int.cast_mul, ← Int.cast_sum]
  apply (div_eq_div_iff (by norm_num [dDen,ellDen]) (by norm_num [mDen,wDen])).2
  simp only [summation_eq_sum_fin] at hi
  exact_mod_cast (by simpa [mul_comm] using hi :
    (∑ j : Fin 12, dNum (cellAt k) i j * ellNum j) * (mDen * wDen) =
      (∑ v : Fin 9, mNum (cellAt k) v * wNum v i) * (dDen * ellDen))

theorem actual_gap (k : Fin 16) :
    (actualD k - gramMoment (actualWeights k) actualW).PosSemidef := by
  let S : ℝ := (mDen : ℝ) * (wDen : ℝ) * (wDen : ℝ) * (dDen : ℝ)
  have hS : 0 < S := by norm_num [S, mDen, wDen, dDen]
  have heq : S • (actualD k - gramMoment (actualWeights k) actualW) =
      integerResidualMatrix k := by
    ext i j
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply, actualD,
      gramMoment, Matrix.sum_apply, actualWeights, actualW, Matrix.vecMulVec_apply,
      div_mul_div_comm, ← Finset.sum_div, integerResidualMatrix, residual, summation_eq_sum_fin, Int.cast_sum, Int.cast_sub,
      Int.cast_mul, S]
    norm_num [mDen, wDen, dDen] <;> ring
  have hs : (S • (actualD k - gramMoment (actualWeights k) actualW)).PosSemidef :=
    heq.symm ▸ exact_all_residuals_posSemidef k
  simpa [smul_smul, inv_mul_cancel₀ (ne_of_gt hS)] using hs.smul (inv_nonneg.mpr hS.le)

/-- The explicit counterexample satisfies all three moment conditions
    simultaneously, as real matrix statements. -/
noncomputable def actualMomentTable : MomentTable (Fin 16) (Fin 12) (Fin 9) where
  ell := actualEll
  w := actualW
  weights := actualWeights
  matrix := actualD
  nonnegative := actualWeights_nonnegative
  norm := actualW_norm
  first := actual_first_moment
  gap := actual_gap


noncomputable def productWeights {E Z : Type*} (m : E → Z → ℝ) :
    (n : Nat) → Copies E n → Copies Z n → ℝ
  | 0, _, _ => 1
  | n+1, e, z => m e.1 z.1 * productWeights m n e.2 z.2

theorem power_weights {E I Z : Type*} [Fintype I] [Fintype Z]
    (T : MomentTable E I Z) (n : Nat) :
    ∀ e z, (T.power n).weights e z = productWeights T.weights n e z := by
  induction n with
  | zero => intro e z; rfl
  | succ n ih =>
    intro e z
    simp [MomentTable.power, MomentTable.tensor, productWeights, ih]

/-- No new positivity certificate is needed on adding independently
    generated copies of the exact attack. -/
theorem explicit_copies_gap (n : Nat) (e : Copies (Fin 16) n) :
    ((actualMomentTable.power n).matrix e - gramMoment
      (productWeights actualWeights n e) (actualMomentTable.power n).w).PosSemidef := by
  have heq : (actualMomentTable.power n).weights e = productWeights actualWeights n e :=
    funext (power_weights actualMomentTable n e)
  rw [← heq]
  exact (actualMomentTable.power n).gap e

end BellNoKey
end

