
module

public import BellNoKeyCopies
public import BellNoKeyMatrix

@[expose] public section
noncomputable section
open Matrix
open scoped BigOperators
namespace BellNoKey

variable {A B I Z : Type*} [Fintype A] [Fintype B] [Fintype I] [Fintype Z]

def rowMass (T : MomentTable (A × B) I Z) (f : A → ℝ) (j : B) (z : Z) : ℝ :=
  ∑ i, f i * T.weights (i,j) z

def rowMatrix (T : MomentTable (A × B) I Z) (f : A → ℝ) (j : B) : Matrix I I ℝ :=
  ∑ i, f i • T.matrix (i,j)

theorem rowMatrix_first (T : MomentTable (A × B) I Z) (f : A → ℝ) (j : B) :
    rowMatrix T f j *ᵥ T.ell = ∑ z, rowMass T f j z • T.w z := by
  ext l
  simp only [rowMatrix, rowMass, Matrix.sum_mulVec, Finset.sum_apply, Matrix.smul_mulVec,
    Pi.smul_apply, smul_eq_mul, T.first, Finset.mul_sum, Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro z _
  ring

theorem rowMatrix_total (T : MomentTable (A × B) I Z) (f : A → ℝ) (j : B) :
    T.ell ⬝ᵥ rowMatrix T f j *ᵥ T.ell = ∑ z, rowMass T f j z := by
  rw [rowMatrix_first, dotProduct_sum]
  simp [dotProduct_smul, smul_eq_mul, T.norm]

theorem rowMatrix_gap (T : MomentTable (A × B) I Z) (f : A → ℝ)
    (hf : ∀ i, 0 ≤ f i) (j : B) :
    (rowMatrix T f j - gramMoment (rowMass T f j) T.w).PosSemidef := by
  have hP := Matrix.posSemidef_sum Finset.univ
    (fun i _ => (T.gap (i,j)).smul (hf i))
  convert hP using 1
  ext l r
  simp only [rowMatrix, rowMass, gramMoment, Matrix.sub_apply, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply, mul_sub, Finset.sum_sub_distrib,
    Finset.sum_mul, Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro z _
  ring

theorem rowMass_nonnegative (T : MomentTable (A × B) I Z) (f : A → ℝ)
    (hf : ∀ i, 0 ≤ f i) (j : B) (z : Z) :
    0 ≤ rowMass T f j z :=
  Finset.sum_nonneg fun i _ => mul_nonneg (hf i) (T.nonnegative (i,j) z)

theorem weightedRow_zero (T : MomentTable (A × B) I Z) (f d : A → ℝ)
    (g : B → ℝ) (hf : ∀ i, 0 ≤ f i) (hg : ∀ j, 0 ≤ g j)
    (hd : ∀ i, f i = 0 → d i = 0) (z : Z)
    (h : (∑ j, g j * rowMass T f j z) = 0) :
    (∑ j, g j * rowMass T d j z) = 0 := by
  apply Finset.sum_eq_zero
  intro j _
  have hj := (Finset.sum_eq_zero_iff_of_nonneg
    (fun j _ => mul_nonneg (hg j) (rowMass_nonnegative T f hf j z))).mp h j
      (Finset.mem_univ j)
  rcases mul_eq_zero.mp hj with hzero | hj
  · simp [hzero]
  · unfold rowMass at hj ⊢
    suffices (∑ i, d i * T.weights (i,j) z) = 0 by simp [this]
    apply Finset.sum_eq_zero
    intro i _
    have hi := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ => mul_nonneg (hf i) (T.nonnegative (i,j) z))).mp hj i
        (Finset.mem_univ i)
    rcases mul_eq_zero.mp hi with hi | hi
    · simp [hd i hi]
    · simp [hi]

/-- Equation (7) for a moment table with the separated-product common-vector
    condition, nonnegative replay weights f and g, and d vanishing wherever f
    vanishes. -/
theorem rectangular_table_comparison (T : MomentTable (A × B) I Z)
    (f d : A → ℝ) (g : B → ℝ) (hf : ∀ i, 0 ≤ f i) (hg : ∀ j, 0 ≤ g j)
    (hd : ∀ i, f i = 0 → d i = 0)
    (v : I → ℝ) (hv : ∀ j, rowMatrix T f j *ᵥ v = rowMatrix T d j *ᵥ T.ell) :
    (∑ j, g j * ((∑ z, rowMass T d j z)^2 / ∑ z, rowMass T f j z)) ≤
      ∑ z, (∑ j, g j * rowMass T d j z)^2 / (∑ j, g j * rowMass T f j z) := by
  have h := comparison_of_matrices (rowMatrix T f) (rowMatrix T d)
    (rowMass T f) (rowMass T d) T.ell v T.w g (rowMass_nonnegative T f hf) hg
    (weightedRow_zero T f d g hf hg hd)
    (fun j => by 
      have hg' := rowMatrix_gap T f hf j
      have hm := gramMoment_psd (rowMass T f j) T.w (rowMass_nonnegative T f hf j)
      simpa using hg'.add hm)
    (rowMatrix_gap T f hf) (rowMatrix_first T d) hv
  simpa only [rowMatrix_total] using h

end BellNoKey
end
end

