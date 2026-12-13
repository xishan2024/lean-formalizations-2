
module

public import BellNoKeyAnalysis
public import BellNoKeyTensor

@[expose] public section
open Matrix
open scoped BigOperators
namespace BellNoKey

/-- Positive-semidefinite Cauchy–Schwarz for the form (x,y) ↦ xᵀ A y. -/
theorem psd_cauchy_schwarz {I : Type*} [Fintype I]
    (A : Matrix I I ℝ) (hA : A.PosSemidef) (x y : I → ℝ) :
    (x ⬝ᵥ A *ᵥ y)^2 ≤ (x ⬝ᵥ A *ᵥ x) * (y ⬝ᵥ A *ᵥ y) := by
  have hcomm : y ⬝ᵥ A *ᵥ x = x ⬝ᵥ A *ᵥ y := by
    simpa using hA.isHermitian.star_dotProduct_mulVec_comm y x
  let q := x ⬝ᵥ A *ᵥ x
  let a := y ⬝ᵥ A *ᵥ y
  let b := x ⬝ᵥ A *ᵥ y
  change b^2 ≤ q * a
  have hq : 0 ≤ q := by simpa [q] using hA.dotProduct_mulVec_nonneg x
  by_cases hz : q = 0
  · have hx : A *ᵥ x = 0 :=
      hA.dotProduct_mulVec_zero_iff.mp (by simpa [q] using hz)
    have hb : b = 0 := by simp [b, ← hcomm, hx]
    simp [hz, hb]
  · have hqp : 0 < q := lt_of_le_of_ne hq (Ne.symm hz)
    have h := hA.dotProduct_mulVec_nonneg (q • y - b • x)
    rw [show star (q • y - b • x) = q • y - b • x by simp] at h
    simp only [Matrix.mulVec_sub, Matrix.mulVec_smul, sub_dotProduct, dotProduct_sub,
      smul_dotProduct, dotProduct_smul, smul_eq_mul, hcomm] at h
    change 0 ≤ q * (q * a - b * b) - b * (q * b - b * q) at h
    have h' : 0 ≤ q * (q * a - b^2) := by convert h using 1 <;> ring
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right h' hqp)

/-- The quadratic form of a label moment is its weighted collision
    expression on an arbitrary direction. -/
theorem gramMoment_quad {I Z : Type*} [Fintype I] [Fintype Z]
    (m : Z → ℝ) (w : Z → I → ℝ) (v : I → ℝ) :
    v ⬝ᵥ gramMoment m w *ᵥ v = ∑ z, m z * (v ⬝ᵥ w z)^2 := by
  simp only [gramMoment, Matrix.sum_mulVec, dotProduct_sum,
    Matrix.smul_mulVec, Matrix.vecMulVec_mulVec, dotProduct_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [dotProduct_comm (w z) v, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
  ring


/-- Matrix-to-scalar bridge for Eq. (7). Matrices F, L, label weights m, u
    are the weighted one-party aggregates for each remote history. The
    common vector hV comes from the block structure; no protocol assumptions
    are used inside this result. -/
theorem comparison_of_matrices {I J Z : Type*} [Fintype I] [Fintype J] [Fintype Z]
    (F L : J → Matrix I I ℝ) (m u : J → Z → ℝ)
    (ell v : I → ℝ) (w : Z → I → ℝ) (g : J → ℝ)
    (hm : ∀ j z, 0 ≤ m j z) (hg : ∀ j, 0 ≤ g j)
    (hz : ∀ z, (∑ j, g j * m j z) = 0 → (∑ j, g j * u j z) = 0)
    (hF : ∀ j, (F j).PosSemidef)
    (hgap : ∀ j, (F j - gramMoment (m j) w).PosSemidef)
    (hL : ∀ j, L j *ᵥ ell = ∑ z, u j z • w z)
    (hV : ∀ j, F j *ᵥ v = L j *ᵥ ell) :
    (∑ j, g j * ((ell ⬝ᵥ L j *ᵥ ell)^2 / (ell ⬝ᵥ F j *ᵥ ell))) ≤
      ∑ z, (∑ j, g j * u j z)^2 / (∑ j, g j * m j z) := by
  let score := fun j => v ⬝ᵥ F j *ᵥ v
  have hform : ∀ j, (∑ z, (v ⬝ᵥ w z) * u j z) = score j := by
    intro j
    unfold score
    rw [hV j, hL j, dotProduct_sum]
    apply Finset.sum_congr rfl
    intro z _
    rw [dotProduct_smul, smul_eq_mul, mul_comm]
  have hform_le : ∀ j, (∑ z, m j z * (v ⬝ᵥ w z)^2) ≤ score j := by
    intro j
    have h := (hgap j).dotProduct_mulVec_nonneg v
    simpa only [star_trivial, Matrix.sub_mulVec, dotProduct_sub, gramMoment_quad,
      sub_nonneg, score] using h
  refine comparison_of_moments (fun z => ∑ j, g j * m j z)
    (fun z => ∑ j, g j * u j z) (fun z => v ⬝ᵥ w z)
    (fun j => ell ⬝ᵥ F j *ᵥ ell) (fun j => ell ⬝ᵥ L j *ᵥ ell)
    g score (fun z => Finset.sum_nonneg fun j _ => mul_nonneg (hg j) (hm j z)) hz
    (fun j => by simpa using (hF j).dotProduct_mulVec_nonneg ell) hg
    (fun j => by simpa [score] using (hF j).dotProduct_mulVec_nonneg v) ?_ ?_ ?_
  · intro j
    rw [← hV j]
    exact psd_cauchy_schwarz (F j) (hF j) ell v
  · calc
      (∑ z, (v ⬝ᵥ w z) * ∑ j, g j * u j z)
          = ∑ j, g j * (∑ z, (v ⬝ᵥ w z) * u j z) := by
            simp only [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun z _ => ?_
            ring
      _ = ∑ j, g j * score j := by simp only [hform]
  · calc
      (∑ z, (∑ j, g j * m j z) * (v ⬝ᵥ w z)^2)
          = ∑ j, g j * (∑ z, m j z * (v ⬝ᵥ w z)^2) := by
            simp only [Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun z _ => ?_
            ring
      _ ≤ ∑ j, g j * score j :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hform_le j) (hg j)

end BellNoKey
end

