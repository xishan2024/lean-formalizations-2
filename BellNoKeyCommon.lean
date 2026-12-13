
module

public import BellNoKeyBlock
public import BellNoKeyRectangular

@[expose] public section
noncomputable section
open Matrix
open scoped BigOperators Kronecker
namespace BellNoKey

variable {A B I Z : Type*} [Fintype A] [Fintype B] [Fintype I] [Fintype Z]
variable {C : Type*} [Fintype C] [DecidableEq C]
variable {U V : C → Type*} [∀ c, Fintype (U c)] [∀ c, Fintype (V c)]
variable [∀ c, DecidableEq (U c)] [∀ c, DecidableEq (V c)]

theorem weighted_separated_repr
    (T : MomentTable (A × B) I Z) (r : (Σ c, U c × V c) ≃ I)
    (L : ∀ a c, Matrix (U c) (U c) ℝ) (R : ∀ b c, Matrix (V c) (V c) ℝ)
    (hrep : ∀ a b, (T.matrix (a,b)).submatrix r r =
      Matrix.blockDiagonal' (fun c => L a c ⊗ₖ R b c))
    (f : A → ℝ) (b : B) :
    (rowMatrix T f b).submatrix r r =
      Matrix.blockDiagonal' (fun c => (∑ a, f a • L a c) ⊗ₖ R b c) := by
  ext i j
  simp only [Matrix.submatrix_apply, rowMatrix, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  have h (a : A) := congrArg (fun M : Matrix (Σ c, U c × V c) (Σ c, U c × V c) ℝ => M i j)
    (hrep a b)
  simp only [Matrix.submatrix_apply] at h
  simp only [h]
  rcases i with ⟨c,i⟩
  rcases j with ⟨c',j⟩
  by_cases hcc : c = c'
  · subst c'
    simp only [Matrix.blockDiagonal'_apply_eq, Matrix.kroneckerMap_apply,
      Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a _
    ring
  · simp [Matrix.blockDiagonal'_apply,hcc]

/-- A common vector for every Bob local history, derived from the actual
    finite block partition and the local positive-definite-or-zero condition. -/
theorem common_of_separated_repr
    (T : MomentTable (A × B) I Z) (r : (Σ c, U c × V c) ≃ I)
    (L : ∀ a c, Matrix (U c) (U c) ℝ) (R : ∀ b c, Matrix (V c) (V c) ℝ)
    (hrep : ∀ a b, (T.matrix (a,b)).submatrix r r =
      Matrix.blockDiagonal' (fun c => L a c ⊗ₖ R b c))
    (hL : ∀ a c, L a c = 0 ∨ (L a c).PosDef)
    (f d : A → ℝ) (hf : ∀ i, 0 ≤ f i) (hd : ∀ i, f i = 0 → d i = 0) :
    ∃ v : I → ℝ, ∀ j, rowMatrix T f j *ᵥ v = rowMatrix T d j *ᵥ T.ell := by
  classical
  let l := T.ell ∘ r
  have he : ∀ c, ∃ v : U c × V c → ℝ, ∀ j,
      ((∑ i, f i • L i c) ⊗ₖ R j c) *ᵥ v =
      ((∑ i, d i • L i c) ⊗ₖ R j c) *ᵥ fun x => l ⟨c,x⟩ := by
    intro c
    exact rectangular_weighted_block (fun i => L i c) (fun j => R j c) f d
      (fun x => l ⟨c,x⟩) hf hd (fun i => hL i c)
  obtain ⟨v,hv⟩ := common_blockDiagonal'_action _ _ l he
  refine ⟨v ∘ r.symm, fun j => ?_⟩
  have h := hv j
  rw [← weighted_separated_repr T r L R hrep f j,
      ← weighted_separated_repr T r L R hrep d j,
      Matrix.submatrix_mulVec_equiv, Matrix.submatrix_mulVec_equiv] at h
  funext x
  simpa [Function.comp_def, l] using congrFun h (r.symm x)

end BellNoKey
end
end

