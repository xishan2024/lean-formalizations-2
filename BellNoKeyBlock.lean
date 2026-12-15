
module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Data.Matrix.Block

@[expose] public section
open Matrix
open scoped Kronecker BigOperators
namespace BellNoKey

/-- Equation (6) on one tensor block. Only the zero and nonsingular cases
    are needed for the explicit Bell certificate (each local factor is
    zero or positive definite, independently of the remote history). -/
theorem common_vector_on_block {U V J : Type*}
    [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
    (F L : Matrix U U ℝ) (B : J → Matrix V V ℝ) (l : U × V → ℝ)
    (h : (F = 0 ∧ L = 0) ∨ IsUnit F.det) :
    ∃ v : U × V → ℝ, ∀ j, (F ⊗ₖ B j) *ᵥ v = (L ⊗ₖ B j) *ᵥ l := by
  rcases h with ⟨rfl, rfl⟩ | hF
  · exact ⟨0, by intro j; simp⟩
  · refine ⟨((F⁻¹ * L) ⊗ₖ (1 : Matrix V V ℝ)) *ᵥ l, fun j => ?_⟩
    rw [Matrix.mulVec_mulVec, ← Matrix.mul_kronecker_mul,
      F.mul_nonsing_inv_cancel_left L hF, Matrix.mul_one]


/-- A weighted sum of zero or positive-definite factors is nonsingular if all
    weights are nonnegative and at least one nonzero factor has positive weight. Otherwise the sum with
    any coefficients supported on the same histories is also zero. -/
theorem nonnegative_weighted_block_cases {I U : Type*} [Fintype I] [Fintype U]
    [DecidableEq U]
    (A : I → Matrix U U ℝ) (f d : I → ℝ)
    (hf : ∀ i, 0 ≤ f i) (hd : ∀ i, f i = 0 → d i = 0)
    (hA : ∀ i, A i = 0 ∨ (A i).PosDef) :
    ((∑ i, f i • A i) = 0 ∧ (∑ i, d i • A i) = 0) ∨
      IsUnit (∑ i, f i • A i).det := by
  classical
  by_cases h : ∃ i, 0 < f i ∧ A i ≠ 0
  · obtain ⟨i, hfi, hai⟩ := h
    have hp := (hA i).resolve_left hai
    have hsingle : (f i • A i).PosDef := by
      apply Matrix.PosDef.of_dotProduct_mulVec_pos (hp.posSemidef.smul hfi.le).isHermitian
      intro x hx
      have hx' := hp.dotProduct_mulVec_pos hx
      simpa only [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] using mul_pos hfi hx'
    have hall : ∀ j, (f j • A j).PosSemidef := by
      intro j
      rcases hA j with h0 | hp
      · rw [h0, smul_zero]
        exact Matrix.PosSemidef.zero
      · exact hp.posSemidef.smul (hf j)
    have hsum : (∑ j, f j • A j).PosDef := by
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
      exact Matrix.PosDef.posSemidef_add (Matrix.posSemidef_sum _ (fun j _ => hall j)) hsingle
    exact Or.inr <| (hsum.posSemidef.posDef_iff_det_ne_zero.mp hsum).isUnit
  · apply Or.inl
    constructor <;> apply Finset.sum_eq_zero <;> intro i _
    · by_cases hfi : f i = 0
      · simp [hfi]
      · have ha : A i = 0 := by
          by_contra hn
          exact h ⟨i, lt_of_le_of_ne (hf i) (Ne.symm hfi), hn⟩
        simp [ha]
    · by_cases hfi : f i = 0
      · simp [hd i hfi]
      · have ha : A i = 0 := by
          by_contra hn
          exact h ⟨i, lt_of_le_of_ne (hf i) (Ne.symm hfi), hn⟩
        simp [ha]

/-- The common test vector for a single product block built from actual
    supported and unsupported local histories. -/
theorem rectangular_weighted_block {I U V J : Type*}
    [Fintype I] [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
    (A : I → Matrix U U ℝ) (B : J → Matrix V V ℝ)
    (f d : I → ℝ) (l : U × V → ℝ)
    (hf : ∀ i, 0 ≤ f i) (hd : ∀ i, f i = 0 → d i = 0)
    (hA : ∀ i, A i = 0 ∨ (A i).PosDef) :
    ∃ v : U × V → ℝ, ∀ j, ((∑ i, f i • A i) ⊗ₖ B j) *ᵥ v =
      ((∑ i, d i • A i) ⊗ₖ B j) *ᵥ l := by
  exact common_vector_on_block _ _ _ _ (nonnegative_weighted_block_cases A f d hf hd hA)


/-- Applying a dependent block-diagonal matrix evaluates the indicated
    block on the restriction of the vector to that block. -/
theorem blockDiagonal'_action {A : Type*} [Fintype A] [DecidableEq A]
    {S : A → Type*} [∀ a, Fintype (S a)]
    (M : ∀ a, Matrix (S a) (S a) ℝ) (v : (Σ a, S a) → ℝ)
    (a : A) (i : S a) :
    (Matrix.blockDiagonal' M *ᵥ v) ⟨a,i⟩ = (M a *ᵥ fun k => v ⟨a,k⟩) i := by
  classical
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sigma]
  refine (Finset.sum_eq_single a ?_ ?_).trans ?_
  · intro b _ hb
    apply Finset.sum_eq_zero
    intro j _
    rw [Matrix.blockDiagonal'_apply_ne M i j (Ne.symm hb), zero_mul]
  · simp
  · simp [Matrix.blockDiagonal'_apply_eq]

/-- Glue independent block solutions into one vector for all remote histories. -/
theorem common_blockDiagonal'_action {A J : Type*} [Fintype A] [DecidableEq A]
    {S : A → Type*} [∀ a, Fintype (S a)]
    (F L : ∀ a, J → Matrix (S a) (S a) ℝ)
    (l : (Σ a, S a) → ℝ)
    (h : ∀ a, ∃ v : S a → ℝ, ∀ j, F a j *ᵥ v = L a j *ᵥ fun i => l ⟨a,i⟩) :
    ∃ v : (Σ a, S a) → ℝ, ∀ j,
      Matrix.blockDiagonal' (fun a => F a j) *ᵥ v =
      Matrix.blockDiagonal' (fun a => L a j) *ᵥ l := by
  classical
  choose v hv using h
  refine ⟨fun s => v s.1 s.2, fun j => ?_⟩
  funext s
  rcases s with ⟨a,i⟩
  rw [blockDiagonal'_action, blockDiagonal'_action]
  exact congrFun (hv a j) i


/-- Reassociate a pair of separated block indices so that factors belonging
    to each party are adjacent. -/
def regroupSeparated {A B : Type*} (U V : A → Type*) (X Y : B → Type*) :
    (Σ c : A × B, (U c.1 × X c.2) × (V c.1 × Y c.2)) ≃
      ((Σ a, U a × V a) × (Σ b, X b × Y b)) where
  toFun i := (⟨i.1.1, i.2.1.1, i.2.2.1⟩, ⟨i.1.2, i.2.1.2, i.2.2.2⟩)
  invFun i := ⟨(i.1.1, i.2.1), (i.1.2.1, i.2.2.1), (i.1.2.2, i.2.2.2)⟩
  left_inv := by rintro ⟨⟨a,b⟩,⟨⟨i,k⟩,⟨j,l⟩⟩⟩; rfl
  right_inv := by rintro ⟨⟨a,i,j⟩,⟨b,k,l⟩⟩; rfl

/-- Taking a Kronecker product of separated block matrices keeps the
    product-block structure after regrouping. -/
theorem regroup_block_kronecker {A B : Type*} [DecidableEq A] [DecidableEq B]
    {U V : A → Type*} {X Y : B → Type*}
    (L : ∀ a, Matrix (U a) (U a) ℝ) (R : ∀ a, Matrix (V a) (V a) ℝ)
    (P : ∀ b, Matrix (X b) (X b) ℝ) (Q : ∀ b, Matrix (Y b) (Y b) ℝ) :
    ((Matrix.blockDiagonal' (fun a => L a ⊗ₖ R a)) ⊗ₖ
      (Matrix.blockDiagonal' (fun b => P b ⊗ₖ Q b))).submatrix
        (regroupSeparated U V X Y) (regroupSeparated U V X Y) =
      Matrix.blockDiagonal' (fun c : A × B => (L c.1 ⊗ₖ P c.2) ⊗ₖ (R c.1 ⊗ₖ Q c.2)) := by
  ext i j
  rcases i with ⟨⟨a,b⟩,⟨l,p⟩,⟨r,q⟩⟩
  rcases j with ⟨⟨a',b'⟩,⟨l',p'⟩,⟨r',q'⟩⟩
  simp only [Matrix.submatrix_apply, regroupSeparated, Equiv.coe_fn_mk, Matrix.kroneckerMap_apply]
  by_cases ha : a = a'
  · subst a'
    by_cases hb : b = b'
    · subst b'
      simp only [Matrix.blockDiagonal'_apply_eq, Matrix.kroneckerMap_apply]
      ring
    · have hpair : (a,b) ≠ (a,b') := fun he => hb (congrArg Prod.snd he)
      rw [Matrix.blockDiagonal'_apply_ne _ _ _ hb, Matrix.blockDiagonal'_apply_ne _ _ _ hpair]
      simp
  · have hpair : (a,b) ≠ (a',b') := fun he => ha (congrArg Prod.fst he)
    rw [Matrix.blockDiagonal'_apply_ne _ _ _ ha, Matrix.blockDiagonal'_apply_ne _ _ _ hpair]
    simp

end BellNoKey
end

