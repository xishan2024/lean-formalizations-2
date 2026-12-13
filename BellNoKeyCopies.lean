
module

public import BellNoKeyTensor

@[expose] public section
open Matrix
open scoped Kronecker BigOperators
namespace BellNoKey

/-- The three identities/inequalities in (5), simultaneously in every
    observable cell.  Coordinate vectors for the hidden label are common
    to the entire table. -/
structure MomentTable (E I Z : Type*) [Fintype I] [Fintype Z] where
  ell : I → ℝ
  w : Z → I → ℝ
  weights : E → Z → ℝ
  matrix : E → Matrix I I ℝ
  nonnegative : ∀ e z, 0 ≤ weights e z
  norm : ∀ z, ell ⬝ᵥ w z = 1
  first : ∀ e i, (matrix e *ᵥ ell) i = ∑ z, weights e z * w z i
  gap : ∀ e, (matrix e - gramMoment (weights e) w).PosSemidef

noncomputable def MomentTable.tensor {E F I J Z W : Type*}
    [Fintype I] [Fintype J] [Fintype Z] [Fintype W]
    (A : MomentTable E I Z) (B : MomentTable F J W) :
    MomentTable (E × F) (I × J) (Z × W) where
  ell := productVector A.ell B.ell
  w z := productVector (A.w z.1) (B.w z.2)
  weights e z := A.weights e.1 z.1 * B.weights e.2 z.2
  matrix e := A.matrix e.1 ⊗ₖ B.matrix e.2
  nonnegative e z := mul_nonneg (A.nonnegative e.1 z.1) (B.nonnegative e.2 z.2)
  norm z := by rw [productVector_dot, A.norm, B.norm, mul_one]
  first e := tensor_first_moment _ _ _ _ _ _ _ _ (A.first e.1) (B.first e.2)
  gap e := tensor_gram_gap _ _ _ _ _ _ (A.nonnegative e.1) (B.nonnegative e.2)
    (A.gap e.1) (B.gap e.2)

universe u
def Copies (I : Type u) : Nat → Type u :=
  Nat.rec (motive := fun _ => Type u) PUnit.{u+1} (fun _ tail => I × tail)

instance copiesFintype (I : Type*) [Fintype I] (n : Nat) : Fintype (Copies I n) := by
  induction n with
  | zero => dsimp [Copies]; infer_instance
  | succ n ih =>
      letI := ih
      change Fintype (I × Copies I n)
      infer_instance

noncomputable def MomentTable.empty.{e,i,z} :
    MomentTable PUnit.{e+1} PUnit.{i+1} PUnit.{z+1} where
  ell := fun _ => 1
  w := fun _ _ => 1
  weights := fun _ _ => 1
  matrix := fun _ => Matrix.of fun _ _ => 1
  nonnegative := fun _ _ => zero_le_one
  norm := by intro z; simp [dotProduct]
  first := by intro e i; simp [mulVec, dotProduct]
  gap := by
    intro e
    have h : Matrix.of (fun (_ : PUnit.{i+1}) (_ : PUnit.{i+1}) => (1 : ℝ)) -
      gramMoment (fun (_ : PUnit.{z+1}) => 1) (fun _ _ => 1) = 0 := by
      ext i j
      simp [gramMoment, Matrix.vecMulVec_apply]
    rw [h]
    exact Matrix.PosSemidef.zero

/-- The same certificate conditions are obtained for any number of independent
    copies; no numerical search or new witness is used when adding copies. -/
noncomputable def MomentTable.power {E I Z : Type*} [Fintype I] [Fintype Z]
    (T : MomentTable E I Z) (n : Nat) :
    MomentTable (Copies E n) (Copies I n) (Copies Z n) :=
  match n with
  | 0 => .empty
  | n+1 => @MomentTable.tensor E (Copies E n) I (Copies I n) Z (Copies Z n)
      _ (copiesFintype I n) _ (copiesFintype Z n) T (T.power n)

end BellNoKey
end

