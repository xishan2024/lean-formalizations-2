
module

public import BellNoKeyLift
public import BellNoKeyBlock
public import Mathlib.LinearAlgebra.Matrix.Notation

@[expose] public section
noncomputable section
open Matrix
open scoped BigOperators Kronecker
namespace BellNoKey

/-- Positive definiteness of a symmetric two-dimensional real factor. -/
theorem two_by_two_positive (a b c : ℝ) (ha : 0 < a) (hc : 0 < a*c-b^2) :
    Matrix.PosDef (!![a,b;b,c] : Matrix (Fin 2) (Fin 2) ℝ) := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ ?_
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply]
  · intro x hx
    have he :
        a * (x 0 * (a*x 0+b*x 1) + x 1 * (b*x 0+c*x 1)) =
        (a*x 0+b*x 1)^2 + (a*c-b^2)*(x 1)^2 := by ring
    have hp : 0 < a * (x 0 * (a*x 0+b*x 1) + x 1 * (b*x 0+c*x 1)) := by
      rw [he]
      by_cases h1 : x 1 = 0
      · have h0 : x 0 ≠ 0 := by
          intro h0
          apply hx
          funext i
          fin_cases i <;> assumption
        simpa [h1] using sq_pos_of_ne_zero (mul_ne_zero (ne_of_gt ha) h0)
      · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos hc (sq_pos_of_ne_zero h1))
    have hp' := pos_of_mul_pos_right hp ha.le
    simpa [Fin.sum_univ_two, dotProduct, mulVec] using hp'

def AliceQ (x : Nat) (a : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  if x = 0 then !![50+43*a,0;0,50-43*a]
  else !![50,43*a;43*a,50]

def BobQ (y : Nat) (b : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let c := if y = 0 then 7*b else -7*b
  !![12+7*b,c;c,12-7*b]

theorem AliceQ_positive (x : Nat) (a : ℝ) (ha : a = -1 ∨ a = 1) :
    (AliceQ x a).PosDef := by
  rcases ha with rfl | rfl <;> by_cases hx : x = 0 <;>
    simp only [AliceQ, hx, if_true, if_false] <;>
    exact two_by_two_positive _ _ _ (by norm_num) (by norm_num)

theorem BobQ_positive (y : Nat) (b : ℝ) (hb : b = -1 ∨ b = 1) :
    (BobQ y b).PosDef := by
  rcases hb with rfl | rfl <;> by_cases hy : y = 0 <;>
    simp only [BobQ, hy, if_true, if_false] <;>
    exact two_by_two_positive _ _ _ (by norm_num) (by norm_num)

end BellNoKey
end
end

