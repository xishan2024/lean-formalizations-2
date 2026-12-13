module

public import BellNoKeyAdaptive

@[expose] public section
noncomputable section
open scoped BigOperators
namespace BellNoKey

/-- The exact multi-copy table assigns the product of the individual
    joint probabilities for each full input/output and Eve label history. -/
def singlePathWeights : (n : Nat) → Copies (Fin 4) n → Copies (Fin 4) n →
    Copies (Fin 9) n → List ℝ
  | 0, _, _, _ => []
  | n+1, a,b,z => actualWeights (inputCell a.1 b.1) z.1 ::
      singlePathWeights n a.2 b.2 z.2

theorem exactHistoryWeight_product :
    ∀ (n : Nat) (a b : Copies (Fin 4) n) (z : Copies (Fin 9) n),
      (exactHistoryTable n).weights (a,b) z = (singlePathWeights n a b z).prod := by
  intro n
  induction n with
  | zero => intro a b z; rfl
  | succ n ih =>
    intro a b z
    change actualWeights (inputCell a.1 b.1) z.1 * (exactHistoryTable n).weights (a.2,b.2) z.2 =
      actualWeights (inputCell a.1 b.1) z.1 * (singlePathWeights n a.2 b.2 z.2).prod
    rw [ih]

/-- For any chronological interleaving of one marginal and its partner
    conditional at each port, the product equals the joint port-product.
    Reading a label first, or including it in the first-side marginal,
    simply changes the factorization per port. -/
theorem chronological_weight {N : Type*} [Fintype N]
    (joint first : N → ℝ) (hj : ∀ i, 0 ≤ joint i) (hm : ∀ i, joint i ≤ first i)
    (timeline : Multiset ℝ)
    (h : timeline =
      ((Finset.univ.val).map first) + (Finset.univ.val.map (fun i => joint i / first i))) :
    timeline.prod = ∏ i, joint i := by
  rw [h, Multiset.prod_add]
  change (∏ i, first i) * (∏ i, joint i / first i) = ∏ i, joint i
  rw [← Finset.prod_mul_distrib]
  exact sequential_product_weight joint first hj hm

end BellNoKey
end
end

