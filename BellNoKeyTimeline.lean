module

public import BellNoKeyAdaptive

@[expose] public section
noncomputable section
open scoped BigOperators
namespace BellNoKey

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

