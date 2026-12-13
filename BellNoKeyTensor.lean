
module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Tactic.Ring

@[expose] public section
open scoped BigOperators Kronecker
open Matrix
namespace BellNoKey

def productVector {I J : Type*} (u : I → ℝ) (v : J → ℝ) : I × J → ℝ :=
  fun i => u i.1 * v i.2

def gramMoment {K I : Type*} [Fintype K] (m : K → ℝ) (w : K → I → ℝ) :
    Matrix I I ℝ := ∑ k, m k • vecMulVec (w k) (w k)

theorem gramMoment_psd {K I : Type*} [Fintype K] [Fintype I]
    (m : K → ℝ) (w : K → I → ℝ) (hm : ∀ k, 0 ≤ m k) :
    (gramMoment m w).PosSemidef := by
  unfold gramMoment
  apply Matrix.posSemidef_sum
  intro k _
  have hk : (vecMulVec (w k) (w k)).PosSemidef := by simpa using Matrix.posSemidef_vecMulVec_self_star (w k)
  exact hk.smul (hm k)

/-- Order monotonicity needed in tensoring the finite certificates. -/
theorem kronecker_gap_psd {I J : Type*} [Fintype I] [Fintype J]
    (A B : Matrix I I ℝ) (C D : Matrix J J ℝ)
    (hB : B.PosSemidef) (hD : D.PosSemidef)
    (hAB : (A - B).PosSemidef) (hCD : (C - D).PosSemidef) :
    (A ⊗ₖ C - B ⊗ₖ D).PosSemidef := by
  have hC : C.PosSemidef := by simpa using hCD.add hD
  have h := (hAB.kronecker hC).add (hB.kronecker hCD)
  convert h using 1
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.kroneckerMap_apply]
  ring

/-- Gram moments tensor exactly under independent labels. -/
theorem gramMoment_product {I J U V : Type*} [Fintype U] [Fintype V]
    (m : U → ℝ) (n : V → ℝ) (u : U → I → ℝ) (v : V → J → ℝ) :
    gramMoment (fun uv : U × V => m uv.1 * n uv.2)
      (fun uv => productVector (u uv.1) (v uv.2)) =
      gramMoment m u ⊗ₖ gramMoment n v := by
  ext i j
  simp only [gramMoment, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.vecMulVec_apply, Matrix.kroneckerMap_apply, productVector,
    Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

/-- Tensoring two PSD domination conditions preserves the PSD condition
    used in (5). -/
theorem tensor_gram_gap {I J U V : Type*} [Fintype I] [Fintype J]
    [Fintype U] [Fintype V]
    (D : Matrix I I ℝ) (E : Matrix J J ℝ)
    (m : U → ℝ) (n : V → ℝ) (u : U → I → ℝ) (v : V → J → ℝ)
    (hm : ∀ z, 0 ≤ m z) (hn : ∀ z, 0 ≤ n z)
    (hD : (D - gramMoment m u).PosSemidef)
    (hE : (E - gramMoment n v).PosSemidef) :
    (D ⊗ₖ E - gramMoment (fun uv : U × V => m uv.1 * n uv.2)
      (fun uv => productVector (u uv.1) (v uv.2))).PosSemidef := by
  rw [gramMoment_product m n u v]
  exact kronecker_gap_psd D (gramMoment m u) E (gramMoment n v)
    (gramMoment_psd m u hm) (gramMoment_psd n v hn) hD hE


/-- Tensoring the witness directions preserves their normalizations. -/
theorem productVector_dot {I J : Type*} [Fintype I] [Fintype J]
    (a b : I → ℝ) (c d : J → ℝ) :
    productVector a c ⬝ᵥ productVector b d = (a ⬝ᵥ b) * (c ⬝ᵥ d) := by
  simp only [dotProduct, productVector, Fintype.sum_prod_type, Finset.sum_mul,
    Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Matrix action commutes with the product-vector construction. -/
theorem productVector_mulVec {I J : Type*} [Fintype I] [Fintype J]
    (D : Matrix I I ℝ) (E : Matrix J J ℝ) (a : I → ℝ) (b : J → ℝ) :
    (D ⊗ₖ E) *ᵥ productVector a b = productVector (D *ᵥ a) (E *ᵥ b) := by
  ext i
  simp only [Matrix.mulVec, dotProduct, productVector, Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply, Finset.sum_mul, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  ring

/-- The moment-vector identity in (5) also tensorizes. -/
theorem tensor_first_moment {I J U V : Type*} [Fintype I] [Fintype J]
    [Fintype U] [Fintype V]
    (D : Matrix I I ℝ) (E : Matrix J J ℝ)
    (a : I → ℝ) (b : J → ℝ)
    (m : U → ℝ) (n : V → ℝ) (u : U → I → ℝ) (v : V → J → ℝ)
    (hD : ∀ i, (D *ᵥ a) i = ∑ z, m z * u z i)
    (hE : ∀ i, (E *ᵥ b) i = ∑ z, n z * v z i) :
    ∀ i, ((D ⊗ₖ E) *ᵥ productVector a b) i =
      ∑ z : U × V, (m z.1 * n z.2) * productVector (u z.1) (v z.2) i := by
  intro i
  rw [productVector_mulVec]
  simp only [productVector, hD, hE, Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum]
  conv_lhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z _
  apply Finset.sum_congr rfl
  intro t _
  ring

end BellNoKey
end

