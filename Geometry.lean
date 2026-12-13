module

public import Game
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.SemiringInverse
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

namespace QutritPR

open scoped BigOperators

/-- Integral coordinates in the order with generator `i√2`. -/
abbrev Coordinate := ℤ × ℤ

def coords : Fin 43 → Fin 3 → Coordinate :=
  ![
    ![(-1, 0), (-1, 0), (-1, 0)],
    ![(-1, 0), (-1, 0), (1, 0)],
    ![(-1, 0), (-1, 1), (0, -1)],
    ![(-1, 0), (-1, 1), (0, 1)],
    ![(-1, 0), (0, -1), (-1, 1)],
    ![(-1, 0), (0, -1), (0, 0)],
    ![(-1, 0), (0, -1), (1, -1)],
    ![(-1, 0), (0, 0), (0, -1)],
    ![(-1, 0), (0, 0), (0, 0)],
    ![(-1, 0), (0, 0), (0, 1)],
    ![(-1, 0), (0, 1), (-1, 1)],
    ![(-1, 0), (0, 1), (0, 0)],
    ![(-1, 0), (0, 1), (1, -1)],
    ![(-1, 0), (1, -1), (0, -1)],
    ![(-1, 0), (1, -1), (0, 1)],
    ![(-1, 0), (1, 0), (-1, 0)],
    ![(-1, 0), (1, 0), (1, 0)],
    ![(-1, 1), (-1, 0), (0, -1)],
    ![(-1, 1), (-1, 0), (0, 1)],
    ![(-1, 1), (0, -1), (-1, 0)],
    ![(-1, 1), (0, -1), (1, 0)],
    ![(-1, 1), (0, 1), (-1, 0)],
    ![(-1, 1), (0, 1), (1, 0)],
    ![(-1, 1), (1, 0), (0, -1)],
    ![(-1, 1), (1, 0), (0, 1)],
    ![(0, -1), (-1, 0), (-1, 1)],
    ![(0, -1), (-1, 0), (0, 0)],
    ![(0, -1), (-1, 0), (1, -1)],
    ![(0, -1), (-1, 1), (-1, 0)],
    ![(0, -1), (-1, 1), (1, 0)],
    ![(0, -1), (0, 0), (-1, 0)],
    ![(0, -1), (0, 0), (1, 0)],
    ![(0, -1), (1, -1), (-1, 0)],
    ![(0, -1), (1, -1), (1, 0)],
    ![(0, -1), (1, 0), (-1, 1)],
    ![(0, -1), (1, 0), (0, 0)],
    ![(0, -1), (1, 0), (1, -1)],
    ![(0, 0), (-1, 0), (0, -1)],
    ![(0, 0), (-1, 0), (0, 0)],
    ![(0, 0), (-1, 0), (0, 1)],
    ![(0, 0), (0, -1), (-1, 0)],
    ![(0, 0), (0, -1), (1, 0)],
    ![(0, 0), (0, 0), (-1, 0)]
  ]

/-- The integral Hermitian product on the manuscript's coordinate lattice. -/
def integralInner (v w : Fin 3 → Coordinate) : Coordinate :=
  (∑ i, ((v i).1 * (w i).1 + 2 * (v i).2 * (w i).2),
   ∑ i, ((v i).1 * (w i).2 - (v i).2 * (w i).1))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem positive_sq_length : ∀ r : Fin 43, 0 < (integralInner (coords r) (coords r)).1 := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem basis_integral_orthogonal :
    ∀ (c : Fin 31) (a b : Fin 3), a ≠ b →
      integralInner (coords (ray c a)) (coords (ray c b)) = (0, 0) := by
  decide

/-- The physical complex vectors underlying the ray labels. -/
noncomputable def rayVector (r : Fin 43) (i : Fin 3) : ℂ :=
  ⟨(coords r i).1, Real.sqrt 2 * (coords r i).2⟩

/-- Inner product in the fixed qutrit computational basis. -/
noncomputable def qutritInner (v w : Fin 3 → ℂ) : ℂ :=
  ∑ i, (starRingEnd ℂ) (v i) * w i

private theorem real_part_alignment (v w : Coordinate) :
    ((starRingEnd ℂ) (⟨v.1, Real.sqrt 2 * v.2⟩ : ℂ) *
      (⟨w.1, Real.sqrt 2 * w.2⟩ : ℂ)).re =
      ((v.1 * w.1 + 2 * v.2 * w.2 : ℤ) : ℝ) := by
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, Int.cast_add,
    Int.cast_ofNat, Int.cast_mul]
  have h : Real.sqrt (2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  linear_combination (v.2 : ℝ) * (w.2 : ℝ) * h

private theorem imag_part_alignment (v w : Coordinate) :
    ((starRingEnd ℂ) (⟨v.1, Real.sqrt 2 * v.2⟩ : ℂ) *
      (⟨w.1, Real.sqrt 2 * w.2⟩ : ℂ)).im =
      Real.sqrt 2 * ((v.1 * w.2 - v.2 * w.1 : ℤ) : ℝ) := by
  simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im, Int.cast_sub, Int.cast_mul]
  ring

theorem qutrit_inner_alignment (r s : Fin 43) :
    qutritInner (rayVector r) (rayVector s) =
      ⟨(integralInner (coords r) (coords s)).1,
        Real.sqrt 2 * (integralInner (coords r) (coords s)).2⟩ := by
  apply Complex.ext
  · simp only [qutritInner, rayVector, Complex.re_sum, real_part_alignment, integralInner,
      Int.cast_sum]
  · simp only [qutritInner, rayVector, Complex.im_sum, imag_part_alignment, integralInner,
      Int.cast_sum, Finset.mul_sum]

theorem qutrit_ray_positive (r : Fin 43) :
    0 < (qutritInner (rayVector r) (rayVector r)).re := by
  rw [qutrit_inner_alignment]
  change 0 < ((integralInner (coords r) (coords r)).1 : ℝ)
  exact_mod_cast positive_sq_length r

theorem qutrit_basis_orthogonal (c : Fin 31) (a b : Fin 3) (h : a ≠ b) :
    qutritInner (rayVector (ray c a)) (rayVector (ray c b)) = 0 := by
  rw [qutrit_inner_alignment, basis_integral_orthogonal c a b h]
  apply Complex.ext <;> simp

/-- The squared Euclidean length of the exact ray representative. -/
noncomputable def rayLengthSq (r : Fin 43) : ℝ :=
  (integralInner (coords r) (coords r)).1

theorem rayLengthSq_pos (r : Fin 43) : 0 < rayLengthSq r := by
  unfold rayLengthSq
  exact_mod_cast positive_sq_length r

theorem qutrit_inner_self (r : Fin 43) :
    qutritInner (rayVector r) (rayVector r) = rayLengthSq r := by
  rw [qutrit_inner_alignment]
  have h : (integralInner (coords r) (coords r)).2 = 0 := by
    simp [integralInner, mul_comm]
  rw [h]
  apply Complex.ext <;> simp [rayLengthSq]

/-- The normalized complex ray representative. -/
noncomputable def unitRay (r : Fin 43) (i : Fin 3) : ℂ :=
  rayVector r i / (Real.sqrt (rayLengthSq r) : ℂ)

theorem unit_ray_inner (r s : Fin 43) :
    qutritInner (unitRay r) (unitRay s) =
      qutritInner (rayVector r) (rayVector s) /
        ((Real.sqrt (rayLengthSq r) : ℂ) * (Real.sqrt (rayLengthSq s) : ℂ)) := by
  simp only [unitRay, qutritInner, map_div₀, Complex.conj_ofReal,
    div_mul_div_comm, Finset.sum_div]

theorem unit_ray_self (r : Fin 43) : qutritInner (unitRay r) (unitRay r) = 1 := by
  rw [unit_ray_inner, qutrit_inner_self,
    ← Complex.ofReal_mul, Real.mul_self_sqrt (rayLengthSq_pos r).le, div_self]
  exact Complex.ofReal_ne_zero.mpr (rayLengthSq_pos r).ne'

theorem unit_ray_orthonormal (c : Fin 31) (a b : Fin 3) :
    qutritInner (unitRay (ray c a)) (unitRay (ray c b)) =
      if a = b then 1 else 0 := by
  split
  · rename_i h
    subst b
    exact unit_ray_self _
  · rename_i h
    rw [unit_ray_inner, qutrit_basis_orthogonal c a b h, zero_div]

open scoped Matrix

/-- Columns of the physical basis for one Alice setting, before conjugation. -/
noncomputable def basisColumns (c : Context) : Matrix Outcome Outcome ℂ :=
  fun i j => unitRay (ray c j) i

theorem basis_columns_isometry (c : Context) :
    (basisColumns c)ᴴ * basisColumns c = 1 := by
  ext a b
  rw [Matrix.mul_apply, Matrix.one_apply]
  change qutritInner (unitRay (ray c a)) (unitRay (ray c b)) = _
  exact unit_ray_orthonormal c a b

theorem basis_columns_coisometry (c : Context) :
    basisColumns c * (basisColumns c)ᴴ = 1 :=
  mul_eq_one_comm.mp (basis_columns_isometry c)

/-- Bob's rank-one projection for the yes outcome. -/
noncomputable def rayProjector (r : Ray) : Matrix Outcome Outcome ℂ :=
  fun i j => unitRay r i * (starRingEnd ℂ) (unitRay r j)

/-- Alice's transposed rank-one projection for the selected basis ray. -/
noncomputable def aliceProjector (c : Context) (j : Outcome) : Matrix Outcome Outcome ℂ :=
  (rayProjector (ray c j))ᵀ

theorem ray_projector_hermitian (r : Ray) : (rayProjector r)ᴴ = rayProjector r := by
  ext i j
  simp [rayProjector, Matrix.conjTranspose_apply, mul_comm]

theorem ray_projector_idempotent (r : Ray) : rayProjector r * rayProjector r = rayProjector r := by
  ext i j
  rw [Matrix.mul_apply]
  calc
    _ = unitRay r i * (qutritInner (unitRay r) (unitRay r) *
        (starRingEnd ℂ) (unitRay r j)) := by
      simp only [rayProjector, qutritInner, Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro k _
      ring
    _ = _ := by rw [unit_ray_self, one_mul, rayProjector]

theorem alice_projector_resolution (c : Context) :
    ∑ j, aliceProjector c j = 1 := by
  simp only [aliceProjector, ← Matrix.transpose_sum]
  have h : ∑ j, rayProjector (ray c j) = 1 := by
    rw [← basis_columns_coisometry c]
    ext i j
    simp [rayProjector, basisColumns, Matrix.mul_apply, Matrix.sum_apply]
  rw [h, Matrix.transpose_one]

theorem alice_projector_idempotent (c : Context) (j : Outcome) :
    aliceProjector c j * aliceProjector c j = aliceProjector c j := by
  rw [aliceProjector, ← Matrix.transpose_mul, ray_projector_idempotent]

theorem alice_projector_hermitian (c : Context) (j : Outcome) :
    (aliceProjector c j)ᴴ = aliceProjector c j := by
  ext i k
  simp [aliceProjector, rayProjector, Matrix.conjTranspose_apply, mul_comm]

theorem bob_no_projector_hermitian (r : Ray) :
    (1 - rayProjector r)ᴴ = 1 - rayProjector r := by
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, ray_projector_hermitian]

theorem bob_no_projector_idempotent (r : Ray) :
    (1 - rayProjector r) * (1 - rayProjector r) = 1 - rayProjector r := by
  rw [sub_mul, mul_sub, mul_sub, ray_projector_idempotent]
  simp

/-- The coefficient of each diagonal computational-basis pair in the shared state. -/
noncomputable def entangledCoefficient : ℂ := (1 / Real.sqrt (3 : ℝ) : ℝ)

private theorem entangled_coefficient_conj :
    (starRingEnd ℂ) entangledCoefficient = entangledCoefficient := by
  exact Complex.conj_ofReal _

private theorem entangled_coefficient_sq :
    entangledCoefficient * entangledCoefficient = (1 / 3 : ℂ) := by
  unfold entangledCoefficient
  rw [← Complex.ofReal_mul, ← Complex.ofReal_ofNat 3, ← Complex.ofReal_one,
    ← Complex.ofReal_div]
  congr 1
  rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt (by norm_num)]

/-- The vector of the shared maximally entangled qutrit pair. -/
noncomputable def maxEntangled (i j : Outcome) : ℂ :=
  if i = j then entangledCoefficient else 0

private theorem max_entangled_conj (i j : Outcome) :
    (starRingEnd ℂ) (maxEntangled i j) = maxEntangled i j := by
  unfold maxEntangled
  split <;> simp [entangled_coefficient_conj]

theorem max_entangled_normalized :
    ∑ i, ∑ j, ((starRingEnd ℂ) (maxEntangled i j)) * maxEntangled i j = 1 := by
  have h (i : Outcome) :
      ∑ j, ((starRingEnd ℂ) (maxEntangled i j)) * maxEntangled i j = (1 / 3 : ℂ) := by
    simp only [max_entangled_conj]
    simp [maxEntangled, ite_mul, mul_ite,
      entangled_coefficient_sq, Finset.sum_ite_eq]
  simp only [h, Fin.sum_univ_three]
  norm_num

/-- The Born expectation of a product operator applied to the shared pair. -/
noncomputable def bornExpectation (A B : Matrix Outcome Outcome ℂ) : ℂ :=
  ∑ i, ∑ j, (starRingEnd ℂ) (maxEntangled i j) *
    (∑ k, ∑ l, A i k * B j l * maxEntangled k l)

/-- Direct contraction in the maximally entangled state. -/
theorem born_expectation_contract (A B : Matrix Outcome Outcome ℂ) :
    bornExpectation A B = (∑ i, ∑ k, A i k * B i k) / 3 := by
  have h (i j : Outcome) :
      (∑ k, ∑ l, A i k * B j l * maxEntangled k l) =
        ∑ k, A i k * B j k * entangledCoefficient := by
    apply Finset.sum_congr rfl
    intro k _
    simp [maxEntangled, mul_ite, Finset.sum_ite_eq]
  have h' (i : Outcome) :
      ∑ j, (starRingEnd ℂ) (maxEntangled i j) *
        (∑ k, A i k * B j k * entangledCoefficient) =
      entangledCoefficient * (∑ k, A i k * B i k * entangledCoefficient) := by
    simp only [max_entangled_conj]
    simp [maxEntangled, ite_mul, Finset.sum_ite_eq]
  simp only [bornExpectation, h, h']
  simp only [Finset.mul_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro k _
  calc
    _ = A i k * B i k * (entangledCoefficient * entangledCoefficient) := by ring
    _ = _ := by rw [entangled_coefficient_sq]; ring

theorem born_expectation_sub_right (A B C : Matrix Outcome Outcome ℂ) :
    bornExpectation A (B - C) = bornExpectation A B - bornExpectation A C := by
  simp only [born_expectation_contract, Matrix.sub_apply, mul_sub, Finset.sum_sub_distrib,
    sub_div]

theorem born_expectation_alice_marginal (c : Context) (a : Outcome) :
    bornExpectation (aliceProjector c a) 1 = (1 / 3 : ℂ) := by
  rw [born_expectation_contract]
  have h (i : Outcome) :
      ∑ k, (aliceProjector c a) i k * (1 : Matrix Outcome Outcome ℂ) i k =
        (starRingEnd ℂ) (unitRay (ray c a) i) * unitRay (ray c a) i := by
    simp [Matrix.one_apply, Finset.sum_ite_eq, aliceProjector, rayProjector, mul_comm]
  simp only [h]
  change qutritInner (unitRay (ray c a)) (unitRay (ray c a)) / 3 = _
  rw [unit_ray_self]

theorem born_expectation_ray_test (c : Context) (a j : Outcome) :
    bornExpectation (aliceProjector c a) (rayProjector (ray c j)) =
      if a = j then 1 / 3 else 0 := by
  rw [born_expectation_contract]
  have h :
      (∑ i, ∑ k, (aliceProjector c a) i k * (rayProjector (ray c j)) i k) =
        qutritInner (unitRay (ray c a)) (unitRay (ray c j)) *
        qutritInner (unitRay (ray c j)) (unitRay (ray c a)) := by
    rw [qutritInner, qutritInner, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    change (unitRay _ k * (starRingEnd ℂ) (unitRay _ i)) *
      (unitRay _ i * (starRingEnd ℂ) (unitRay _ k)) = _
    ring
  rw [h, unit_ray_orthonormal, unit_ray_orthonormal]
  by_cases ha : a = j
  · subst j
    simp
  · have hb := Ne.symm ha
    simp [ha, hb]

/-- For each scored incidence, the projective quantum strategy wins with probability one. -/
theorem quantum_incidence_perfect (c : Context) (j : Outcome) :
    (∑ a, (bornExpectation (aliceProjector c a)
      (if a = j then rayProjector (ray c j) else 1 - rayProjector (ray c j))).re) = 1 := by
  have h (a : Outcome) :
      (bornExpectation (aliceProjector c a)
        (if a = j then rayProjector (ray c j) else 1 - rayProjector (ray c j))).re = 1 / 3 := by
    by_cases ha : a = j
    · simp [ha, born_expectation_ray_test]
    · simp [ha, born_expectation_sub_right, born_expectation_alice_marginal,
        born_expectation_ray_test]
  simp only [h, Fin.sum_univ_three]
  norm_num

/-- The uniform average over the 93 scored incidences. -/
noncomputable def quantumWinningProbability : ℝ :=
  (∑ p : Incidence, ∑ a, (bornExpectation (aliceProjector p.1 a)
    (if a = p.2 then rayProjector (ray p.1 p.2) else 1 - rayProjector (ray p.1 p.2))).re) / 93

theorem quantum_value_one : quantumWinningProbability = 1 := by
  simp only [quantumWinningProbability, quantum_incidence_perfect, Finset.sum_const,
    Finset.card_univ, incidence_count, nsmul_eq_mul, Nat.cast_ofNat, mul_one]
  norm_num

/-- A qutrit projective strategy wins at every sampled incidence. The operators
act on either half of the same normalized maximally entangled state. -/
theorem quantum_projective_witness :
    ∃ (A : Context → Outcome → Matrix Outcome Outcome ℂ)
      (B : Ray → Matrix Outcome Outcome ℂ),
      (∀ c, ∑ a, A c a = 1) ∧
      (∀ c a, (A c a)ᴴ = A c a ∧ A c a * A c a = A c a) ∧
      (∀ r, (B r)ᴴ = B r ∧ B r * B r = B r) ∧
      (∀ r, (1 - B r)ᴴ = 1 - B r ∧ (1 - B r) * (1 - B r) = 1 - B r) ∧
      (∀ c j, (∑ a, (bornExpectation (A c a)
        (if a = j then B (ray c j) else 1 - B (ray c j))).re) = 1) :=
  ⟨aliceProjector, rayProjector, alice_projector_resolution,
    fun c a => ⟨alice_projector_hermitian c a, alice_projector_idempotent c a⟩,
    fun r => ⟨ray_projector_hermitian r, ray_projector_idempotent r⟩,
    fun r => ⟨bob_no_projector_hermitian r, bob_no_projector_idempotent r⟩,
    quantum_incidence_perfect⟩

end QutritPR

end
