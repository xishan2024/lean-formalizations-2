
module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

@[expose] public section
open scoped BigOperators
namespace BellNoKey

/-- The elementary variational inequality used in the comparison of the
    two collision scores. Division at zero uses Lean's totalized division. -/
theorem quadratic_minorant (q u b : ℝ) (hq : 0 ≤ q) (hz : q = 0 → u = 0) :
    2 * b * u - q * b ^ 2 ≤ u ^ 2 / q := by
  by_cases h : q = 0
  · rw [hz h, h]
    simp
  · apply (le_div_iff₀ (lt_of_le_of_ne hq (Ne.symm h))).2
    nlinarith [sq_nonneg (u - q * b)]

/-- Scalar end of (7), independently of how the common test vector was built.
    qZ/uZ are the label weights and weighted payoff; qJ/uJ are their Bob-history
    counterparts. The supplied moment identities are precisely the matrix inputs. -/
theorem comparison_of_moments {Z J : Type*} [Fintype Z] [Fintype J]
    (qZ uZ b : Z → ℝ) (qJ uJ g a : J → ℝ)
    (hqZ : ∀ z, 0 ≤ qZ z) (hzZ : ∀ z, qZ z = 0 → uZ z = 0)
    (hqJ : ∀ j, 0 ≤ qJ j) (hg : ∀ j, 0 ≤ g j) (ha : ∀ j, 0 ≤ a j)
    (hCS : ∀ j, uJ j ^ 2 ≤ qJ j * a j)
    (hmom : (∑ z, b z * uZ z) = ∑ j, g j * a j)
    (hdom : (∑ z, qZ z * b z ^ 2) ≤ ∑ j, g j * a j) :
    (∑ j, g j * (uJ j ^ 2 / qJ j)) ≤ ∑ z, uZ z ^ 2 / qZ z := by
  have hj : ∀ j, uJ j ^ 2 / qJ j ≤ a j := by
    intro j
    by_cases h : qJ j = 0
    · rw [h, div_zero]
      exact ha j
    · exact (div_le_iff₀ (lt_of_le_of_ne (hqJ j) (Ne.symm h))).2
        (by simpa [mul_comm] using hCS j)
  calc
    (∑ j, g j * (uJ j ^ 2 / qJ j)) ≤ ∑ j, g j * a j :=
      Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hj j) (hg j)
    _ ≤ 2 * (∑ z, b z * uZ z) - ∑ z, qZ z * b z ^ 2 := by
      rw [hmom]
      linarith
    _ = ∑ z, (2 * b z * uZ z - qZ z * b z ^ 2) := by
      simp only [Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
    _ ≤ ∑ z, uZ z ^ 2 / qZ z :=
      Finset.sum_le_sum fun z _ => quadratic_minorant _ _ _ (hqZ z) (hzZ z)

/-- On a fixed history, the square of the posterior agreement probability is
    bounded by Alice's collision probability. Bob may randomize independently on that history. -/
theorem agreement_history {K : Type*} [Fintype K] (p q : K → ℝ)
    (hq : ∀ k, 0 ≤ q k) (hqsum : (∑ k, q k) = 1) :
    (∑ k, p k * q k) ^ 2 ≤ ∑ k, p k ^ 2 := by
  have hs := Finset.sum_mul_sq_le_sq_mul_sq (s := Finset.univ) p q
  have hq2 : (∑ k, q k ^ 2) ≤ 1 := by
    calc
      (∑ k, q k ^ 2) ≤ (∑ k, q k) ^ 2 :=
        Finset.sum_sq_le_sq_sum_of_nonneg (fun k _ => hq k)
      _ = 1 := by simp [hqsum]
  apply hs.trans
  have hnon : 0 ≤ ∑ k, p k ^ 2 := Finset.sum_nonneg fun k _ => sq_nonneg (p k)
  simpa using (mul_le_mul_of_nonneg_left hq2 hnon)

/-- Taking the average over Bob histories cannot increase the square beyond
    the averaged collision bound. -/
theorem agreement_average {J : Type*} [Fintype J] (g a c : J → ℝ)
    (hg : ∀ j, 0 ≤ g j) (hc : ∀ j, 0 ≤ c j) (hgs : (∑ j, g j) = 1)
    (h : ∀ j, a j ^ 2 ≤ c j) :
    (∑ j, g j * a j) ^ 2 ≤ ∑ j, g j * c j := by
  have hprod : ∀ j ∈ Finset.univ, (g j * a j) ^ 2 ≤ g j * (g j * c j) := by
    intro j _
    nlinarith [mul_le_mul_of_nonneg_left (h j) (sq_nonneg (g j))]
  simpa [hgs] using
    Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (s := Finset.univ)
      (fun j _ => hg j) (fun j _ => mul_nonneg (hg j) (hc j)) hprod

/-- The maximum probability of a normalized posterior upper-bounds
    its collision score. A maximizing key may be supplied by finite search. -/
theorem collision_le_bestGuess {K : Type*} [Fintype K] (p : K → ℝ) (best : ℝ)
    (hp : ∀ k, 0 ≤ p k) (hs : (∑ k, p k) = 1) (hb : ∀ k, p k ≤ best) :
    (∑ k, p k ^ 2) ≤ best := by
  calc
    (∑ k, p k ^ 2) ≤ ∑ k, best * p k := Finset.sum_le_sum fun k _ => by
      simpa [pow_two] using mul_le_mul_of_nonneg_right (hb k) (hp k)
    _ = best := by rw [← Finset.mul_sum, hs, mul_one]

/-- Rectangular local replay on a fixed transcript: two independent local
    seeds, a boxed behavior factor, and local playback indicators. -/
theorem replay_weights_factor {A B : Type*} [Fintype A] [Fintype B]
    (μ : A → ℝ) (ν : B → ℝ) (box : ℝ)
    (acceptA : A → Bool) (acceptB : B → Bool) :
    (∑ a, ∑ b, if acceptA a && acceptB b then μ a * ν b * box else 0) =
      (∑ a, if acceptA a then μ a else 0) *
      (∑ b, if acceptB b then ν b else 0) * box := by
  simp only [Finset.sum_mul, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  cases ha : acceptA a <;> cases hb : acceptB b <;>
    simp [ha, hb]


/-- For one box queried from either side first, sequential sampling by its
    marginal and conditional probability gives the original joint mass. This is
    the elementary chronological step when combining asynchronous transcripts. -/
theorem sequential_pair_weight (joint marginal : ℝ) (hj : 0 ≤ joint)
    (hm : joint ≤ marginal) : marginal * (joint / marginal) = joint := by
  by_cases h : marginal = 0
  · rw [h] at hm
    have hzero : joint = 0 := le_antisymm hm hj
    simp [h, hzero]
  · field_simp

/-- Applying the independent marginal–conditional pairing on each used box
    gives the product joint weight, regardless of which marginal was used first. -/
theorem sequential_product_weight {N : Type*} [Fintype N] (joint first : N → ℝ)
    (hj : ∀ n, 0 ≤ joint n) (hn : ∀ n, joint n ≤ first n) :
    (∏ n, first n * (joint n / first n)) = ∏ n, joint n := by
  refine Finset.prod_congr rfl fun n _ => ?_
  exact sequential_pair_weight _ _ (hj n) (hn n)


/-- Once the fixed local replay weights factor as a rectangle, the
    two local key laws are products upon conditioning on both marginals. -/
theorem normalized_rectangle {A B : Type*} [Fintype A] [Fintype B]
    (f : A → ℝ) (g : B → ℝ) (a : A) (b : B) :
    (f a * g b) / ((∑ k, f k) * ∑ l, g l) =
      (f a / ∑ k, f k) * (g b / ∑ l, g l) := by
  rw [div_mul_div_comm]

/-- A uniform key with at least two possible values has an ideal guess
    probability of at most one half;
    any protocol that hopes to agree with small error must fail secrecy. -/
theorem finite_security_gap (agree guess δ pIdeal : ℝ)
    (hLower : agree ^ 2 ≤ guess) (hUpper : guess ≤ pIdeal + δ)
    (hIdeal : pIdeal ≤ 1 / 2) :
    agree ^ 2 - 1 / 2 ≤ δ := by
  linarith


/-- Per-transcript form of (1), once the collision comparison has been
    established.  pA/pB are the two local posterior key laws conditioned on
    Bob's complete history, where they are independent; pE is Alice's key
    posterior conditioned on Eve's label.  No public announcement of inputs
    is part of this lemma. -/
theorem guessing_ge_agreement_sq {J Z K : Type*}
    [Fintype J] [Fintype Z] [Fintype K]
    (gJ : J → ℝ) (gE : Z → ℝ)
    (pA pB : J → K → ℝ) (pE : Z → K → ℝ) (bestE : Z → ℝ)
    (hgJ : ∀ j, 0 ≤ gJ j) (hJsum : (∑ j, gJ j) = 1)
    (hgE : ∀ z, 0 ≤ gE z)
    (hB : ∀ j k, 0 ≤ pB j k) (hBsum : ∀ j, (∑ k, pB j k) = 1)
    (hE : ∀ z k, 0 ≤ pE z k) (hEsum : ∀ z, (∑ k, pE z k) = 1)
    (hbest : ∀ z k, pE z k ≤ bestE z)
    (hcomp : (∑ j, gJ j * ∑ k, pA j k ^ 2) ≤ (∑ z, gE z * ∑ k, pE z k ^ 2)) :
    (∑ j, gJ j * ∑ k, pA j k * pB j k)^2 ≤ ∑ z, gE z * bestE z := by
  have hJ := agreement_average gJ (fun j => ∑ k, pA j k * pB j k)
    (fun j => ∑ k, pA j k ^ 2) hgJ (fun j => Finset.sum_nonneg fun k _ => sq_nonneg _)
    hJsum (fun j => agreement_history (pA j) (pB j) (hB j) (hBsum j))
  refine hJ.trans (hcomp.trans ?_)
  exact Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left
    (collision_le_bestGuess (pE z) (bestE z) (hE z) (hEsum z) (hbest z)) (hgE z)

end BellNoKey
end

