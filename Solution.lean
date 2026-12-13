module

public import BellValue

/-!
# Exact binary PR box cost of the explicit qutrit incidence game

The referee samples one of the 93 context–ray incidences uniformly. Alice
selects a slot in her three-outcome context; Bob reports whether his ray was
selected. The named winning probability is computed by the projective Born
formula on a maximally entangled pair of qutrits.

A wiring may query each of the k independent boxes once on each side, in an
adaptive, party-specific order. Stopping early only pads the transcript, and
the seed law is arbitrary with measurable seed-conditioned score. The score is the uniform
game average with the product PR law; for these binary PR resources this law
is uniform on the compatible transcripts.
-/

@[expose] public section
open MeasureTheory
open scoped BigOperators Matrix

namespace QutritPR.Palomar

/-- The same finite game has quantum value one and exact adaptive PR value
1 - 1/(93·2^k) for every budget k, for measurable mixtures of wirings. -/
theorem exactQutritPRValue :
    quantumWinningProbability = 1 ∧
      (∀ k : Nat, IsGreatest (Set.range (fun W : PRWiring k => score W))
        (1 - 1 / (93 * (2^k : Nat)))) ∧
      (∀ (k : Nat) (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω)
        [IsProbabilityMeasure μ] (W : Ω → PRWiring k),
        Measurable (fun ω => score (W ω)) →
        randomizedScore μ W ≤ 1 - 1 / (93 * (2^k : Nat))) := by
  exact exact_qutrit_pr_value

/-- A normalized maximally entangled qutrit state and local projective
measurements realize the unit quantum score in the stated game. -/
theorem perfectQutritProjectiveStrategy :
    (∑ i, ∑ j, ((starRingEnd ℂ) (maxEntangled i j)) * maxEntangled i j = 1) ∧
    ∃ (A : Context → Outcome → Matrix Outcome Outcome ℂ)
      (B : Ray → Matrix Outcome Outcome ℂ),
      (∀ c, ∑ a, A c a = 1) ∧
      (∀ c a, (A c a)ᴴ = A c a ∧ A c a * A c a = A c a) ∧
      (∀ r, (B r)ᴴ = B r ∧ B r * B r = B r) ∧
      (∀ r, (1 - B r)ᴴ = 1 - B r ∧ (1 - B r) * (1 - B r) = 1 - B r) ∧
      (∀ c j, (∑ a, (bornExpectation (A c a)
        (if a = j then B (ray c j) else 1 - B (ray c j))).re) = 1) := by
  exact ⟨max_entangled_normalized, quantum_projective_witness⟩

end QutritPR.Palomar
end
