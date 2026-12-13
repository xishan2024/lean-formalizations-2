module

public import BellNoKeyProtocol

@[expose] public section
open scoped BigOperators
open Filter
namespace BellNoKey

/-- Every finite public conversation is normalized. On any event of
    positive success probability the same attack works for all records,
    with Eve given the record and the labels. -/
def ProtocolStatement : Prop :=
  ∀ (n : ℕ) (K T : Type) [Fintype K] [DecidableEq K] [Fintype T]
    (P : T → ReplayWeights n K), Conversation (start n) (start n) P →
    (∀ z, (∑ τ, (P τ).eveMass z) = iidLabels n z) ∧ Success.mass P = 1 ∧
    ∀ (A : Finset T) (_k₀ : K), let Q := fun τ : A => P τ.val
    0 < Success.mass Q →
      ∃ g : A × Labels n → K,
        Success.agree Q ^ 2 ≤ (∑ u, Success.law Q (u, g u)) ∧
        (∑ u, Success.law Q (u, g u)) ≤ 1 / (Fintype.card K : ℝ) + Success.tv Q

/-- The exact Bell violation, individual extension and guessing inequality
    for arbitrary nonnegative factors of a successful public record. -/
def CounterexampleStatement : Prop :=
  (¬ BellLocal counterexampleBehavior) ∧
  bellCHSH counterexampleBehavior = ((2 : ℕ) : ℝ) + 1 / ((1500000 : ℕ) : ℝ) ∧
  (∀ i j z, 0 ≤ joint i j z) ∧
  (∀ i j, (∑ z, joint i j z) = counterexampleBehavior i j) ∧
  (∀ x y, (∑ a : Bool, ∑ b : Bool, counterexampleBehavior (port x a) (port y b)) = 1) ∧
  (∀ x y z, (∑ a : Bool, ∑ b : Bool, joint (port x a) (port y b) z) = labelLaw z) ∧
  (∀ x i z, joint (port x false) i z + joint (port x true) i z =
      joint (port false false) i z + joint (port false true) i z ∧
    joint i (port x false) z + joint i (port x true) z =
      joint i (port false false) z + joint i (port false true) z) ∧
  (∀ (n : ℕ) (K : Type) [Fintype K] [DecidableEq K] (P : ReplayWeights n K) (_k₀ : K),
    0 < P.transcriptMass → ∃ g : Labels n → K,
      (P.agreeMass / P.transcriptMass)^2 ≤ (∑ z, P.eveAlice z (g z)) / P.transcriptMass) ∧
  ProtocolStatement ∧
  (∀ {N : ℕ → ℕ} {K T : ℕ → Type}
    [∀ i, Fintype (K i)] [∀ i, DecidableEq (K i)] [∀ i, Fintype (T i)]
    (P : ∀ i, T i → ReplayWeights (N i) (K i)),
    (∀ i, 0 < Success.mass (P i)) → (∀ i, 2 ≤ Fintype.card (K i)) →
    ¬ (Tendsto (fun i => Success.agree (P i)) atTop (nhds 1) ∧
       Tendsto (fun i => Success.tv (P i)) atTop (nhds 0)))

end BellNoKey
end
