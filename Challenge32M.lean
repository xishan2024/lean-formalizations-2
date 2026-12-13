module

public import BellNoKeyTimeline
public import BellNoKeyViolation
public import BellNoKeyResult

@[expose] public section
open scoped BigOperators

namespace BellNoKey

/-- The counterexample is not Bell-local. The same explicit box allows Eve to
    guess Alice's key, at least as well as the squared Alice–Bob agreement,
    for every positive-mass record of a finite adaptive causal replay. -/
def CounterexampleStatement : Prop :=
  (¬ BellLocal counterexampleBehavior) ∧
  ∀ (n : Nat) (Msg K SeedA SeedB : Type) [DecidableEq Msg] [Fintype K] [DecidableEq K]
    [Fintype SeedA] [Fintype SeedB] (P : FiniteAdaptive n Msg K SeedA SeedB)
    (record : List (Bool × Msg)) (k0 : K), 0 < (P.weights record).transcriptMass →
    ∃ g : Copies (Fin 9) n → K,
      ((∑ j, ∑ k, (P.weights record).bobAlice j k * (P.weights record).r k j) /
        (P.weights record).transcriptMass)^2 ≤
      (∑ z, (P.weights record).eveAlice z (g z)) / (P.weights record).transcriptMass

end BellNoKey
end

