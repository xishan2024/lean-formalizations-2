
module

public import BellNoKeyResult

@[expose] public section
noncomputable section
open scoped BigOperators
namespace BellNoKey

/-- The only way to read a complete private box history is to request
    a fresh local port. Requests may be selected adaptively and in
    different orders on the two sides. -/
def lookupCopy {I : Type} : (n : Nat) → Copies I n → Fin n → I
  | 0, _, k => Fin.elim0 k
  | n+1, x, k => if h : k.val = 0 then x.1
    else lookupCopy n x.2 ⟨k.val-1, Nat.lt_of_succ_lt_succ
      (lt_of_eq_of_lt (Nat.sub_add_cancel (Nat.pos_of_ne_zero h)) k.isLt)⟩

inductive Action (n : Nat) (Msg Key : Type) where
  | query (index : Fin n) (setting : Bool)
  | send (message : Msg)
  | receive
  | finish (key : Key)

inductive Observation (n : Nat) (Msg : Type) where
  | measured (index : Fin n) (setting output : Bool)
  | sent (message : Msg)
  | received (message : Msg)

/-- Replay one party's causal policy against a proposed public record and
    complete private history.  Rejected paths do not contribute. Padding
    unused ports uses setting zero and ignores their outcomes. -/
def replayLocal {n : Nat} {Msg Key : Type} [DecidableEq Msg]
    (policy : List (Observation n Msg) → Action n Msg Key)
    (side : Bool) (history : Copies (Fin 4) n)
    (fuel : Nat) (seen : List (Observation n Msg))
    (used : List (Fin n)) (record : List (Bool × Msg)) : Option Key :=
  match fuel with
  | fuel+1 =>
    match policy seen with
    | .query i setting =>
      if i ∈ used then none
      else
        let actual := lookupCopy n history i
        if decide (actual.val / 2 = (if setting then 1 else 0)) then
          replayLocal policy side history fuel
            (.measured i setting (actual.val % 2 == 1) :: seen) (i :: used) record
        else none
    | .send message =>
      match record with
      | [] => none
      | (who, actual) :: rest =>
        if who = side ∧ actual = message then
          replayLocal policy side history fuel (.sent message :: seen) used rest
        else none
    | .receive =>
      match record with
      | [] => none
      | (who, message) :: rest =>
        if who = side then none
        else replayLocal policy side history fuel (.received message :: seen) used rest
    | .finish k =>
      if record.isEmpty && (List.finRange n).all (fun i => decide (i ∈ used) ||
        decide ((lookupCopy n history i).val / 2 = 0)) then some k
      else none
  | 0 => none

/-- Independent finite nonnegative private-seed weights. The policy may use the complete
    causal local observations and its seed, but not the remote private
    history. Public messages are authenticated and explicitly ordered. -/
structure FiniteAdaptive (n : Nat) (Msg Key SeedA SeedB : Type) where
  policyA : SeedA → List (Observation n Msg) → Action n Msg Key
  policyB : SeedB → List (Observation n Msg) → Action n Msg Key
  seedA : SeedA → ℝ
  seedB : SeedB → ℝ
  aNonneg : ∀ s, 0 ≤ seedA s
  bNonneg : ∀ s, 0 ≤ seedB s
  fuelA : Nat
  fuelB : Nat

def FiniteAdaptive.weights {n : Nat} {Msg Key SeedA SeedB : Type}
    [DecidableEq Msg] [DecidableEq Key] [Fintype SeedA] [Fintype SeedB]
    (P : FiniteAdaptive n Msg Key SeedA SeedB) (record : List (Bool × Msg)) :
    ReplayWeights n Key where
  l k i := ∑ s, if replayLocal (P.policyA s) false i P.fuelA [] [] record = some k
    then P.seedA s else 0
  r k j := ∑ s, if replayLocal (P.policyB s) true j P.fuelB [] [] record = some k
    then P.seedB s else 0
  lNonneg k i := Finset.sum_nonneg fun s _ => by split; exact P.aNonneg s; exact le_rfl
  rNonneg k j := Finset.sum_nonneg fun s _ => by split; exact P.bNonneg s; exact le_rfl

/-- Total path weight for any fixed padded complete pair of
    local histories, label string, public record, and two output keys.
    The exact attack's weight includes the independent, possibly
    asynchronously queried box responses. -/
def FiniteAdaptive.recordPathMass {n : Nat} {Msg Key SeedA SeedB : Type}
    [DecidableEq Msg] [DecidableEq Key] [Fintype SeedA] [Fintype SeedB]
    (P : FiniteAdaptive n Msg Key SeedA SeedB) (record : List (Bool × Msg))
    (i j : Copies (Fin 4) n) (z : Copies (Fin 9) n) (k l : Key) : ℝ :=
  ∑ s, ∑ t, if
    (decide (replayLocal (P.policyA s) false i P.fuelA [] [] record = some k) &&
     decide (replayLocal (P.policyB t) true j P.fuelB [] [] record = some l))
  then P.seedA s * P.seedB t * (exactHistoryTable n).weights (i,j) z else 0

theorem pathMass_rectangular {n : Nat} {Msg Key SeedA SeedB : Type}
    [DecidableEq Msg] [DecidableEq Key] [Fintype SeedA] [Fintype SeedB]
    (P : FiniteAdaptive n Msg Key SeedA SeedB) (record : List (Bool × Msg))
    (i j : Copies (Fin 4) n) (z : Copies (Fin 9) n) (k l : Key) :
    P.recordPathMass record i j z k l =
      (P.weights record).l k i * (P.weights record).r l j * (exactHistoryTable n).weights (i,j) z := by
  unfold FiniteAdaptive.recordPathMass FiniteAdaptive.weights
  simpa only [decide_eq_true_eq] using
    replay_weights_factor P.seedA P.seedB ((exactHistoryTable n).weights (i,j) z)
      (fun s => decide (replayLocal (P.policyA s) false i P.fuelA [] [] record = some k))
      (fun t => decide (replayLocal (P.policyB t) true j P.fuelB [] [] record = some l))

end BellNoKey
end
end

