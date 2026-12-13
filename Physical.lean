module

public import Strategy
public import CarryWiring

@[expose] public section

/-! Adaptive independent PR resources and the exact finite failure count. -/

namespace QutritPR
open Wiring

/-- A deterministic wiring with at most k named independent boxes. Different
parties may select different next labels at every branch. A stopped branch
is padded by dummy reads without altering its local output. -/
structure PRWiring (k : Nat) where
  alice : Context → Plan (Fin k) Outcome Finset.univ
  bob : Ray → Plan (Fin k) Bool Finset.univ

def wordIndex (k : Nat) (w : Word k) : Fin (2^k) := ⟨encode w, encode_lt w⟩

def index (k : Nat) : (Fin k → Bool) ≃ Fin (2^k) where
  toFun u := wordIndex k (ofBits k u)
  invFun i := getBit (decode i)
  left_inv u := by funext j; simp [wordIndex, decode_encode]
  right_inv i := by apply Fin.ext; simp [wordIndex, ofBits_getBit, encode_decode]

/-- Using the Alice tape as a uniform atom and the unique compatible Bob tape
as its mate is exactly the product-of-independent-boxes law. -/
def PRWiring.coupled {k : Nat} (W : PRWiring k) : Coupled (2^k) where
  alice c i := (W.alice c).output ((index k).symm i)
  bob r i := (W.bob r).output ((index k).symm i)
  couple c r := (index k).symm.trans ((replyEquiv (W.alice c) (W.bob r)).trans (index k))

noncomputable def optimalWiring (k : Nat) : PRWiring k where
  alice c := carryAlice k (x c) (fun w => localAlice k c (wordIndex k w))
  bob r := carryBob k (y r) (fun w => localBob k r (wordIndex k w))

theorem Coupled.eq_of_fields {m : Nat} (a b : Coupled m)
    (ha : a.alice = b.alice) (hb : a.bob = b.bob) (hc : a.couple = b.couple) : a = b := by
  cases a; cases b; simp_all

theorem optimalWiring_coupled (k : Nat) : (optimalWiring k).coupled = attaining k := by
  apply Coupled.eq_of_fields
  · funext c i
    change (carryAlice k (x c) (fun w => localAlice k c (wordIndex k w))).output
      ((index k).symm i) = localAlice k c i
    rw [carryAlice_output]
    exact congrArg (localAlice k c) ((index k).apply_symm_apply i)
  · funext r i
    change (carryBob k (y r) (fun w => localBob k r (wordIndex k w))).output
      ((index k).symm i) = localBob k r i
    rw [carryBob_output]
    exact congrArg (localBob k r) ((index k).apply_symm_apply i)
  · funext c r
    apply Equiv.ext
    intro i
    apply Fin.ext
    change _ = (rotation k c r i).val
    rw [rotation_value]
    let a := (optimalWiring k).alice c
    let b := (optimalWiring k).bob r
    let u := (index k).symm i
    let v := replyEquiv a b u
    have hc : Compatible a b u v := (compatible_right_iff a b u v).mpr rfl
    have hu : encode (ofBits k u) = i.val :=
      congrArg Fin.val ((index k).apply_symm_apply i)
    have he := carry_compatible_encode k (x c) (y r)
      (fun w => localAlice k c (wordIndex k w)) (fun w => localBob k r (wordIndex k w)) u v hc
    change encode (ofBits k v) = _
    rw [he, hu]
    rfl

theorem everyWiringLoses (k : Nat) (W : PRWiring k) :
    1 ≤ lossCount W.coupled := loss_ge_one k W.coupled

theorem anOptimalWiring (k : Nat) : lossCount (optimalWiring k).coupled = 1 := by
  rw [optimalWiring_coupled, attaining_loss]

/-- The sharp minimum number of losing question/tape combinations is one. -/
theorem exactAdmissibleLoss (k : Nat) :
    IsLeast (Set.range (fun W : PRWiring k => lossCount W.coupled)) 1 := by
  constructor
  · exact ⟨optimalWiring k, anOptimalWiring k⟩
  · rintro _ ⟨W,rfl⟩
    exact everyWiringLoses k W

end QutritPR

end
