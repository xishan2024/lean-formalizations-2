module

public import Carry
public import Wiring

@[expose] public section

namespace QutritPR

open Wiring
set_option backward.isDefEq.respectTransparency.types false

def nextState (adaptive x u : Bool) : Bool := if adaptive then x && u else x

def scheduledPlan {Box Out : Type*} [DecidableEq Box] :
    (k : Nat) → (s : Finset Box) →
    (p : Fin k → Box) → Function.Injective p → (∀ j, p j ∈ s) →
    Bool → Bool → (Word k → Out) → Plan Box Out s
  | 0, _, _, _, _, _, _, finish => .stop (finish ())
  | k+1, s, p, hp, hs, adaptive, x, finish =>
    .query (p 0) (hs 0) x (fun u =>
      scheduledPlan k (s.erase (p 0)) (fun j => p j.succ)
        (fun _ _ h => Fin.succ_injective _ (hp h))
        (fun j => Finset.mem_erase.mpr
          ⟨fun e => Fin.succ_ne_zero j (hp e), hs j.succ⟩)
        adaptive (nextState adaptive x u) (fun w => finish (u, w)))

private theorem scheduledPlan_output {Box Out : Type*} [DecidableEq Box] :
    (k : Nat) → (s : Finset Box) → (p : Fin k → Box) → (hp : Function.Injective p) →
    (hs : ∀ j, p j ∈ s) → (adaptive x : Bool) → (finish : Word k → Out) →
    (u : Box → Bool) →
    (scheduledPlan k s p hp hs adaptive x finish).output u =
      finish (ofBits k (fun j => u (p j)))
  | 0, _, _, _, _, _, _, _, _ => rfl
  | k+1, s, p, hp, hs, adaptive, x, finish, u => by
    simp only [scheduledPlan, Plan.output, ofBits]
    rw [scheduledPlan_output]

private theorem scheduledPlan_inputs {Box Out : Type*} [DecidableEq Box] :
    (k : Nat) → (s : Finset Box) → (p : Fin k → Box) → (hp : Function.Injective p) →
    (hs : ∀ j, p j ∈ s) → (adaptive x : Bool) → (finish : Word k → Out) →
    (u : Box → Bool) → (j : Fin k) →
    (scheduledPlan k s p hp hs adaptive x finish).inputs u (p j) =
      if adaptive then aliceInput x (ofBits k (fun j => u (p j))) j else x
  | 0, _, _, _, _, _, _, _, _, j => Fin.elim0 j
  | k+1, s, p, hp, hs, adaptive, x, finish, u, j => by
    refine Fin.cases ?_ (fun i => ?_) j
    · simp [scheduledPlan, Plan.inputs, aliceInput, ofBits, prefixOnes,
        Fin.cases_zero, Bool.and_true, ite_self]
    · have hne : p i.succ ≠ p 0 := fun h => Fin.succ_ne_zero i (hp h)
      simp only [scheduledPlan, Plan.inputs, ite_eq_right hne]
      rw [scheduledPlan_inputs]
      cases adaptive <;> simp [nextState, aliceInput, ofBits, prefixOnes, Bool.and_assoc]

/-- Alice queries the boxes in order, with the running all-ones carry bit. -/
def carryAlice {Out : Type*} (k : Nat) (x : Bool) (finish : Word k → Out) :
    Plan (Fin k) Out Finset.univ :=
  scheduledPlan k Finset.univ id (fun _ _ h => h) (fun _ => Finset.mem_univ _) true x finish

/-- Bob queries the boxes in order, with the constant input bit. -/
def carryBob {Out : Type*} (k : Nat) (y : Bool) (finish : Word k → Out) :
    Plan (Fin k) Out Finset.univ :=
  scheduledPlan k Finset.univ id (fun _ _ h => h) (fun _ => Finset.mem_univ _) false y finish

theorem carryAlice_output {Out : Type*} (k : Nat) (x : Bool)
    (finish : Word k → Out) (u : Fin k → Bool) :
    (carryAlice k x finish).output u = finish (ofBits k u) := by
  simpa [carryAlice] using
    (scheduledPlan_output k Finset.univ id (fun _ _ h => h)
      (fun _ => Finset.mem_univ _) true x finish u)

theorem carryBob_output {Out : Type*} (k : Nat) (y : Bool)
    (finish : Word k → Out) (v : Fin k → Bool) :
    (carryBob k y finish).output v = finish (ofBits k v) := by
  simpa [carryBob] using
    (scheduledPlan_output k Finset.univ id (fun _ _ h => h)
      (fun _ => Finset.mem_univ _) false y finish v)

theorem carryAlice_inputs {Out : Type*} (k : Nat) (x : Bool)
    (finish : Word k → Out) (u : Fin k → Bool) (j : Fin k) :
    (carryAlice k x finish).inputs u j = aliceInput x (ofBits k u) j := by
  simpa [carryAlice] using
    (scheduledPlan_inputs k Finset.univ id (fun _ _ h => h)
      (fun _ => Finset.mem_univ _) true x finish u j)

theorem carryBob_inputs {Out : Type*} (k : Nat) (y : Bool)
    (finish : Word k → Out) (v : Fin k → Bool) (j : Fin k) :
    (carryBob k y finish).inputs v j = y := by
  simpa [carryBob] using
    (scheduledPlan_inputs k Finset.univ id (fun _ _ h => h)
      (fun _ => Finset.mem_univ _) false y finish v j)

/-- Every compatible pair of PR transcripts has the prescribed carry arithmetic. -/
theorem carry_compatible {OutA OutB : Type*} (k : Nat) (x y : Bool)
    (fa : Word k → OutA) (fb : Word k → OutB) (u v : Fin k → Bool)
    (h : Compatible (carryAlice k x fa) (carryBob k y fb) u v) :
    ofBits k v = prCarry x y (ofBits k u) := by
  apply eq_prCarry_of_parity x y
  intro i
  simp only [getBit_ofBits]
  have hi := h i
  rw [carryAlice_inputs, carryBob_inputs] at hi
  generalize (aliceInput x (ofBits k u) i && y) = z at hi ⊢
  cases hu : u i <;> cases hv : v i <;> cases z <;> simp_all

theorem carry_compatible_encode {OutA OutB : Type*} (k : Nat) (x y : Bool)
    (fa : Word k → OutA) (fb : Word k → OutB) (u v : Fin k → Bool)
    (h : Compatible (carryAlice k x fa) (carryBob k y fb) u v) :
    encode (ofBits k v) = (encode (ofBits k u) + bit (x && y)) % 2^k := by
  rw [carry_compatible k x y fa fb u v h, encode_prCarry]


/-- Enumerating uniformly random local tapes is the same as choosing an
integer uniformly from zero through `2^k - 1`. -/
def tapeIndex (k : Nat) : (Fin k → Bool) ≃ Fin (2^k) where
  toFun u := ⟨encode (ofBits k u), encode_lt (ofBits k u)⟩
  invFun t := getBit (decode t)
  left_inv u := by
    funext j
    change getBit (decode ⟨encode (ofBits k u), encode_lt (ofBits k u)⟩) j = u j
    rw [decode_encode, getBit_ofBits]
  right_inv t := by
    apply Fin.ext
    change encode (ofBits k (getBit (decode t))) = t.val
    rw [ofBits_getBit, encode_decode]

@[simp] theorem tapeIndex_val (k : Nat) (u : Fin k → Bool) :
    (tapeIndex k u).val = encode (ofBits k u) := rfl


/-- The two tapes of the actual carry wiring have the required
integer relation, using the uniform enumeration on both sides. -/
theorem carry_reply_index {A B : Type*} (k : Nat) (x y : Bool)
    (fa : Word k → A) (fb : Word k → B) (u : Fin k → Bool) :
    (tapeIndex k (replyEquiv (carryAlice k x fa) (carryBob k y fb) u)).val =
      ((tapeIndex k u).val + bit (x && y)) % 2^k := by
  simp only [tapeIndex_val]
  apply carry_compatible_encode k x y fa fb u _
  rw [compatible_right_iff, replyEquiv_apply]

/-- Along the inverse enumeration, the carry wiring really finishes with the
requested integer-labelled local postprocessing, rather than an added resource. -/
theorem carryAlice_index_output {A : Type*} (k : Nat) (x : Bool)
    (fa : Fin (2^k) → A) (j : Fin (2^k)) :
    (carryAlice k x (fun w => fa ⟨encode w, encode_lt w⟩)).output ((tapeIndex k).symm j) =
      fa j := by
  rw [carryAlice_output]
  change fa (tapeIndex k ((tapeIndex k).symm j)) = fa j
  rw [Equiv.apply_symm_apply]

theorem carryBob_index_output {B : Type*} (k : Nat) (y : Bool)
    (fb : Fin (2^k) → B) (j : Fin (2^k)) :
    (carryBob k y (fun w => fb ⟨encode w, encode_lt w⟩)).output ((tapeIndex k).symm j) =
      fb j := by
  rw [carryBob_output]
  change fb (tapeIndex k ((tapeIndex k).symm j)) = fb j
  rw [Equiv.apply_symm_apply]

end QutritPR

end
