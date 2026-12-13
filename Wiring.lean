module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Algebra.BigOperators.GroupWithZero.Finset

/-!
# Binary PR wiring semantics

A fixed seed turns each party's local procedure into a decision tree.
At an internal node it addresses any unused labelled box and branches on its
local reply. A terminal leaf makes every as-yet-unused input zero and keeps
its declared output, implementing the harmless padding to the full budget.
-/

@[expose] public section

namespace QutritPR.Wiring

variable {Box Out OutA OutB : Type*} [DecidableEq Box]

inductive Plan (Box Out : Type*) [DecidableEq Box] : Finset Box → Type _
  | stop {s} (out : Out) : Plan Box Out s
  | query {s} (b : Box) (available : b ∈ s) (input : Bool)
      (next : Bool → Plan Box Out (s.erase b)) : Plan Box Out s

namespace Plan
variable {s : Finset Box}

/-- The final local output for a complete assignment of local replies. -/
def output : {s : Finset Box} → Plan Box Out s → (Box → Bool) → Out
  | _, .stop out, _ => out
  | _, .query b _ _ next, u => (next (u b)).output u

/-- The supplied input at a given box; unqueried boxes get a dummy zero input. -/
def inputs : {s : Finset Box} → Plan Box Out s → (Box → Bool) → Box → Bool
  | _, .stop _, _, _ => false
  | _, .query b _ x next, u, v =>
      if v = b then x else (next (u b)).inputs u v

/-- Reconstruct all local replies when the other party's inputs and replies
are given. The reconstruction follows only the local query order. -/
def respond : {s : Finset Box} → Plan Box Out s → (Box → Bool) → (Box → Bool) → Box → Bool
  | _, .stop _, _, v, j => v j
  | _, .query b _ x next, y, v, j =>
      let u := Bool.xor (v b) (x && y b)
      if j = b then u else (next u).respond y v j

private theorem xor_eq_iff (u v w : Bool) : Bool.xor u v = w ↔ u = Bool.xor v w := by
  cases u <;> cases v <;> cases w <;> decide

/-- Local assignment satisfies the PR constraints exactly when reconstructed
on all initially available labels. -/
theorem compatible_iff (p : Plan Box Out s) (y v u : Box → Bool) :
    (∀ j ∈ s, Bool.xor (u j) (v j) = (p.inputs u j && y j)) ↔
      ∀ j ∈ s, u j = p.respond y v j := by
  induction p with
  | stop out =>
    simp only [inputs, respond, Bool.false_and]
    constructor <;> intro h j hj
    · simpa using (xor_eq_iff (u j) (v j) false).mp (h j hj)
    · apply (xor_eq_iff (u j) (v j) false).mpr
      simpa using h j hj
  | @query s b hb x next ih =>
    constructor
    · intro h
      have hu : u b = Bool.xor (v b) (x && y b) :=
        (xor_eq_iff _ _ _).mp (by simpa [inputs] using h b hb)
      have hn : ∀ j ∈ s.erase b, Bool.xor (u j) (v j) =
          ((next (u b)).inputs u j && y j) := by
        intro j hj
        have hmem := Finset.mem_erase.mp hj
        simpa [inputs, hmem.1] using h j hmem.2
      have hr := (ih (u b)).mp hn
      intro j hj
      by_cases he : j = b
      · subst j
        simpa [respond] using hu
      · simpa only [respond, if_neg he, ← hu] using
          hr j (Finset.mem_erase.mpr ⟨he, hj⟩)
    · intro h
      have hu : u b = Bool.xor (v b) (x && y b) := by simpa [respond] using h b hb
      have hn : ∀ j ∈ s.erase b, u j = (next (u b)).respond y v j := by
        intro j hj
        have hmem := Finset.mem_erase.mp hj
        simpa only [respond, if_neg hmem.1, ← hu] using h j hmem.2
      have hr := (ih (u b)).mpr hn
      intro j hj
      by_cases he : j = b
      · subst j
        simp only [inputs, if_pos rfl]
        exact (xor_eq_iff _ _ _).mpr hu
      · simpa only [inputs, if_neg he] using hr j (Finset.mem_erase.mpr ⟨he, hj⟩)

end Plan

section Joint
variable [Fintype Box] (a : Plan Box OutA Finset.univ) (b : Plan Box OutB Finset.univ)

/-- Per-label constraints of the independent binary PR resources. -/
def Compatible (u v : Box → Bool) : Prop :=
  ∀ j, Bool.xor (u j) (v j) = (a.inputs u j && b.inputs v j)

theorem compatible_right_iff (u v : Box → Bool) :
    Compatible a b u v ↔ v = b.respond (a.inputs u) u := by
  rw [funext_iff]
  rw [← show (∀ j ∈ (Finset.univ : Finset Box), v j = b.respond (a.inputs u) u j) ↔
      (∀ j, v j = b.respond (a.inputs u) u j) by simp]
  rw [← b.compatible_iff]
  simp only [Compatible, Finset.mem_univ, true_implies, Bool.xor_comm, Bool.and_comm]

theorem compatible_left_iff (u v : Box → Bool) :
    Compatible a b u v ↔ u = a.respond (b.inputs v) v := by
  rw [funext_iff]
  simpa only [Compatible, Finset.mem_univ, true_implies] using
    a.compatible_iff (b.inputs v) v u

/-- The joint atoms, each having uniform mass. -/
def Joint := { z : (Box → Bool) × (Box → Bool) // Compatible a b z.1 z.2 }

/-- Projecting each joint atom to its left side is a bijection. -/
def jointLeftEquiv : Joint a b ≃ (Box → Bool) where
  toFun z := z.val.1
  invFun u := ⟨(u, b.respond (a.inputs u) u),
    (compatible_right_iff a b u _).mpr rfl⟩
  left_inv z := Subtype.ext (Prod.ext rfl
    ((compatible_right_iff a b _ _).mp z.property).symm)
  right_inv _ := rfl

/-- Projecting each joint atom to its right side is a bijection. -/
def jointRightEquiv : Joint a b ≃ (Box → Bool) where
  toFun z := z.val.2
  invFun v := ⟨(a.respond (b.inputs v) v, v),
    (compatible_left_iff a b _ v).mpr rfl⟩
  left_inv z := Subtype.ext (Prod.ext
    ((compatible_left_iff a b _ _).mp z.property).symm rfl)
  right_inv _ := rfl

noncomputable instance : Fintype (Joint a b) :=
  Fintype.ofEquiv (Box → Bool) (jointLeftEquiv a b).symm

/-- For k box labels, exactly two to the k joint atoms. -/
theorem joint_card : Fintype.card (Joint a b) = 2 ^ Fintype.card Box := by
  rw [Fintype.card_congr (jointLeftEquiv a b), Fintype.card_fun]
  rfl

/-- The unique map from left to right assignments is bijective. -/
def replyEquiv : (Box → Bool) ≃ (Box → Bool) :=
  (jointLeftEquiv a b).symm.trans (jointRightEquiv a b)

@[simp] theorem replyEquiv_apply (u : Box → Bool) :
    replyEquiv a b u = b.respond (a.inputs u) u := rfl

/-- Perfect agreement of two local events forces equal integer marginal counts. -/
theorem local_count_eq_of_perfect (P Q : (Box → Bool) → Prop)
    [DecidablePred P] [DecidablePred Q]
    (h : ∀ u v, Compatible a b u v → (P u ↔ Q v)) :
    Fintype.card {u // P u} = Fintype.card {v // Q v} := by
  apply Fintype.card_congr (Equiv.subtypeEquiv (replyEquiv a b) _)
  intro u
  exact h u _ ((compatible_right_iff a b u _).mpr rfl)

open scoped BigOperators

/-- Product of the ordinary per-label PR-box probabilities evaluated along a
pair of complete local paths. Invalid pairs have probability zero. -/
def resourceWeight (u v : Box → Bool) : ℚ :=
  ∏ j, if Bool.xor (u j) (v j) = (a.inputs u j && b.inputs v j) then 1 / 2 else 0

instance compatibleDecidable (u v : Box → Bool) : Decidable (Compatible a b u v) := by
  unfold Compatible
  infer_instance

theorem resourceWeight_eq (u v : Box → Bool) :
    resourceWeight a b u v =
      if Compatible a b u v then 1 / (2 : ℚ) ^ Fintype.card Box else 0 := by
  classical
  by_cases h : Compatible a b u v
  · simp only [resourceWeight, if_pos h, if_pos (h _), Finset.prod_const, Finset.card_univ,
      div_pow, one_pow]
  · have hh : ∃ j, Bool.xor (u j) (v j) ≠ (a.inputs u j && b.inputs v j) := by
      simpa only [Compatible, not_forall] using h
    obtain ⟨j, hj⟩ := hh
    rw [if_neg h, resourceWeight]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj)

/-- The raw product rule is a normalized probability law, even for opposite
adaptive query orders. -/
theorem resourceWeight_normalized :
    (∑ z : (Box → Bool) × (Box → Bool), resourceWeight a b z.1 z.2) = 1 := by
  simp_rw [resourceWeight_eq]
  rw [← Finset.sum_filter (s := Finset.univ)
    (fun z : (Box → Bool) × (Box → Bool) => Compatible a b z.1 z.2)
    (fun _ => 1 / (2 : ℚ) ^ Fintype.card Box)]
  rw [Finset.sum_const, ← Fintype.card_subtype]
  have hc : Fintype.card {z : (Box → Bool) × (Box → Bool) //
      Compatible a b z.1 z.2} = 2 ^ Fintype.card Box :=
    (Fintype.card_congr (show {z : (Box → Bool) × (Box → Bool) // Compatible a b z.1 z.2} ≃ Joint a b from Equiv.refl _)).trans (joint_card a b)
  rw [hc, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, mul_one_div, div_self]
  exact pow_ne_zero _ (by decide)

end Joint
end QutritPR.Wiring


end
