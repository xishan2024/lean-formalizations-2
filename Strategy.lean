module

public import Upper
public import Mathlib.Algebra.Group.Equiv.Basic
public import Mathlib.Data.Fintype.EquivFin

@[expose] public section

/-! The attaining local measurements of the modular transcript. -/

namespace QutritPR
open scoped BigOperators
set_option maxRecDepth 4096

def shift (k : Nat) : ZMod 3 := if ((2^k : Nat) : ZMod 3) = 1 then 0 else 2

def mark (c : Context) (r : Ray) : Nat := if x c && y r then 1 else 0

def colorMod (r : Ray) : ZMod 3 := color r

def localCode (c : Context) (j : Outcome) : ZMod 3 :=
  colorMod (ray c j) - (mark c (ray c j) : ZMod 3)

set_option maxRecDepth 8192 in
theorem localCode_injective : ∀ c : Context, ∀ i j : Outcome,
    localCode c i = localCode c j → i = j := by decide

noncomputable def colors (c : Context) : Outcome ≃ ZMod 3 :=
  Equiv.ofBijective (localCode c)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨localCode_injective c, by decide⟩)

noncomputable def localAlice (k : Nat) (c : Context) (u : Fin (2^k)) : Outcome :=
  (colors c).symm ((u.val : ZMod 3) - shift k)

def localBob (k : Nat) (r : Ray) (v : Fin (2^k)) : Bool :=
  decide ((v.val : ZMod 3) = colorMod r + shift k)

theorem mod_color (c : Context) (j : Outcome) :
    colors c j = colorMod (ray c j) - (mark c (ray c j) : ZMod 3) := rfl

theorem alice_rule (k : Nat) (c : Context) (j : Outcome) (u : Fin (2^k)) :
    localAlice k c u = j ↔
      (u.val : ZMod 3) + (mark c (ray c j) : ZMod 3) = colorMod (ray c j) + shift k := by
  rw [localAlice, Equiv.symm_apply_eq, mod_color, sub_eq_sub_iff_add_eq_add]

theorem bob_rule (k : Nat) (r : Ray) (v : Fin (2^k)) :
    localBob k r v = true ↔ (v.val : ZMod 3) = colorMod r + shift k := by
  simp [localBob]

def rotation (k : Nat) (c : Context) (r : Ray) : Fin (2^k) ≃ Fin (2^k) :=
  letI : NeZero (2^k) := ⟨pow_ne_zero _ (by decide)⟩
  Equiv.addRight (⟨mark c r % 2^k, Nat.mod_lt _ (pow_pos (by decide) _)⟩ : Fin (2^k))

theorem rotation_value (k : Nat) (c : Context) (r : Ray) (u : Fin (2^k)) :
    (rotation k c r u).val = (u.val + mark c r) % 2^k := by
  simp [rotation, Equiv.addRight, Fin.val_add, Nat.add_mod_mod]

noncomputable def attaining (k : Nat) : Coupled (2^k) :=
  ⟨localAlice k, localBob k, rotation k⟩

def lastSeed (k : Nat) : Fin (2^k) :=
  ⟨2^k - 1, by have h : 0 < (2:Nat)^k := pow_pos (by decide) _; omega⟩

theorem pow_mod_cases (k : Nat) : ((2^k : Nat) : ZMod 3) = 1 ∨ ((2^k : Nat) : ZMod 3) = 2 := by
  have h := powers_not_zero k
  rw [Nat.cast_pow] at *
  have hh : ∀ z : ZMod 3, z ≠ 0 → z = 1 ∨ z = 2 := by decide
  exact hh _ h

theorem exact_failure (k : Nat) (i : Incidence) (u : Fin (2^k)) :
    ¬ wins (attaining k) i u ↔ i = (7,0) ∧ u = lastSeed k := by
  rcases i with ⟨c,j⟩
  let m : Nat := 2^k
  have hm : 0 < m := pow_pos (by decide) _
  have hu : u.val < m := u.isLt
  let r := ray c j
  have hb : mark c r ≤ 1 := by unfold mark; split <;> decide
  change ¬ (localAlice k c u = j ↔ localBob k r (rotation k c r u) = true) ↔ _
  rw [alice_rule, bob_rule, rotation_value]
  by_cases hlt : u.val + mark c r < m
  · rw [Nat.mod_eq_of_lt hlt, Nat.cast_add]
    constructor
    · intro h; exact (h Iff.rfl).elim
    · rintro ⟨h,uEq⟩
      cases h
      subst u
      have hmark : mark (7 : Context) (ray 7 0) = 1 := by decide
      change (m - 1) + mark 7 (ray 7 0) < m at hlt
      rw [hmark] at hlt
      omega
  · have hmark : mark c r = 1 := by omega
    have hsum : u.val + mark c r = m := by omega
    have hcast : (u.val : ZMod 3) + (mark c r : ZMod 3) = (m : ZMod 3) := by
      rw [← Nat.cast_add, hsum]
    rw [hcast, hsum, Nat.mod_self, Nat.cast_zero]
    have hlast : u = lastSeed k := by apply Fin.ext; change u.val = m - 1; omega
    rw [hlast]
    simp only [and_true]
    have hx : (x c && y r) = true := by
      have := hmark
      unfold mark at this
      split at this <;> simp_all
    rcases exceptional_incidence c j hx with ⟨hc,hj,hcol⟩|⟨hc,hj,hcol⟩
    · subst c; subst j
      have H : colorMod (ray (7 : Context) 0) = 1 := by decide
      rcases pow_mod_cases k with hk|hk
      · simp [r, m, hk, shift, H, show (0 : ZMod 3) ≠ 1 by decide]
      · simp [r, m, hk, shift, H, show (2 : ZMod 3) ≠ 1 by decide,
          show (1 : ZMod 3) + 2 = 0 by decide, show (2 : ZMod 3) ≠ 0 by decide]
    · subst c; subst j
      have H : colorMod (ray (20 : Context) 1) = 2 := by decide
      rcases pow_mod_cases k with hk|hk
      · have h12 : (1 : ZMod 3) ≠ 2 := by decide
        have h02 : (0 : ZMod 3) ≠ 2 := by decide
        simp [r, m, hk, shift, H, h12, h02, show (20 : Context) ≠ 7 by decide]
      · have h21 : (2 : ZMod 3) ≠ 1 := by decide
        have h01 : (0 : ZMod 3) ≠ 1 := by decide
        simp [r, m, hk, shift, H, h21, h01, show (2 : ZMod 3) + 2 = 1 by decide,
          show (20 : Context) ≠ 7 by decide]

theorem attaining_loss (k : Nat) : lossCount (attaining k) = 1 := by
  classical
  unfold lossCount
  have h : (Finset.univ.filter fun p : Incidence × Fin (2^k) =>
      ¬ wins (attaining k) p.1 p.2) = {((7,0),lastSeed k)} := by
    ext p
    simp [exact_failure, Prod.ext_iff]
  rw [h, Finset.card_singleton]

end QutritPR

end
