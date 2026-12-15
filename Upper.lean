module

public import Game
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

@[expose] public section

/-! The signed-incidence obstruction for the permutation couplings in this model. -/

namespace QutritPR
open scoped BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 0

def weight (c : Context) : ZMod 3 := if c.val < 19 then 1 else -1

def degreeMod (r : Ray) : ZMod 3 :=
  ∑ c : Context, ∑ j : Outcome, if ray c j = r then weight c else 0

set_option maxRecDepth 8192 in
theorem weight_total : ∑ c : Context, weight c = 1 := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem degreeMod_zero : ∀ r : Ray, degreeMod r = 0 := by decide

theorem insoluble (m : ZMod 3) (hm : m ≠ 0) (n : Ray → ZMod 3)
    (h : ∀ c : Context, ∑ j : Outcome, n (ray c j) = m) : False := by
  apply hm
  calc
    m = ∑ c : Context, weight c * m := by
      rw [← Finset.sum_mul, weight_total, one_mul]
    _ = ∑ c : Context, ∑ j : Outcome, weight c * n (ray c j) := by
      simp_rw [← Finset.mul_sum, h]
    _ = ∑ c : Context, ∑ j : Outcome, ∑ r : Ray,
        (if ray c j = r then weight c else 0) * n r := by
      apply Finset.sum_congr rfl
      intro c _
      apply Finset.sum_congr rfl
      intro j _
      simp [ite_mul]
    _ = ∑ r : Ray, degreeMod r * n r := by
      let f (c : Context) (j : Outcome) (r : Ray) : ZMod 3 :=
        (if ray c j = r then weight c else 0) * n r
      change (∑ c : Context, ∑ j : Outcome, ∑ r : Ray, f c j r) = _
      calc
        _ = ∑ c : Context, ∑ r : Ray, ∑ j : Outcome, f c j r :=
          Finset.sum_congr rfl fun c _ => Finset.sum_comm
        _ = ∑ r : Ray, ∑ c : Context, ∑ j : Outcome, f c j r := Finset.sum_comm
        _ = _ := by simp only [f, degreeMod, Finset.sum_mul]
    _ = 0 := by simp [degreeMod_zero]

/-- A question-dependent permutation coupling with a uniform finite seed on each side.
A reversible coupling is stronger than needed for the upper bound and covers
the actual PR transcript couplings proved by the wiring semantics. -/
structure Coupled (m : Nat) where
  alice : Context → Fin m → Outcome
  bob : Ray → Fin m → Bool
  couple : Context → Ray → (Fin m ≃ Fin m)

def wins {m : Nat} (S : Coupled m) (i : Incidence) (u : Fin m) : Prop :=
  (S.alice i.1 u = i.2) ↔ S.bob (ray i.1 i.2) (S.couple i.1 (ray i.1 i.2) u) = true

noncomputable def lossCount {m : Nat} (S : Coupled m) : Nat := by
  classical
  exact (Finset.univ.filter fun p : Incidence × Fin m => ¬ wins S p.1 p.2).card

theorem some_failure {m : Nat} (hm : (m : ZMod 3) ≠ 0) (S : Coupled m) :
    ∃ i : Incidence, ∃ u : Fin m, ¬ wins S i u := by
  classical
  by_contra! hp
  let left (c : Context) (j : Outcome) : ZMod 3 :=
    ∑ u : Fin m, if S.alice c u = j then 1 else 0
  let right (r : Ray) : ZMod 3 :=
    ∑ u : Fin m, if S.bob r u = true then 1 else 0
  have he (c : Context) (j : Outcome) : left c j = right (ray c j) := by
    dsimp [left, right]
    calc
      _ = ∑ u : Fin m, if S.bob (ray c j) (S.couple c (ray c j) u) = true then (1 : ZMod 3) else 0 := by
        exact Finset.sum_congr rfl fun u _ => if_congr (show S.alice c u = j ↔ _ from hp (c,j) u) rfl rfl
      _ = _ := Equiv.sum_comp (S.couple c (ray c j)) (fun v => if S.bob (ray c j) v = true then (1 : ZMod 3) else 0)
  apply insoluble _ hm right
  intro c
  simp_rw [← he]
  unfold left
  rw [Finset.sum_comm]
  simp

theorem powers_not_zero (k : Nat) : ((2^k : Nat) : ZMod 3) ≠ 0 := by
  rw [Nat.cast_pow]
  intro h
  change (2 : ZMod 3)^k = 0 at h
  have hh : (2 : ZMod 3)^k * 2^k = 1 := by
    rw [← mul_pow, show (2 : ZMod 3) * 2 = 1 by decide, one_pow]
  rw [h, zero_mul] at hh
  exact (by decide : (0 : ZMod 3) ≠ 1) hh

theorem loss_ge_one (k : Nat) (S : Coupled (2^k)) : 1 ≤ lossCount S := by
  classical
  obtain ⟨i,u,hu⟩ := some_failure (powers_not_zero k) S
  exact Finset.card_pos.mpr ⟨(i,u), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩⟩

end QutritPR

end
