
module

public import BellNoKeySeparate
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
open scoped BigOperators
namespace BellNoKey

def inputBit (i : Fin 4) : Fin 2 :=
  ⟨i.val / 2, (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).2 i.isLt⟩
def outcomeBit (i : Fin 4) : Bool := i.val % 2 == 1

abbrev Strategy := (Fin 2 → Bool) × (Fin 2 → Bool)
def localResponseInt (strat : Strategy) (a b : Fin 4) : Int :=
  if strat.1 (inputBit a) == outcomeBit a && strat.2 (inputBit b) == outcomeBit b then 1 else 0

def coefficient (a b : Fin 4) : Int := sign (cellAt (inputCell a b))

def bellCHSH (p : Fin 4 → Fin 4 → ℝ) : ℝ :=
  ∑ a, ∑ b, (coefficient a b : ℝ) * p a b

def BellLocal (p : Fin 4 → Fin 4 → ℝ) : Prop :=
  ∃ wts : Strategy → ℝ, (∀ s, 0 ≤ wts s) ∧ (∑ s, wts s) = 1 ∧
    ∀ a b, p a b = ∑ s, wts s * (localResponseInt s a b : ℝ)

theorem all_local_chsh_int :
    ∀ s : Strategy, (∑ a, ∑ b, coefficient a b * localResponseInt s a b) ≤ 2 := by
  decide +kernel

theorem local_bound_chsh (p : Fin 4 → Fin 4 → ℝ) (h : BellLocal p) :
    bellCHSH p ≤ 2 := by
  obtain ⟨wts,hn,hs,hp⟩ := h
  calc
    bellCHSH p = ∑ s, wts s * (∑ a, ∑ b, (coefficient a b : ℝ) * localResponseInt s a b) := by
      simp only [bellCHSH,hp,Finset.mul_sum]
      conv_lhs =>
        enter [2, a]
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro s _
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      ring
    _ ≤ ∑ s, wts s * 2 := by
      apply Finset.sum_le_sum
      intro s _
      apply mul_le_mul_of_nonneg_left _ (hn s)
      have hs' := all_local_chsh_int s
      exact_mod_cast hs'
    _ = 2 := by rw [← Finset.sum_mul,hs,one_mul]

def counterexampleBehavior (a b : Fin 4) : ℝ :=
  (pNum (cellAt (inputCell a b)) : ℝ) / (mDen : ℝ)

theorem actual_CHSH_numerator :
    (∑ a : Fin 4, ∑ b : Fin 4, coefficient a b * pNum (cellAt (inputCell a b))) =
      chshNumerator := by decide +kernel

theorem counterexample_CHSH : 2 < bellCHSH counterexampleBehavior := by
  simp only [bellCHSH,counterexampleBehavior, ← mul_div_assoc, ← Finset.sum_div,
    ← Int.cast_mul, ← Int.cast_sum]
  rw [actual_CHSH_numerator, strictCHSH.1]
  norm_num [mDen]

theorem counterexample_not_local : ¬BellLocal counterexampleBehavior :=
  fun h => (not_lt_of_ge (local_bound_chsh _ h)) counterexample_CHSH

end BellNoKey
end
end

