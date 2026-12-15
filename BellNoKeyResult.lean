
module

public import BellNoKeyHistory
public import BellNoKeyCollision

@[expose] public section
noncomputable section
open Matrix
open scoped BigOperators
namespace BellNoKey

/-- The exact multi-copy table assigns the product of the individual
    joint probabilities for each full input/output and Eve label history. -/
def singlePathWeights : (n : Nat) → Copies (Fin 4) n → Copies (Fin 4) n →
    Copies (Fin 9) n → List ℝ
  | 0, _, _, _ => []
  | n+1, a,b,z => actualWeights (inputCell a.1 b.1) z.1 ::
      singlePathWeights n a.2 b.2 z.2

theorem exactHistoryWeight_product :
    ∀ (n : Nat) (a b : Copies (Fin 4) n) (z : Copies (Fin 9) n),
      (exactHistoryTable n).weights (a,b) z = (singlePathWeights n a b z).prod := by
  intro n
  induction n with
  | zero => intro a b z; rfl
  | succ n ih =>
    intro a b z
    change actualWeights (inputCell a.1 b.1) z.1 * (exactHistoryTable n).weights (a.2,b.2) z.2 =
      actualWeights (inputCell a.1 b.1) z.1 * (singlePathWeights n a.2 b.2 z.2).prod
    exact congrArg (fun r => actualWeights (inputCell a.1 b.1) z.1 * r) (ih a.2 b.2 z.2)

def historyRowMass {n : Nat} (f : Copies (Fin 4) n → ℝ)
    (j : Copies (Fin 4) n) (z : Copies (Fin 9) n) : ℝ :=
  ∑ i, f i * (singlePathWeights n i j z).prod

theorem historyRowMass_eq {n : Nat} (f : Copies (Fin 4) n → ℝ)
    (j : Copies (Fin 4) n) (z : Copies (Fin 9) n) :
    historyRowMass f j z = rowMass (exactHistoryTable n) f j z := by
  simp only [historyRowMass, rowMass, exactHistoryWeight_product]

variable {K : Type} [Fintype K]

/-- Complete local playback weights on a fixed public record. Each local
    history includes all inputs and outputs; its weight may depend on the
    entire history, not separately on copies.  l/r may also depend on a
    candidate local key value. -/
structure ReplayWeights (n : Nat) (K : Type) where
  l : K → Copies (Fin 4) n → ℝ
  r : K → Copies (Fin 4) n → ℝ
  lNonneg : ∀ k i, 0 ≤ l k i
  rNonneg : ∀ k j, 0 ≤ r k j

namespace ReplayWeights

def leftTotal {n} (P : ReplayWeights n K) (i : Copies (Fin 4) n) : ℝ := ∑ k, P.l k i
def rightTotal {n} (P : ReplayWeights n K) (j : Copies (Fin 4) n) : ℝ := ∑ k, P.r k j

def bobMass {n} (P : ReplayWeights n K) (j : Copies (Fin 4) n) : ℝ :=
  ∑ z, historyRowMass P.leftTotal j z

def bobAlice {n} (P : ReplayWeights n K) (j : Copies (Fin 4) n) (k : K) : ℝ :=
  ∑ z, historyRowMass (P.l k) j z

def eveMass {n} (P : ReplayWeights n K) (z : Copies (Fin 9) n) : ℝ :=
  ∑ j, P.rightTotal j * historyRowMass P.leftTotal j z

def eveAlice {n} (P : ReplayWeights n K) (z : Copies (Fin 9) n) (k : K) : ℝ :=
  ∑ j, P.rightTotal j * historyRowMass (P.l k) j z

def transcriptMass {n} (P : ReplayWeights n K) : ℝ := ∑ j, P.rightTotal j * P.bobMass j

theorem leftTotal_nonneg {n} (P : ReplayWeights n K) (i) : 0 ≤ P.leftTotal i :=
  Finset.sum_nonneg fun k _ => P.lNonneg k i

theorem rightTotal_nonneg {n} (P : ReplayWeights n K) (i) : 0 ≤ P.rightTotal i :=
  Finset.sum_nonneg fun k _ => P.rNonneg k i

theorem supported {n} (P : ReplayWeights n K) (k i) :
    P.leftTotal i = 0 → P.l k i = 0 := fun h =>
  (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => P.lNonneg k i)).mp h k
    (Finset.mem_univ k)

theorem bobAlice_sum {n} (P : ReplayWeights n K) (j) :
    (∑ k, P.bobAlice j k) = P.bobMass j := by
  simp only [bobAlice, bobMass, historyRowMass, leftTotal, Finset.sum_mul]
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.sum_comm]

theorem eveAlice_sum {n} (P : ReplayWeights n K) (z) :
    (∑ k, P.eveAlice z k) = P.eveMass z := by
  simp only [eveAlice, eveMass, historyRowMass, leftTotal, Finset.sum_mul, Finset.mul_sum]
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]

theorem bobAlice_nonneg {n} (P : ReplayWeights n K) (j k) :
    0 ≤ P.bobAlice j k := by
  simp only [bobAlice, historyRowMass_eq]
  exact Finset.sum_nonneg fun z _ => rowMass_nonnegative _ _ (P.lNonneg k) j z
theorem eveAlice_nonneg {n} (P : ReplayWeights n K) (z k) :
    0 ≤ P.eveAlice z k := by
  simp only [eveAlice, historyRowMass_eq]
  exact Finset.sum_nonneg fun j _ => mul_nonneg (P.rightTotal_nonneg j)
    (rowMass_nonnegative _ _ (P.lNonneg k) j z)

theorem bobMass_nonneg {n} (P : ReplayWeights n K) (j) : 0 ≤ P.bobMass j := by
  rw [← P.bobAlice_sum]
  exact Finset.sum_nonneg fun k _ => P.bobAlice_nonneg j k
theorem eveMass_nonneg {n} (P : ReplayWeights n K) (z) : 0 ≤ P.eveMass z := by
  rw [← P.eveAlice_sum]
  exact Finset.sum_nonneg fun k _ => P.eveAlice_nonneg z k

end ReplayWeights

theorem posterior_nonnegative [DecidableEq K] (k0 : K) (u : K → ℝ) (q : ℝ)
    (hq : 0 ≤ q) (hu : ∀ k, 0 ≤ u k) (k : K) : 0 ≤ posterior k0 u q k := by
  unfold posterior
  split
  · split <;> norm_num
  · exact div_nonneg (hu k) hq

/-- For this explicit Bell behavior, the square of the per-record key
    agreement probability is at most Eve's guessing bound averaged over
    her labels, for arbitrary finite local replay weights, any public record
    of positive probability, and any number of independent copies. -/
theorem explicit_no_key_fixed_record [DecidableEq K]
    {n : Nat} (P : ReplayWeights n K) (k0 : K) (hτ : 0 < P.transcriptMass)
    (bestE : Copies (Fin 9) n → ℝ)
    (hbest : ∀ z k, posterior k0 (P.eveAlice z) (P.eveMass z) k ≤ bestE z) :
    (∑ j, (P.rightTotal j * P.bobMass j / P.transcriptMass) *
      (∑ k, posterior k0 (P.bobAlice j) (P.bobMass j) k *
        posterior k0 (fun l => P.r l j) (P.rightTotal j) k))^2 ≤
    ∑ z, (P.eveMass z / P.transcriptMass) * bestE z := by
  have hcol := all_key_collision (exactHistoryTable n) P.l P.rightTotal
    P.lNonneg P.rightTotal_nonneg P.leftTotal P.leftTotal_nonneg P.supported
    (fun k => actualHistoryCommon n P.leftTotal (P.l k) P.leftTotal_nonneg (P.supported k))
  simp only [← historyRowMass_eq] at hcol
  have hcomp := normalizeCollision k0 P.bobMass P.eveMass P.rightTotal P.bobAlice
    P.eveAlice P.transcriptMass hτ hcol
  refine guessing_ge_agreement_sq
    (fun j => P.rightTotal j * P.bobMass j / P.transcriptMass)
    (fun z => P.eveMass z / P.transcriptMass)
    (fun j => posterior k0 (P.bobAlice j) (P.bobMass j))
    (fun j => posterior k0 (fun l => P.r l j) (P.rightTotal j))
    (fun z => posterior k0 (P.eveAlice z) (P.eveMass z))
    bestE (fun j => div_nonneg (mul_nonneg (P.rightTotal_nonneg j) (P.bobMass_nonneg j)) hτ.le)
    ?_ (fun z => div_nonneg (P.eveMass_nonneg z) hτ.le)
    (fun j => posterior_nonnegative _ _ _ (P.rightTotal_nonneg j) (fun k => P.rNonneg k j))
    (fun j => posteriorNorm _ _ _ rfl)
    (fun z => posterior_nonnegative _ _ _ (P.eveMass_nonneg z) (P.eveAlice_nonneg z))
    (fun z => posteriorNorm _ _ _ (P.eveAlice_sum z))
    hbest hcomp
  rw [← Finset.sum_div]
  exact div_self (ne_of_gt hτ)

end BellNoKey
end
end

