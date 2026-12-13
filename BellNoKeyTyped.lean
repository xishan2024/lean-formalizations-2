
module

public import BellNoKeyCertificate
public import BellNoKeyTensor
public import Mathlib.Tactic.FinCases

@[expose] public section
open Matrix
namespace BellNoKey

abbrev GramRow := Int × Array Int

private theorem foldl_int_sum (rows : List GramRow) (f : GramRow → Int) (a : Int) :
    rows.foldl (fun acc r => acc + f r) a = a + (rows.map f).sum := by
  induction rows generalizing a with
  | nil => simp
  | cons r rs ih => simp [ih, add_assoc]

def rowGram (r : GramRow) : Matrix (Fin 12) (Fin 12) ℝ :=
  let w : Fin 12 → ℝ := fun i => (IntAt r.2 i : ℝ)
  (r.1 : ℝ) • vecMulVec w w

def listGram (rows : List GramRow) : Matrix (Fin 12) (Fin 12) ℝ :=
  (rows.map rowGram).sum

private theorem rowGram_psd (r : GramRow) (hr : 0 ≤ r.1) : (rowGram r).PosSemidef := by
  unfold rowGram
  let w : Fin 12 → ℝ := fun i => (IntAt r.2 i : ℝ)
  have h : (vecMulVec w w).PosSemidef := by
    simpa using Matrix.posSemidef_vecMulVec_self_star w
  exact h.smul (show (0 : ℝ) ≤ (r.1 : ℝ) by exact_mod_cast hr)

private theorem listGram_psd (rows : List GramRow) (hr : ∀ r ∈ rows, 0 ≤ r.1) :
    (listGram rows).PosSemidef := by
  induction rows with
  | nil => exact Matrix.PosSemidef.zero
  | cons r rs ih =>
      unfold listGram
      rw [List.map_cons, List.sum_cons]
      exact (rowGram_psd r (hr r (by simp))).add
        (ih fun r' hr' => hr r' (by simp [hr']))

private theorem listGram_eval (rows : List GramRow) (i j : Fin 12) :
    listGram rows i j =
      (((rows.map fun r => r.1 * IntAt r.2 i * IntAt r.2 j).sum : Int) : ℝ) := by
  induction rows with
  | nil => simp [listGram]
  | cons r rs ih =>
      simp only [listGram, List.map_cons, List.sum_cons, Matrix.add_apply] at ih ⊢
      simp only [rowGram, Matrix.smul_apply, Matrix.vecMulVec_apply,
        smul_eq_mul, Int.cast_add, Int.cast_mul, ih, mul_assoc]

def integerResidualMatrix (k : Nat) : Matrix (Fin 12) (Fin 12) ℝ :=
  fun i j => (residual (cellAt k) i j : ℝ)

/-- A checked exact integer Gram certificate implies positive
    semidefiniteness of the actual real matrix, not just a Boolean test. -/
theorem checkedGram_posSemidef (k : Nat) (s : Int) (rows : Array GramRow)
    (h : GramOK k s rows = true) : (integerResidualMatrix k).PosSemidef := by
  simp only [GramOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hs, hrows⟩, hentry⟩ := h
  have hpsd : (listGram rows.toList).PosSemidef := listGram_psd _ fun r hr => by
    apply le_of_lt
    simpa only [Bool.and_eq_true, decide_eq_true_eq] using
      (Bool.and_eq_true_iff.mp ((List.all_eq_true.mp hrows) r hr)).1
  have heq : (s : ℝ) • integerResidualMatrix k = listGram rows.toList := by
    ext i j
    have hq := List.all_eq_true.mp (List.all_eq_true.mp hentry i (List.mem_range.mpr i.isLt))
      j (List.mem_range.mpr j.isLt)
    rw [beq_iff_eq, foldl_int_sum, zero_add] at hq
    rw [listGram_eval]
    simp only [Matrix.smul_apply, integerResidualMatrix, smul_eq_mul]
    exact_mod_cast hq
  have hsc : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
  have hp : ((s : ℝ) • integerResidualMatrix k).PosSemidef := heq.symm ▸ hpsd
  simpa [smul_smul, inv_mul_cancel₀ (ne_of_gt hsc)] using hp.smul (inv_nonneg.mpr hsc.le)

/-- Positive semidefiniteness for all sixteen attack-marginal residuals. -/
theorem exact_all_residuals_posSemidef (k : Fin 16) :
    (integerResidualMatrix k).PosSemidef := by
  fin_cases k
  · exact checkedGram_posSemidef 0 _ gram0 psd0
  · exact checkedGram_posSemidef 1 _ gram1 psd1
  · exact checkedGram_posSemidef 2 _ gram2 psd2
  · exact checkedGram_posSemidef 3 _ gram3 psd3
  · exact checkedGram_posSemidef 4 _ gram4 psd4
  · exact checkedGram_posSemidef 5 _ gram5 psd5
  · exact checkedGram_posSemidef 6 _ gram6 psd6
  · exact checkedGram_posSemidef 7 _ gram7 psd7
  · exact checkedGram_posSemidef 8 _ gram8 psd8
  · exact checkedGram_posSemidef 9 _ gram9 psd9
  · exact checkedGram_posSemidef 10 _ gram10 psd10
  · exact checkedGram_posSemidef 11 _ gram11 psd11
  · exact checkedGram_posSemidef 12 _ gram12 psd12
  · exact checkedGram_posSemidef 13 _ gram13 psd13
  · exact checkedGram_posSemidef 14 _ gram14 psd14
  · exact checkedGram_posSemidef 15 _ gram15 psd15

end BellNoKey
end

