
module

public import BellNoKeyPauli
public import Mathlib.Data.Matrix.Block
public import Lean.Elab.Tactic.Omega

@[expose] public section
open Matrix
open scoped Kronecker
namespace BellNoKey

def localOutcome (i : Fin 4) : Int := if i.val % 2 == 0 then -1 else 1

theorem inputCell_lt : ∀ a b : Fin 4,
    (a.val / 2) * 8 + (b.val / 2) * 4 + (a.val % 2) * 2 + b.val % 2 < 16 := by
  decide

def inputCell (a b : Fin 4) : Fin 16 :=
  ⟨(a.val / 2) * 8 + (b.val / 2) * 4 + (a.val % 2) * 2 + b.val % 2, inputCell_lt a b⟩

def dims (c : Fin 9) : Nat := if c.val = 8 then 2 else 1
instance (c : Fin 9) : NeZero (dims c) := by
  constructor
  unfold dims
  split <;> decide
abbrev Coord := Σ c : Fin 9, Fin (dims c) × Fin (dims c)

def denseIndex (i : Coord) : Fin 12 :=
  ⟨if i.1.val = 8 then 8 + i.2.1.val * 2 + i.2.2.val else i.1.val, by
    have hc := i.1.isLt
    have ha := i.2.1.isLt
    have hb := i.2.2.isLt
    by_cases h : i.1.val = 8
    · simp only [dims, h, if_true] at ha hb ⊢
      omega
    · simp [h]
      omega⟩

theorem denseIndex_bijective : Function.Bijective denseIndex := by
  change (∀ i j, denseIndex i = denseIndex j → i = j) ∧
    (∀ j, ∃ i, denseIndex i = j)
  decide +kernel

def aliceMatches (a : Fin 4) (v : Nat) : Int :=
  if IntAt (vertices[v]?.getD #[]) (a.val / 2) == localOutcome a then 1 else 0

def bobMatches (b : Fin 4) (v : Nat) : Int :=
  if IntAt (vertices[v]?.getD #[]) (2 + b.val / 2) == localOutcome b then 1 else 0

def variesOnAlice (v w : Nat) : Bool :=
  let L := vertices[v]?.getD #[]
  let R := vertices[w]?.getD #[]
  !(IntAt L 0 == IntAt R 0 && IntAt L 1 == IntAt R 1)

def leftInt (a : Fin 4) (c : Fin 9) : Matrix (Fin (dims c)) (Fin (dims c)) Int :=
  Matrix.of fun i j =>
  if c.val = 8 then
    50 * (if i.val == j.val then 1 else 0) +
      localOutcome a * 43 * z (a.val / 2) i.val j.val
  else
    let p := ringEdges[c.val]?.getD (8,8)
    if variesOnAlice p.1 p.2 then aliceMatches a p.1 + aliceMatches a p.2
    else aliceMatches a p.1

def rightInt (b : Fin 4) (c : Fin 9) : Matrix (Fin (dims c)) (Fin (dims c)) Int :=
  Matrix.of fun i j =>
  if c.val = 8 then
    12 * (if i.val == j.val then 1 else 0) + localOutcome b * 7 *
      (z 0 i.val j.val + (if b.val / 2 = 0 then 1 else -1) * z 1 i.val j.val)
  else
    let p := ringEdges[c.val]?.getD (8,8)
    2999700 * (if variesOnAlice p.1 p.2 then bobMatches b p.1
               else bobMatches b p.1 + bobMatches b p.2)

def separatedInt (a b : Fin 4) : Matrix Coord Coord Int :=
  Matrix.blockDiagonal' fun c => leftInt a c ⊗ₖ rightInt b c


def coords : List Coord := (List.finRange 9).flatMap fun c =>
  (List.finRange (dims c)).flatMap fun i =>
    (List.finRange (dims c)).map fun j => ⟨c,i,j⟩

theorem mem_coords (k : Coord) : k ∈ coords := by
  rcases k with ⟨c,i,j⟩
  apply List.mem_flatMap.2
  refine ⟨c, List.mem_finRange _, ?_⟩
  apply List.mem_flatMap.2
  refine ⟨i, List.mem_finRange _, ?_⟩
  exact List.mem_map.2 ⟨j, List.mem_finRange _, rfl⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem separatedInt_certificate :
    ((List.finRange 4).all fun a => (List.finRange 4).all fun b =>
      coords.all fun i => coords.all fun j =>
        dNum (cellAt (inputCell a b)) (denseIndex i) (denseIndex j) ==
          separatedInt a b i j) = true := by
  decide +kernel

theorem separatedInt_checked (a b : Fin 4) (i j : Coord) :
    dNum (cellAt (inputCell a b)) (denseIndex i) (denseIndex j) = separatedInt a b i j := by
  have ha := List.all_eq_true.mp separatedInt_certificate a (List.mem_finRange a)
  have hb := List.all_eq_true.mp ha b (List.mem_finRange b)
  have hi := List.all_eq_true.mp hb i (mem_coords i)
  exact beq_iff_eq.mp (List.all_eq_true.mp hi j (mem_coords j))

noncomputable def separatedLeft (a : Fin 4) (c : Fin 9) :
    Matrix (Fin (dims c)) (Fin (dims c)) ℝ :=
  Matrix.of fun i j => (leftInt a c i j : ℝ)

noncomputable def separatedRight (b : Fin 4) (c : Fin 9) :
    Matrix (Fin (dims c)) (Fin (dims c)) ℝ :=
  Matrix.of fun i j => (rightInt b c i j : ℝ) / (dDen : ℝ)

/-- Each local history enters one factor only. Scaling by the common
    denominator is absorbed in the right factor. -/
theorem actualD_separated (a b : Fin 4) :
    (actualD (inputCell a b)).submatrix denseIndex denseIndex =
      Matrix.blockDiagonal' (fun c => separatedLeft a c ⊗ₖ separatedRight b c) := by
  ext i j
  rw [Matrix.submatrix_apply]
  change (dNum _ _ _ : ℝ) / (dDen : ℝ) = _
  rw [separatedInt_checked]
  rcases i with ⟨c,i⟩
  rcases j with ⟨c',j⟩
  by_cases hc : c = c'
  · subst c'
    simp only [separatedInt, Matrix.blockDiagonal'_apply_eq, Matrix.kroneckerMap_apply,
      separatedLeft, separatedRight, Matrix.of_apply, Int.cast_mul]
    ring
  · simp [separatedInt, Matrix.blockDiagonal'_apply, hc]


theorem aliceMatches_nonnegative (a : Fin 4) (v : Nat) : 0 ≤ aliceMatches a v := by
  unfold aliceMatches
  split <;> decide

theorem const_one_dim_positive {n : Nat} (hn : n = 1) (r : ℝ) (hr : 0 < r) :
    (Matrix.of (fun (_ _ : Fin n) => r)).PosDef := by
  subst n
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · ext i j
    simp [Matrix.conjTranspose_apply]
  · intro x hx
    have hx0 : x 0 ≠ 0 := by
      intro hz
      apply hx
      funext j
      fin_cases j
      exact hz
    have h := mul_pos hr (sq_pos_of_ne_zero hx0)
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_one, pow_two, mul_comm, mul_left_comm] using h

/-- Each Alice factor used in the exact counterexample is either the
    zero matrix (an excluded local history) or positive definite. -/
theorem separatedLeft_zero_or_posDef (a : Fin 4) (c : Fin 9) :
    separatedLeft a c = 0 ∨ (separatedLeft a c).PosDef := by
  by_cases hc : c.val = 8
  · right
    have hh : dims c = 2 := by simp [dims,hc]
    let e := finCongr hh
    have hq : (separatedLeft a c).submatrix e.symm e.symm =
        AliceQ (a.val / 2) (localOutcome a : ℝ) := by
      ext i j
      fin_cases a <;> fin_cases i <;> fin_cases j <;>
        norm_num [separatedLeft, leftInt, AliceQ, localOutcome, z, hc, e, finCongr_apply]
    have ho : (localOutcome a : ℝ) = -1 ∨ (localOutcome a : ℝ) = 1 := by
      unfold localOutcome
      split <;> norm_num
    have hp : ((separatedLeft a c).submatrix e.symm e.symm).PosDef :=
      hq.symm ▸ AliceQ_positive _ _ ho
    simpa using hp.submatrix e.injective
  · have hh : dims c = 1 := by simp [dims,hc]
    let p := ringEdges[c.val]?.getD (8,8)
    let t : Int := if variesOnAlice p.1 p.2 then aliceMatches a p.1 + aliceMatches a p.2
      else aliceMatches a p.1
    have ht : 0 ≤ t := by
      dsimp [t]
      split
      · exact add_nonneg (aliceMatches_nonnegative _ _) (aliceMatches_nonnegative _ _)
      · exact aliceMatches_nonnegative _ _
    have he : separatedLeft a c = Matrix.of (fun _ _ => (t : ℝ)) := by
      ext i j
      simp [separatedLeft,leftInt,hc,t,p]
    by_cases hz : t = 0
    · left
      rw [he]
      ext i j
      simp [hz]
    · right
      rw [he]
      exact const_one_dim_positive hh _ (by exact_mod_cast lt_of_le_of_ne ht (Ne.symm hz))

end BellNoKey
end

