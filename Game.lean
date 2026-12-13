module

public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum

@[expose] public section

/-! The explicit 31-context qutrit ray game. -/

namespace QutritPR
open scoped BigOperators

abbrev Context := Fin 31
abbrev Outcome := Fin 3
abbrev Ray := Fin 43

/-- Rows and ray labels are in the order of the paper, shifted to zero-based indexing. -/
def ray : Context → Outcome → Ray := ![
  ![8,38,42], ![5,26,42], ![7,30,38], ![8,37,40], ![8,39,41],
  ![9,31,38], ![11,35,42], ![0,12,20], ![0,14,23], ![0,29,34],
  ![1,10,19], ![1,13,24], ![1,28,36], ![2,16,18], ![3,15,17],
  ![4,16,21], ![6,15,22], ![15,25,33], ![16,27,32], ![2,13,30],
  ![3,14,31], ![4,6,26], ![5,25,27], ![7,28,32], ![9,29,33],
  ![10,12,35], ![11,34,36], ![17,24,40], ![18,23,41], ![19,22,37], ![20,21,39]]

/-- The local question bit on a context. -/
def x (c : Context) : Bool := c == 7 || c == 20

/-- The local question bit on a ray. -/
def y (r : Ray) : Bool := r == 0 || r == 14

/-- The ray coloring used in the attaining wiring. -/
def color : Ray → Fin 3 := ![
  1,2,2,0,1,1,2,2,1,1, 0,0,2,0,2,1,0,2,1,1,
  1,2,0,0,1,0,0,2,0,0, 1,2,1,2,2,1,1,2,0,0, 0,2,2]

/-- The modified color is the original color minus the product of local bits. -/
def modified (c : Context) (j : Outcome) : Fin 3 :=
  color (ray c j) - (if x c && y (ray c j) then 1 else 0)

/-- Context–slot incidences; each row has three distinct labels. -/
abbrev Incidence := Context × Outcome

def sign (c : Context) : Int := if c.val < 19 then 1 else -1

def signedRayDegree (r : Ray) : Int :=
  ∑ c : Context, ∑ j : Outcome, if ray c j = r then sign c else 0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem ray_injective_all : ∀ c : Context, ∀ i j : Outcome, ray c i = ray c j → i = j := by
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem modified_injective_all : ∀ c : Context, ∀ i j : Outcome, modified c i = modified c j → i = j := by
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem exceptional_incidence :
    ∀ c : Context, ∀ j : Outcome,
      (x c && y (ray c j)) = true →
      (c = 7 ∧ j = 0 ∧ color (ray c j) = 1) ∨ (c = 20 ∧ j = 1 ∧ color (ray c j) = 2) := by
  decide

set_option maxRecDepth 8192 in
theorem sign_total : ∑ c : Context, sign c = 7 := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem signedRayDegree_dvd_three : ∀ r : Ray, 3 ∣ signedRayDegree r := by
  decide

theorem incidence_count : Fintype.card Incidence = 93 := by decide

end QutritPR

end
