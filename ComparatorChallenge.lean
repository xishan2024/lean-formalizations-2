module
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.SemiringInverse
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section
open scoped BigOperators Matrix
open MeasureTheory

namespace QutritPR
abbrev Context := Fin 31
abbrev Outcome := Fin 3
abbrev Ray := Fin 43
def ray : Context → Outcome → Ray := ![
  ![8,38,42], ![5,26,42], ![7,30,38], ![8,37,40], ![8,39,41],
  ![9,31,38], ![11,35,42], ![0,12,20], ![0,14,23], ![0,29,34],
  ![1,10,19], ![1,13,24], ![1,28,36], ![2,16,18], ![3,15,17],
  ![4,16,21], ![6,15,22], ![15,25,33], ![16,27,32], ![2,13,30],
  ![3,14,31], ![4,6,26], ![5,25,27], ![7,28,32], ![9,29,33],
  ![10,12,35], ![11,34,36], ![17,24,40], ![18,23,41], ![19,22,37], ![20,21,39]]
abbrev Incidence := Context × Outcome
end QutritPR

namespace QutritPR.Wiring
variable {Box Out OutA OutB : Type*} [DecidableEq Box]
inductive Plan (Box Out : Type*) [DecidableEq Box] : Finset Box → Type _
  | stop {s} (out : Out) : Plan Box Out s
  | query {s} (b : Box) (available : b ∈ s) (input : Bool)
      (next : Bool → Plan Box Out (s.erase b)) : Plan Box Out s
namespace Plan
variable {s : Finset Box}
def output : {s : Finset Box} → Plan Box Out s → (Box → Bool) → Out
  | _, .stop out, _ => out
  | _, .query b _ _ next, u => (next (u b)).output u
def inputs : {s : Finset Box} → Plan Box Out s → (Box → Bool) → Box → Bool
  | _, .stop _, _, _ => false
  | _, .query b _ x next, u, v =>
      if v = b then x else (next (u b)).inputs u v
def respond : {s : Finset Box} → Plan Box Out s → (Box → Bool) → (Box → Bool) → Box → Bool
  | _, .stop _, _, v, j => v j
  | _, .query b _ x next, y, v, j =>
      let u := Bool.xor (v b) (x && y b)
      if j = b then u else (next u).respond y v j
end Plan
end QutritPR.Wiring

namespace QutritPR
open Wiring
structure PRWiring (k : Nat) where
  alice : Context → Plan (Fin k) Outcome Finset.univ
  bob : Ray → Plan (Fin k) Bool Finset.univ

def tapeWins {k : Nat} (W : PRWiring k) (i : Incidence) (u : Fin k → Bool) : Prop :=
  let a := W.alice i.1
  let b := W.bob (ray i.1 i.2)
  (a.output u = i.2) ↔ b.output (b.respond (a.inputs u) u) = true
noncomputable def tapeLossCount {k : Nat} (W : PRWiring k) : Nat := by
  classical
  exact (Finset.univ.filter fun p : Incidence × (Fin k → Bool) => ¬ tapeWins W p.1 p.2).card
noncomputable def score {k : Nat} (W : PRWiring k) : ℝ :=
  1 - (tapeLossCount W : ℝ) / ((93 : Nat) * (2^k : Nat))
noncomputable def randomizedScore {k : Nat} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (W : Ω → PRWiring k) : ℝ :=
  ∫ ω, score (W ω) ∂μ

abbrev Coordinate := ℤ × ℤ
def coords : Fin 43 → Fin 3 → Coordinate :=
  ![
    ![(-1, 0), (-1, 0), (-1, 0)], ![(-1, 0), (-1, 0), (1, 0)],
    ![(-1, 0), (-1, 1), (0, -1)], ![(-1, 0), (-1, 1), (0, 1)],
    ![(-1, 0), (0, -1), (-1, 1)], ![(-1, 0), (0, -1), (0, 0)],
    ![(-1, 0), (0, -1), (1, -1)], ![(-1, 0), (0, 0), (0, -1)],
    ![(-1, 0), (0, 0), (0, 0)], ![(-1, 0), (0, 0), (0, 1)],
    ![(-1, 0), (0, 1), (-1, 1)], ![(-1, 0), (0, 1), (0, 0)],
    ![(-1, 0), (0, 1), (1, -1)], ![(-1, 0), (1, -1), (0, -1)],
    ![(-1, 0), (1, -1), (0, 1)], ![(-1, 0), (1, 0), (-1, 0)],
    ![(-1, 0), (1, 0), (1, 0)], ![(-1, 1), (-1, 0), (0, -1)],
    ![(-1, 1), (-1, 0), (0, 1)], ![(-1, 1), (0, -1), (-1, 0)],
    ![(-1, 1), (0, -1), (1, 0)], ![(-1, 1), (0, 1), (-1, 0)],
    ![(-1, 1), (0, 1), (1, 0)], ![(-1, 1), (1, 0), (0, -1)],
    ![(-1, 1), (1, 0), (0, 1)], ![(0, -1), (-1, 0), (-1, 1)],
    ![(0, -1), (-1, 0), (0, 0)], ![(0, -1), (-1, 0), (1, -1)],
    ![(0, -1), (-1, 1), (-1, 0)], ![(0, -1), (-1, 1), (1, 0)],
    ![(0, -1), (0, 0), (-1, 0)], ![(0, -1), (0, 0), (1, 0)],
    ![(0, -1), (1, -1), (-1, 0)], ![(0, -1), (1, -1), (1, 0)],
    ![(0, -1), (1, 0), (-1, 1)], ![(0, -1), (1, 0), (0, 0)],
    ![(0, -1), (1, 0), (1, -1)], ![(0, 0), (-1, 0), (0, -1)],
    ![(0, 0), (-1, 0), (0, 0)], ![(0, 0), (-1, 0), (0, 1)],
    ![(0, 0), (0, -1), (-1, 0)], ![(0, 0), (0, -1), (1, 0)],
    ![(0, 0), (0, 0), (-1, 0)] ]
def integralInner (v w : Fin 3 → Coordinate) : Coordinate :=
  (∑ i, ((v i).1 * (w i).1 + 2 * (v i).2 * (w i).2),
   ∑ i, ((v i).1 * (w i).2 - (v i).2 * (w i).1))
noncomputable def rayVector (r : Fin 43) (i : Fin 3) : ℂ :=
  ⟨(coords r i).1, Real.sqrt 2 * (coords r i).2⟩
noncomputable def rayLengthSq (r : Fin 43) : ℝ :=
  (integralInner (coords r) (coords r)).1
noncomputable def unitRay (r : Fin 43) (i : Fin 3) : ℂ :=
  rayVector r i / (Real.sqrt (rayLengthSq r) : ℂ)
noncomputable def rayProjector (r : Ray) : Matrix Outcome Outcome ℂ :=
  fun i j => unitRay r i * (starRingEnd ℂ) (unitRay r j)
noncomputable def aliceProjector (c : Context) (j : Outcome) : Matrix Outcome Outcome ℂ :=
  (rayProjector (ray c j))ᵀ
noncomputable def entangledCoefficient : ℂ := (1 / Real.sqrt (3 : ℝ) : ℝ)
noncomputable def maxEntangled (i j : Outcome) : ℂ :=
  if i = j then entangledCoefficient else 0
noncomputable def bornExpectation (A B : Matrix Outcome Outcome ℂ) : ℂ :=
  ∑ i, ∑ j, (starRingEnd ℂ) (maxEntangled i j) *
    (∑ k, ∑ l, A i k * B j l * maxEntangled k l)
noncomputable def quantumWinningProbability : ℝ :=
  (∑ p : Incidence, ∑ a, (bornExpectation (aliceProjector p.1 a)
    (if a = p.2 then rayProjector (ray p.1 p.2) else 1 - rayProjector (ray p.1 p.2))).re) / 93
end QutritPR

namespace QutritPR.Palomar
theorem exactQutritPRValue :
    quantumWinningProbability = 1 ∧
      (∀ k : Nat, IsGreatest (Set.range (fun W : PRWiring k => score W))
        (1 - 1 / (93 * (2^k : Nat)))) ∧
      (∀ (k : Nat) (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω)
        [IsProbabilityMeasure μ] (W : Ω → PRWiring k),
        randomizedScore μ W ≤ 1 - 1 / (93 * (2^k : Nat))) := by
  sorry

theorem perfectQutritProjectiveStrategy :
    (∑ i, ∑ j, ((starRingEnd ℂ) (maxEntangled i j)) * maxEntangled i j = 1) ∧
    ∃ (A : Context → Outcome → Matrix Outcome Outcome ℂ)
      (B : Ray → Matrix Outcome Outcome ℂ),
      (∀ c, ∑ a, A c a = 1) ∧
      (∀ c a, (A c a)ᴴ = A c a ∧ A c a * A c a = A c a) ∧
      (∀ r, (B r)ᴴ = B r ∧ B r * B r = B r) ∧
      (∀ r, (1 - B r)ᴴ = 1 - B r ∧ (1 - B r) * (1 - B r) = 1 - B r) ∧
      (∀ c j, (∑ a, (bornExpectation (A c a)
        (if a = j then B (ray c j) else 1 - B (ray c j))).re) = 1) := by
  sorry
end QutritPR.Palomar

namespace BellNoKey
noncomputable section
abbrev Cell := Nat × Nat × Int × Int
def allCells : Array Cell := #[(0,0,-1,-1), (0,0,-1,1), (0,0,1,-1), (0,0,1,1), (0,1,-1,-1), (0,1,-1,1), (0,1,1,-1), (0,1,1,1), (1,0,-1,-1), (1,0,-1,1), (1,0,1,-1), (1,0,1,1), (1,1,-1,-1), (1,1,-1,1), (1,1,1,-1), (1,1,1,1)]
def vertices : Array (Array Int) := #[#[-1, -1, -1, -1], #[-1, -1, -1, 1], #[-1, 1, -1, -1], #[-1, 1, 1, -1], #[1, -1, -1, 1], #[1, -1, 1, 1], #[1, 1, 1, -1], #[1, 1, 1, 1]]
def IntAt (a : Array Int) (i : Nat) : Int := a[i]?.getD 0
def sign (e : Cell) : Int :=
  e.2.2.1 * e.2.2.2 * (if e.1 == 1 && e.2.1 == 1 then -1 else 1)
def rnum (e : Cell) : Int := 3 + 2 * sign e
def active (e : Cell) (v : Nat) : Int :=
  let vs := vertices[v]?.getD #[]
  if IntAt vs e.1 == e.2.2.1 && IntAt vs (2 + e.2.1) == e.2.2.2 then 1 else 0
def cellAt (i : Nat) : Cell := allCells[i]?.getD (0,0,0,0)
def mNum (e : Cell) (v : Nat) : Int :=
  if v == 8 then 2 * rnum e else 2999997 * active e v
def mDen : Int := 24000000
def pNum (e : Cell) : Int := 6000000 + 3000001 * sign e
noncomputable def actualWeights (k : Fin 16) (z : Fin 9) : ℝ :=
  (mNum (cellAt k) z : ℝ) / (mDen : ℝ)

theorem inputCell_lt : ∀ a b : Fin 4,
    (a.val / 2) * 8 + (b.val / 2) * 4 + (a.val % 2) * 2 + b.val % 2 < 16 := by
  decide
def inputCell (a b : Fin 4) : Fin 16 :=
  ⟨(a.val / 2) * 8 + (b.val / 2) * 4 + (a.val % 2) * 2 + b.val % 2, inputCell_lt a b⟩
def inputBit (i : Fin 4) : Fin 2 :=
  ⟨i.val / 2, (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).2 i.isLt⟩
def outcomeBit (i : Fin 4) : Bool := i.val % 2 == 1
abbrev Strategy := (Fin 2 → Bool) × (Fin 2 → Bool)
def localResponseInt (strat : Strategy) (a b : Fin 4) : Int :=
  if strat.1 (inputBit a) == outcomeBit a && strat.2 (inputBit b) == outcomeBit b then 1 else 0
def BellLocal (p : Fin 4 → Fin 4 → ℝ) : Prop :=
  ∃ wts : Strategy → ℝ, (∀ s, 0 ≤ wts s) ∧ (∑ s, wts s) = 1 ∧
    ∀ a b, p a b = ∑ s, wts s * (localResponseInt s a b : ℝ)
def counterexampleBehavior (a b : Fin 4) : ℝ :=
  (pNum (cellAt (inputCell a b)) : ℝ) / (mDen : ℝ)

universe u
def Copies (I : Type u) : Nat → Type u
  | 0 => PUnit
  | n+1 => I × Copies I n
instance copiesFintype (I : Type*) [Fintype I] (n : Nat) : Fintype (Copies I n) := by
  induction n with
  | zero => dsimp [Copies]; infer_instance
  | succ n ih =>
      letI := ih
      dsimp [Copies]
      infer_instance
def singlePathWeights : (n : Nat) → Copies (Fin 4) n → Copies (Fin 4) n →
    Copies (Fin 9) n → List ℝ
  | 0, _, _, _ => []
  | n+1, a,b,z => actualWeights (inputCell a.1 b.1) z.1 ::
      singlePathWeights n a.2 b.2 z.2
def historyRowMass {n : Nat} (f : Copies (Fin 4) n → ℝ)
    (j : Copies (Fin 4) n) (z : Copies (Fin 9) n) : ℝ :=
  ∑ i, f i * (singlePathWeights n i j z).prod
variable {K : Type} [Fintype K]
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
end ReplayWeights

def lookupCopy {I : Type} : (n : Nat) → Copies I n → Fin n → I
  | 0, _, k => Fin.elim0 k
  | n+1, x, k => if h : k.val = 0 then x.1
    else lookupCopy n x.2 ⟨k.val-1, Nat.lt_of_succ_lt_succ
      (lt_of_eq_of_lt (Nat.sub_add_cancel (Nat.pos_of_ne_zero h)) k.isLt)⟩
inductive Action (n : Nat) (Msg Key : Type) where
  | query (index : Fin n) (setting : Bool)
  | send (message : Msg)
  | receive
  | finish (key : Key)
inductive Observation (n : Nat) (Msg : Type) where
  | measured (index : Fin n) (setting output : Bool)
  | sent (message : Msg)
  | received (message : Msg)
def replayLocal {n : Nat} {Msg Key : Type} [DecidableEq Msg]
    (policy : List (Observation n Msg) → Action n Msg Key)
    (side : Bool) (history : Copies (Fin 4) n)
    (fuel : Nat) (seen : List (Observation n Msg))
    (used : List (Fin n)) (record : List (Bool × Msg)) : Option Key :=
  match fuel with
  | fuel+1 =>
    match policy seen with
    | .query i setting =>
      if i ∈ used then none
      else
        let actual := lookupCopy n history i
        if decide (actual.val / 2 = (if setting then 1 else 0)) then
          replayLocal policy side history fuel
            (.measured i setting (actual.val % 2 == 1) :: seen) (i :: used) record
        else none
    | .send message =>
      match record with
      | [] => none
      | (who, actual) :: rest =>
        if who = side ∧ actual = message then
          replayLocal policy side history fuel (.sent message :: seen) used rest
        else none
    | .receive =>
      match record with
      | [] => none
      | (who, message) :: rest =>
        if who = side then none
        else replayLocal policy side history fuel (.received message :: seen) used rest
    | .finish k =>
      if record.isEmpty && (List.finRange n).all (fun i => decide (i ∈ used) ||
        decide ((lookupCopy n history i).val / 2 = 0)) then some k
      else none
  | 0 => none
structure FiniteAdaptive (n : Nat) (Msg Key SeedA SeedB : Type) where
  policyA : SeedA → List (Observation n Msg) → Action n Msg Key
  policyB : SeedB → List (Observation n Msg) → Action n Msg Key
  seedA : SeedA → ℝ
  seedB : SeedB → ℝ
  aNonneg : ∀ s, 0 ≤ seedA s
  bNonneg : ∀ s, 0 ≤ seedB s
  fuelA : Nat
  fuelB : Nat
def FiniteAdaptive.weights {n : Nat} {Msg Key SeedA SeedB : Type}
    [DecidableEq Msg] [DecidableEq Key] [Fintype SeedA] [Fintype SeedB]
    (P : FiniteAdaptive n Msg Key SeedA SeedB) (record : List (Bool × Msg)) :
    ReplayWeights n Key where
  l k i := ∑ s, if replayLocal (P.policyA s) false i P.fuelA [] [] record = some k
    then P.seedA s else 0
  r k j := ∑ s, if replayLocal (P.policyB s) true j P.fuelB [] [] record = some k
    then P.seedB s else 0
  lNonneg k i := Finset.sum_nonneg fun s _ => by split; exact P.aNonneg s; exact le_rfl
  rNonneg k j := Finset.sum_nonneg fun s _ => by split; exact P.bNonneg s; exact le_rfl

def CounterexampleStatement : Prop :=
  (¬ BellLocal counterexampleBehavior) ∧
  ∀ (n : Nat) (Msg K SeedA SeedB : Type) [DecidableEq Msg] [Fintype K] [DecidableEq K]
    [Fintype SeedA] [Fintype SeedB] (P : FiniteAdaptive n Msg K SeedA SeedB)
    (record : List (Bool × Msg)) (k0 : K), 0 < (P.weights record).transcriptMass →
    ∃ g : Copies (Fin 9) n → K,
      ((∑ j, ∑ k, (P.weights record).bobAlice j k * (P.weights record).r k j) /
        (P.weights record).transcriptMass)^2 ≤
      (∑ z, (P.weights record).eveAlice z (g z)) / (P.weights record).transcriptMass
theorem bell_nonlocal_no_key : CounterexampleStatement := by sorry
end
end BellNoKey
end
