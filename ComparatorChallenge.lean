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
        Measurable (fun ω => score (W ω)) →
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
def Copies (I : Type u) : Nat → Type u :=
  Nat.rec (motive := fun _ => Type u) PUnit.{u+1} (fun _ tail => I × tail)
instance copiesFintype (I : Type*) [Fintype I] (n : Nat) : Fintype (Copies I n) := by
  induction n with
  | zero => dsimp [Copies]; infer_instance
  | succ n ih =>
      letI := ih
      change Fintype (I × Copies I n)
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

end
end BellNoKey

namespace BellNoKey
noncomputable section
open Filter

def coefficient (a b : Fin 4) : Int := sign (cellAt (inputCell a b))

def bellCHSH (p : Fin 4 → Fin 4 → ℝ) : ℝ :=
  ∑ a, ∑ b, (coefficient a b : ℝ) * p a b
def port (x a : Bool) : Fin 4 :=
  if x then (if a then 3 else 2) else (if a then 1 else 0)

def joint (i j : Fin 4) (z : Fin 9) : ℝ := actualWeights (inputCell i j) z

def labelLaw (z : Fin 9) : ℝ :=
  ((if z.val = 8 then 24 else 2999997 : Int) : ℝ) / (mDen : ℝ)

abbrev History (n : Nat) := Copies (Fin 4) n
abbrev Labels (n : Nat) := Copies (Fin 9) n

/-- A local tape records the setting and reply at each used port. -/
inductive Tape : Nat → Type where
  | nil : Tape 0
  | cons {n} (head : Option (Fin 4)) (tail : Tape n) : Tape (n+1)

def blank : (n : Nat) → Tape n
  | 0 => .nil
  | n+1 => .cons none (blank n)

def hit (a i : Fin 4) : ℝ := if i = a then 1 else 0

def pad : Option (Fin 4) → Fin 4 → ℝ
  | none, i => hit (port false false) i + hit (port false true) i
  | some a, i => hit a i

def prepend {n : Nat} (a : Fin 4 → ℝ) (f : History n → ℝ) (i : History (n+1)) : ℝ :=
  a i.1 * f i.2

def matchesTape : {n : Nat} → Tape n → History n → ℝ
  | _, .nil => fun _ => 1
  | _, .cons a t => prepend (pad a) (matchesTape t)

/-- Branch only at an unused port, in any local order. -/
inductive Read : {n : Nat} → Tape n → Tape n → Tape n → Prop where
  | here {n} (x : Bool) (s : Tape n) :
      Read (.cons none s) (.cons (some (port x false)) s) (.cons (some (port x true)) s)
  | next {n} (a : Option (Fin 4)) {s u v : Tape n} (h : Read s u v) :
      Read (.cons a s) (.cons a u) (.cons a v)

/-- Each occurrence is a private branch with its own weight and memory.
    Equal tapes remain distinct occurrences and can act differently. -/
abbrev Ensemble (n : Nat) := Multiset (ℝ × Tape n)

def start (n : Nat) : Ensemble n := {(1, blank n)}

def replay {n : Nat} (s : Ensemble n) (i : History n) : ℝ :=
  (s.map fun b => b.1 * matchesTape b.2 i).sum

/-- Private processing before the next public bit or final key.
    Coins split seed mass. A query splits the possible replies, whose
    probabilities are supplied by the joint box law. -/
inductive Private {n : Nat} : Ensemble n → Ensemble n → Prop where
  | stay (s) : Private s s
  | coin (t : Tape n) (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
      Private {(u+v,t)} ({(u,t)} + {(v,t)})
  | read {s u v : Tape n} (w : ℝ) (h : Read s u v) :
      Private {(w,s)} ({(w,u)} + {(w,v)})
  | add {s t u v} (h : Private s u) (k : Private t v) : Private (s+t) (u+v)
  | seq {s t u} (h : Private s t) (k : Private t u) : Private s u

/-- The ordered public transcript is the path through this binary tree.
    At a send only the sender partitions private branches. At a leaf
    each party privately partitions its own branches by key. A public
    abort is a leaf excluded from the success event. -/
inductive Conversation {n : Nat} {K : Type} [Fintype K] :
    Ensemble n → Ensemble n → {T : Type} → [Fintype T] → (T → ReplayWeights n K) → Prop where
  | finish {s t} (a b : K → Ensemble n) (P : ReplayWeights n K)
      (ha : Private s (∑ k, a k)) (hb : Private t (∑ k, b k))
      (hl : ∀ k, P.l k = replay (a k)) (hr : ∀ k, P.r k = replay (b k)) :
      Conversation s t (fun _ : Unit => P)
  | alice {s t u v} {T U : Type} [Fintype T] [Fintype U]
      {p : T → ReplayWeights n K} {q : U → ReplayWeights n K}
      (step : Private s (u+v)) (left : Conversation u t p) (right : Conversation v t q) :
      Conversation s t (Sum.elim p q)
  | bob {s t u v} {T U : Type} [Fintype T] [Fintype U]
      {p : T → ReplayWeights n K} {q : U → ReplayWeights n K}
      (step : Private t (u+v)) (left : Conversation s u p) (right : Conversation s v q) :
      Conversation s t (Sum.elim p q)

def iidLabels : (n : Nat) → Labels n → ℝ
  | 0, _ => 1
  | n+1, z => labelLaw z.1 * iidLabels n z.2

namespace ReplayWeights
variable {n : Nat} {K : Type} [Fintype K] (P : ReplayWeights n K)

def agreeMass : ℝ := ∑ j, ∑ k, P.bobAlice j k * P.r k j

end ReplayWeights

namespace Success
variable {n : Nat} {K T : Type} [Fintype K] [Fintype T] (P : T → ReplayWeights n K)

def mass : ℝ := ∑ t, (P t).transcriptMass

def agree : ℝ := (∑ t, (P t).agreeMass) / mass P

def law (x : (T × Copies (Fin 9) n) × K) : ℝ :=
  (P x.1.1).eveAlice x.1.2 x.2 / mass P

def view (u : T × Copies (Fin 9) n) : ℝ := (P u.1).eveMass u.2 / mass P

def tv : ℝ :=
  (∑ x, |law P x - view P x.1 / (Fintype.card K : ℝ)|) / ((2 : ℕ) : ℝ)

end Success

/-- Every finite public conversation is normalized. On any event of
    positive success probability the same attack works for all records,
    with Eve given the record and the labels. -/
def ProtocolStatement : Prop :=
  ∀ (n : ℕ) (K T : Type) [Fintype K] [DecidableEq K] [Fintype T]
    (P : T → ReplayWeights n K), Conversation (start n) (start n) P →
    (∀ z, (∑ τ, (P τ).eveMass z) = iidLabels n z) ∧ Success.mass P = 1 ∧
    ∀ (A : Finset T) (_k₀ : K), let Q := fun τ : A => P τ.val
    0 < Success.mass Q →
      ∃ g : A × Labels n → K,
        Success.agree Q ^ 2 ≤ (∑ u, Success.law Q (u, g u)) ∧
        (∑ u, Success.law Q (u, g u)) ≤ 1 / (Fintype.card K : ℝ) + Success.tv Q

/-- The exact Bell violation, individual extension and guessing inequality
    for arbitrary nonnegative factors of a successful public record. -/
def CounterexampleStatement : Prop :=
  (¬ BellLocal counterexampleBehavior) ∧
  bellCHSH counterexampleBehavior = ((2 : ℕ) : ℝ) + 1 / ((1500000 : ℕ) : ℝ) ∧
  (∀ i j z, 0 ≤ joint i j z) ∧
  (∀ i j, (∑ z, joint i j z) = counterexampleBehavior i j) ∧
  (∀ x y, (∑ a : Bool, ∑ b : Bool, counterexampleBehavior (port x a) (port y b)) = 1) ∧
  (∀ x y z, (∑ a : Bool, ∑ b : Bool, joint (port x a) (port y b) z) = labelLaw z) ∧
  (∀ x i z, joint (port x false) i z + joint (port x true) i z =
      joint (port false false) i z + joint (port false true) i z ∧
    joint i (port x false) z + joint i (port x true) z =
      joint i (port false false) z + joint i (port false true) z) ∧
  (∀ (n : ℕ) (K : Type) [Fintype K] [DecidableEq K] (P : ReplayWeights n K) (_k₀ : K),
    0 < P.transcriptMass → ∃ g : Labels n → K,
      (P.agreeMass / P.transcriptMass)^2 ≤ (∑ z, P.eveAlice z (g z)) / P.transcriptMass) ∧
  ProtocolStatement ∧
  (∀ {N : ℕ → ℕ} {K T : ℕ → Type}
    [∀ i, Fintype (K i)] [∀ i, DecidableEq (K i)] [∀ i, Fintype (T i)]
    (P : ∀ i, T i → ReplayWeights (N i) (K i)),
    (∀ i, 0 < Success.mass (P i)) → (∀ i, 2 ≤ Fintype.card (K i)) →
    ¬ (Tendsto (fun i => Success.agree (P i)) atTop (nhds 1) ∧
       Tendsto (fun i => Success.tv (P i)) atTop (nhds 0)))
theorem bell_nonlocal_no_key : CounterexampleStatement := by sorry
end
end BellNoKey
end
