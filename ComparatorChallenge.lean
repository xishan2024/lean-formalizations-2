module
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
public import Std.Tactic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.SemiringInverse
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Lean
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.FieldSimp
public import Lean.Elab.Tactic.Omega
@[expose] public section
section
namespace QutritPR
open scoped BigOperators Matrix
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
end
section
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
private theorem xor_eq_iff (u v w : Bool) : Bool.xor u v = w ↔ u = Bool.xor v w := by
  cases u <;> cases v <;> cases w <;> decide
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
def Joint := { z : (Box → Bool) × (Box → Bool) // Compatible a b z.1 z.2 }
def jointLeftEquiv : Joint a b ≃ (Box → Bool) where
  toFun z := z.val.1
  invFun u := ⟨(u, b.respond (a.inputs u) u),
    (compatible_right_iff a b u _).mpr rfl⟩
  left_inv z := Subtype.ext (Prod.ext rfl
    ((compatible_right_iff a b _ _).mp z.property).symm)
  right_inv _ := rfl
def jointRightEquiv : Joint a b ≃ (Box → Bool) where
  toFun z := z.val.2
  invFun v := ⟨(a.respond (b.inputs v) v, v),
    (compatible_left_iff a b _ v).mpr rfl⟩
  left_inv z := Subtype.ext (Prod.ext
    ((compatible_left_iff a b _ _).mp z.property).symm rfl)
  right_inv _ := rfl
def replyEquiv : (Box → Bool) ≃ (Box → Bool) :=
  (jointLeftEquiv a b).symm.trans (jointRightEquiv a b)
end Joint
end QutritPR.Wiring
end
section
namespace QutritPR
open scoped BigOperators Matrix
def Word : Nat → Type
  | 0 => Unit
  | k+1 => Bool × Word k
def bit (b : Bool) : Nat := if b then 1 else 0
def encode : {k : Nat} → Word k → Nat
  | 0, _ => 0
  | _+1, (u, rest) => bit u + 2 * encode rest
theorem encode_lt : {k : Nat} → (w : Word k) → encode w < 2^k
  | 0, _ => by simp [encode]
  | k+1, (u, rest) => by
    have h := encode_lt rest
    cases u <;> simp [encode, bit, Nat.pow_succ] <;> omega
def decodeNat : (k : Nat) → Nat → Word k
  | 0, _ => ()
  | k+1, n => (n % 2 == 1, decodeNat k (n / 2))
def decode {k : Nat} (x : Fin (2^k)) : Word k := decodeNat k x.val
theorem encode_decodeNat : (k n : Nat) → n < 2^k → encode (decodeNat k n) = n
  | 0, n, h => by simp at h; simp [encode, h]
  | k+1, n, h => by
    have h' : n / 2 < 2^k := by rw [Nat.pow_succ] at h; omega
    have hb : bit (n % 2 == 1) = n % 2 := by
      by_cases ht : n % 2 = 1
      · simp [bit, ht]
      · have hz : n % 2 = 0 := by omega
        simp [bit, hz]
    simp only [decodeNat, encode, hb, encode_decodeNat k (n / 2) h']
    omega
theorem encode_injective : {k : Nat} → (a b : Word k) → encode a = encode b → a = b
  | 0, (), (), _ => rfl
  | k+1, (u, a), (v, b), h => by
    change bit u + 2 * encode a = bit v + 2 * encode b at h
    have hbit : bit u = bit v := by
      have hu : bit u < 2 := by cases u <;> decide
      have hv : bit v < 2 := by cases v <;> decide
      omega
    have huv : u = v := by cases u <;> cases v <;> simp_all [bit]
    have hab : encode a = encode b := by omega
    have e := encode_injective a b hab
    rw [huv, e]
theorem encode_decode {k : Nat} (x : Fin (2^k)) : encode (decode x) = x.val :=
  encode_decodeNat k x.val x.isLt
theorem decode_encode {k : Nat} (x : Word k) : decode ⟨encode x, encode_lt x⟩ = x :=
  encode_injective _ _ (encode_decode _)
def getBit : {k : Nat} → Word k → Fin k → Bool
  | 0, _, i => Fin.elim0 i
  | _+1, (u, rest), i => Fin.cases u (getBit rest) i
def ofBits : (k : Nat) → (Fin k → Bool) → Word k
  | 0, _ => ()
  | k+1, f => (f 0, ofBits k (fun i => f i.succ))
@[simp] theorem getBit_ofBits : (k : Nat) → (f : Fin k → Bool) → (i : Fin k) →
    getBit (ofBits k f) i = f i
  | 0, _, i => Fin.elim0 i
  | k+1, f, i => by
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · exact getBit_ofBits k (fun j => f j.succ) j
theorem word_ext : {k : Nat} → (w z : Word k) →
    (∀ i, getBit w i = getBit z i) → w = z
  | 0, (), (), _ => rfl
  | _+1, (u, w), (v, z), h => by
    have h₀ : u = v := h 0
    have h₁ : w = z := word_ext w z (fun i => h i.succ)
    rw [h₀, h₁]
theorem ofBits_getBit {k : Nat} (w : Word k) : ofBits k (getBit w) = w :=
  word_ext _ _ (getBit_ofBits k (getBit w))
end QutritPR
end
section
namespace QutritPR
open scoped BigOperators Matrix
structure Coupled (m : Nat) where
  alice : Context → Fin m → Outcome
  bob : Ray → Fin m → Bool
  couple : Context → Ray → (Fin m ≃ Fin m)
def wins {m : Nat} (S : Coupled m) (i : Incidence) (u : Fin m) : Prop :=
  (S.alice i.1 u = i.2) ↔ S.bob (ray i.1 i.2) (S.couple i.1 (ray i.1 i.2) u) = true
noncomputable def lossCount {m : Nat} (S : Coupled m) : Nat := by
  classical
  exact (Finset.univ.filter fun p : Incidence × Fin m => ¬ wins S p.1 p.2).card
end QutritPR
end
section
namespace QutritPR
open scoped BigOperators Matrix
open Wiring
structure PRWiring (k : Nat) where
  alice : Context → Plan (Fin k) Outcome Finset.univ
  bob : Ray → Plan (Fin k) Bool Finset.univ
def wordIndex (k : Nat) (w : Word k) : Fin (2^k) := ⟨encode w, encode_lt w⟩
def index (k : Nat) : (Fin k → Bool) ≃ Fin (2^k) where
  toFun u := wordIndex k (ofBits k u)
  invFun i := getBit (decode i)
  left_inv u := by funext j; simp [wordIndex, decode_encode]
  right_inv i := by apply Fin.ext; simp [wordIndex, ofBits_getBit, encode_decode]
def PRWiring.coupled {k : Nat} (W : PRWiring k) : Coupled (2^k) where
  alice c i := (W.alice c).output ((index k).symm i)
  bob r i := (W.bob r).output ((index k).symm i)
  couple c r := (index k).symm.trans ((replyEquiv (W.alice c) (W.bob r)).trans (index k))
end QutritPR
end
section
namespace QutritPR
open scoped BigOperators Matrix
abbrev Coordinate := ℤ × ℤ
def coords : Fin 43 → Fin 3 → Coordinate :=
  ![
    ![(-1, 0), (-1, 0), (-1, 0)],
    ![(-1, 0), (-1, 0), (1, 0)],
    ![(-1, 0), (-1, 1), (0, -1)],
    ![(-1, 0), (-1, 1), (0, 1)],
    ![(-1, 0), (0, -1), (-1, 1)],
    ![(-1, 0), (0, -1), (0, 0)],
    ![(-1, 0), (0, -1), (1, -1)],
    ![(-1, 0), (0, 0), (0, -1)],
    ![(-1, 0), (0, 0), (0, 0)],
    ![(-1, 0), (0, 0), (0, 1)],
    ![(-1, 0), (0, 1), (-1, 1)],
    ![(-1, 0), (0, 1), (0, 0)],
    ![(-1, 0), (0, 1), (1, -1)],
    ![(-1, 0), (1, -1), (0, -1)],
    ![(-1, 0), (1, -1), (0, 1)],
    ![(-1, 0), (1, 0), (-1, 0)],
    ![(-1, 0), (1, 0), (1, 0)],
    ![(-1, 1), (-1, 0), (0, -1)],
    ![(-1, 1), (-1, 0), (0, 1)],
    ![(-1, 1), (0, -1), (-1, 0)],
    ![(-1, 1), (0, -1), (1, 0)],
    ![(-1, 1), (0, 1), (-1, 0)],
    ![(-1, 1), (0, 1), (1, 0)],
    ![(-1, 1), (1, 0), (0, -1)],
    ![(-1, 1), (1, 0), (0, 1)],
    ![(0, -1), (-1, 0), (-1, 1)],
    ![(0, -1), (-1, 0), (0, 0)],
    ![(0, -1), (-1, 0), (1, -1)],
    ![(0, -1), (-1, 1), (-1, 0)],
    ![(0, -1), (-1, 1), (1, 0)],
    ![(0, -1), (0, 0), (-1, 0)],
    ![(0, -1), (0, 0), (1, 0)],
    ![(0, -1), (1, -1), (-1, 0)],
    ![(0, -1), (1, -1), (1, 0)],
    ![(0, -1), (1, 0), (-1, 1)],
    ![(0, -1), (1, 0), (0, 0)],
    ![(0, -1), (1, 0), (1, -1)],
    ![(0, 0), (-1, 0), (0, -1)],
    ![(0, 0), (-1, 0), (0, 0)],
    ![(0, 0), (-1, 0), (0, 1)],
    ![(0, 0), (0, -1), (-1, 0)],
    ![(0, 0), (0, -1), (1, 0)],
    ![(0, 0), (0, 0), (-1, 0)]
  ]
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
end
section
namespace QutritPR
open scoped BigOperators Matrix
open MeasureTheory
noncomputable def score {k : Nat} (W : PRWiring k) : ℝ :=
  1 - (lossCount W.coupled : ℝ) / (93 * (2^k : Nat))
noncomputable def randomizedScore {k : Nat} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (W : Ω → PRWiring k) : ℝ :=
  ∫ ω, score (W ω) ∂μ
end QutritPR
end
section
open MeasureTheory
open scoped BigOperators Matrix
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
end
section
namespace BellNoKey
set_option maxHeartbeats 0
set_option maxRecDepth 12000
abbrev Cell := Nat × Nat × Int × Int
def allCells : Array Cell := #[(0,0,-1,-1), (0,0,-1,1), (0,0,1,-1), (0,0,1,1), (0,1,-1,-1), (0,1,-1,1), (0,1,1,-1), (0,1,1,1), (1,0,-1,-1), (1,0,-1,1), (1,0,1,-1), (1,0,1,1), (1,1,-1,-1), (1,1,-1,1), (1,1,1,-1), (1,1,1,1)]
def vertices : Array (Array Int) := #[#[-1, -1, -1, -1], #[-1, -1, -1, 1], #[-1, 1, -1, -1], #[-1, 1, 1, -1], #[1, -1, -1, 1], #[1, -1, 1, 1], #[1, 1, 1, -1], #[1, 1, 1, 1]]
def ringEdges : Array (Nat × Nat) := #[(0,1), (0,2), (1,4), (2,3), (3,6), (4,5), (5,7), (6,7)]
def losingCells : Array Cell := #[(1,1,-1,-1), (0,1,-1,1), (1,0,1,-1), (0,0,-1,1), (0,0,1,-1), (1,0,-1,1), (0,1,1,-1), (1,1,1,1)]
def IntAt (a : Array Int) (i : Nat) : Int := a[i]?.getD 0
def h (i : Nat) : Int := if i == 0 || i == 3 then 1 else 0
def z (x i j : Nat) : Int :=
  if x == 0 then (if i == j then (if i == 0 then 1 else -1) else 0)
  else (if i == j then 0 else 1)
def sign (e : Cell) : Int :=
  e.2.2.1 * e.2.2.2 * (if e.1 == 1 && e.2.1 == 1 then -1 else 1)
def rnum (e : Cell) : Int := 3 + 2 * sign e
def active (e : Cell) (v : Nat) : Int :=
  let vs := vertices[v]?.getD #[]
  if IntAt vs e.1 == e.2.2.1 && IntAt vs (2 + e.2.1) == e.2.2.2 then 1 else 0
def objQ (e : Cell) (i j : Nat) : Int :=
  let i0 := i / 2; let j0 := j / 2; let i1 := i % 2; let j1 := j % 2
  (50 * (if i0 == j0 then 1 else 0) + e.2.2.1 * 43 * z e.1 i0 j0) *
  (12 * (if i1 == j1 then 1 else 0) + e.2.2.2 * 7 *
    (z 0 i1 j1 + (if e.2.1 == 0 then 1 else -1) * z 1 i1 j1))
def cellAt (i : Nat) : Cell := allCells[i]?.getD (0,0,0,0)
def summation (n : Nat) (f : Nat → Int) : Int :=
  (List.range n).foldl (fun a i => a + f i) 0
def ellNum (i : Nat) : Int := if i < 8 then 1 else h (i - 8)
def mNum (e : Cell) (v : Nat) : Int :=
  if v == 8 then 2 * rnum e else 2999997 * active e v
def wNum (v i : Nat) : Int :=
  if v == 8 then (if i < 8 then 0 else 2999997 * h (i - 8))
  else if i < 8 then
    let p := ringEdges[i]?.getD (8,8)
    if v == p.1 || v == p.2 then 2999700 else 0
  else
    let e := losingCells[v]?.getD (0,0,0,0)
    summation 4 (fun j => (objQ e (i - 8) j - rnum e * h (i - 8) * h j) * h j)
def dNum (e : Cell) (i j : Nat) : Int :=
  if i < 8 then
    if i == j then
      let p := ringEdges[i]?.getD (8,8)
      2999700 * (active e p.1 + active e p.2)
    else 0
  else if j < 8 then 0
  else objQ e (i - 8) (j - 8)
def dDen : Int := 48000000
def ellDen : Int := 1
def mDen : Int := 24000000
def wDen : Int := 5999994
def pNum (e : Cell) : Int := 6000000 + 3000001 * sign e
def chshNumerator : Int := summation 16 (fun i => sign (cellAt i) * pNum (cellAt i))
def residual (e : Cell) (i j : Nat) : Int :=
  mDen * wDen * wDen * dNum e i j -
    dDen * summation 9 (fun v => mNum e v * wNum v i * wNum v j)
def cellsOK (k : Nat) : Bool :=
  let e := cellAt k
  (summation 9 (fun v => mNum e v) == pNum e) &&
  ((List.range 9).all (fun v => decide (0 ≤ mNum e v) &&
      (summation 12 (fun i => ellNum i * wNum v i) == ellDen * wDen))) &&
  ((List.range 12).all (fun i =>
    mDen * wDen * summation 12 (fun j => dNum e i j * ellNum j) ==
      dDen * ellDen * summation 9 (fun v => mNum e v * wNum v i)))
def GramOK (k : Nat) (scale : Int) (rows : Array (Int × Array Int)) : Bool :=
  decide (0 < scale) && rows.toList.all (fun r => decide (0 < r.1) && r.2.size == 12) &&
    (List.range 12).all (fun i => (List.range 12).all (fun j =>
      scale * residual (cellAt k) i j ==
        rows.toList.foldl (fun a r => a + r.1 * IntAt r.2 i * IntAt r.2 j) 0))
def gram0 : Array (Int × Array Int) := #[(810276017562467465400730540098117953268313377600000000, #[1000098, -499950, -499950, 0, 0, 0, 0, 0, -13, 86, 86, -185]), (18818159905316689658821993845216319635600000000, #[0, 5683681872, -1893560625, -3787871175, 0, 0, 0, 0, 84614, 325725, 325725, -2334686]), (5893820030899130234783638961401200000000, #[0, 0, 4789763850861, -4781240578125, 0, 0, 0, 0, -706480514, 1879664931, 4759779819, -7816792222]), (238133904528448458006198148596454084800000000, #[0, 0, 0, 1420920468, 0, 0, 0, 0, -19856909, 38755851, 518901720, -1401063559]), (18058737540168388145134482399903024000000, #[0, 0, 0, 0, 0, 0, 0, 0, 21055721401, -34308227607, 6516221541, -21055721401]), (130800713979513263228865504000000, #[0, 0, 0, 0, 0, 0, 0, 0, 0, 330263513460857, -18710150837871, 0]), (60523007870893777471708158924206640165040267270200245568000000, #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0])]
theorem data0 : cellsOK 0 = true := by decide +kernel
theorem psd0 : GramOK 0 312668703200730395429934755661713993669 gram0 = true := by decide +kernel
def gram1 : Array (Int × Array Int) := #[(6550896475824173272800000000, #[0, 0, 0, 3000294, -2999700, 0, 0, 0, -131, -49, -651, -463]), (66170605302299974228552800000000, #[0, 0, 0, 0, 594, 0, 0, 0, -131, -49, -651, -463]), (1080603268608402787248000000, #[0, 0, 0, 0, 0, 0, 0, 0, 61247, 22687, -85281, -61247]), (30548386903134548448000000, #[0, 0, 0, 0, 0, 0, 0, 0, 0, 147083, -4557, 0]), (33557867426114763185963646289152000000, #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0])]
theorem data1 : cellsOK 1 = true := by decide +kernel
theorem psd1 : GramOK 1 45501390522551 gram1 = true := by decide +kernel
def gram2 : Array (Int × Array Int) := #[(25038317962766598890400000000, #[0, 0, 3000294, 0, 0, -2999700, 0, 0, -463, 651, 49, -131]), (252912049741905415391930400000000, #[0, 0, 0, 0, 0, 594, 0, 0, -463, 651, 49, -131]), (4130196276322329477264000000, #[0, 0, 0, 0, 0, 0, 0, 0, 61247, -85281, 22687, -61247]), (405857140284501857952000000, #[0, 0, 0, 0, 0, 0, 0, 0, 0, 562169, -343, 0]), (2525860989062401530126295957248000000, #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0])]
theorem data2 : cellsOK 2 = true := by decide +kernel
theorem psd2 : GramOK 2 173911813116893 gram2 = true := by decide +kernel
def gram3 : Array (Int × Array Int) := #[(9429951788571523598435307223782859153939624800000000, #[0, 0, 0, 0, 3000294, 0, 0, -2999700, -463, -651, -49, -131]), (9429951788571523598435307223782859153939624800000000, #[0, 0, 0, 0, 0, 3000294, -2999700, 0, -647, -135, 467, 53]), (1477892393771086399619492830152992289600000000, #[0, 0, 0, 0, 0, 0, 7580242494, -7575742350, -4901672, -340875, 1179175, 401528]), (12481128528964445561352219558513633600000000, #[0, 0, 0, 0, 0, 0, 0, 2841840936, -2801894795, -1038369702, -78458127, -39946141]), (3783000326004673471565947824662736000000, #[0, 0, 0, 0, 0, 0, 0, 0, 21055721401, 6516221541, -34308227607, -21055721401]), (58087672486458272062790112000000, #[0, 0, 0, 0, 0, 0, 0, 0, 0, 467365858459173, -6236716945957, 0]), (2986426664010117418524912739488980295983580245207758656000000, #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0])]
theorem data3 : cellsOK 3 = true := by decide +kernel
theorem psd3 : GramOK 3 65498809288791089802773984274709276891 gram3 = true := by decide +kernel
def gram4 : Array (Int × Array Int) := #[(574456481499822875114393226589536535614363566086063200000000, #[3000294, -2999700, 0, 0, 0, 0, 0, 0, 53, 467, -135, -647]), (90030668618051940600081171122013105918701486400000000, #[0, 7580242494, 0, -7575742350, 0, 0, 0, 0, 401528, 1179175, -340875, -4901672]), (14098736559954489215491107999624961346400000000, #[0, 0, 0, 19159055403444, -19140112297350, 0, 0, 0, 516165511, -315011683, -4153137933, -19459271605]), (3038910340688020258025854749789507931516564800000000, #[0, 0, 0, 0, 1420920468, 0, 0, 0, -20031157, -39244503, -519390372, -1400889311]), (230453888366965400224300072108484855225424000000, #[0, 0, 0, 0, 0, 0, 0, 0, 21055721401, 34308227607, -6516221541, -21055721401]), (1669193822143175561218946028335904000000, #[0, 0, 0, 0, 0, 0, 0, 0, 0, 330263513460857, -18710150837871, 0]), (772355347016238178032360385595583331676776779768837173979442368000000, #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0])]
theorem data4 : cellsOK 4 = true := by decide +kernel
theorem psd4 : GramOK 4 3990075068259344032450193324098369534821886819 gram4 = true := by decide +kernel
def gram5 : Array (Int × Array Int) := #[(6550896475824173272800000000, #[3000294, 0, -2999700, 0, 0, 0, 0, 0, -131, 49, 651, -463]), (66170605302299974228552800000000, #[0, 0, 594, 0, 0, 0, 0, 0, -131, 49, 651, -463]), (1080603268608402787248000000, #[0, 0, 0, 0, 0, 0, 0, 0, 61247, -22687, 85281, -61247]), (30548386903134548448000000, #[0, 0, 0, 0, 0, 0, 0, 0, 0, 147083, -4557, 0]), (33557867426114763185963646289152000000, #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0])]
theorem data5 : cellsOK 5 = true := by decide +kernel
theorem psd5 : GramOK 5 45501390522551 gram5 = true := by decide +kernel
def gram6 : Array (Int × Array Int) := #[(25038317962766598890400000000, #[0, 0, 0, 0, 3000294, 0, 0, -2999700, -463, -651, -49, -131]), (252912049741905415391930400000000, #[0, 0, 0, 0, 0, 0, 0, 594, -463, -651, -49, -131]), (4130196276322329477264000000, #[0, 0, 0, 0, 0, 0, 0, 0, 61247, 85281, -22687, -61247]), (405857140284501857952000000, #[0, 0, 0, 0, 0, 0, 0, 0, 0, 562169, -343, 0]), (2525860989062401530126295957248000000, #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0])]
theorem data6 : cellsOK 6 = true := by decide +kernel
theorem psd6 : GramOK 6 173911813116893 gram6 = true := by decide +kernel
def gram7 : Array (Int × Array Int) := #[(30108544157513840551070950328449011026825132257802400000000, #[0, 0, 3000294, 0, 0, -2999700, 0, 0, -463, 651, 49, -131]), (4718707942053132235148292736160773420749124800000000, #[0, 0, 0, 0, 0, 7580242494, -7575742350, 0, -3972380, 2946933, 1426883, -527764]), (738946196885543199809746415076496144800000000, #[0, 0, 0, 0, 0, 0, 19159055403444, -19140112297350, -18286853597, 7441005825, 3602879575, -656252497]), (159276062034228956328807708415257516654993600000000, #[0, 0, 0, 0, 0, 0, 0, 1420920468, -1401063559, 518901720, 38755851, -19856909]), (12078601769888259754444466869296137253168000000, #[0, 0, 0, 0, 0, 0, 0, 0, 21055721401, -6516221541, 34308227607, -21055721401]), (185465980238130617913216225370656000000, #[0, 0, 0, 0, 0, 0, 0, 0, 0, 467365858459173, -6236716945957, 0]), (9535251197731335531263708464143004094775021972454779925672128000000, #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0])]
theorem data7 : cellsOK 7 = true := by decide +kernel
theorem psd7 : GramOK 7 209128724722237385360954351753301085942028933 gram7 = true := by decide +kernel
def gram8 : Array (Int × Array Int) := #[(114499439775007782942273237566273541844908475043064609600000000, #[1000098, -499950, -499950, 0, 0, 0, 0, 0, -13, 86, 86, -185]), (498464464107321582619414396756240088812385647200000000, #[0, 7580242494, -7574242500, 0, 0, 0, 0, 0, 70753, 3661717, 621015, -6070747]), (156118337713619902457266220553854045354400000000, #[0, 0, 19159055403444, 0, 0, -19140112297350, 0, 0, -3949610347, 10734363675, 6896237425, -14993495747]), (8412626706503896835140308069632528980045105200000000, #[0, 0, 0, 0, 0, 2841840936, 0, 0, -863262897, 1861352519, 901060781, -1978578039]), (33751426857741349196493778090571467907989344000000, #[0, 0, 0, 0, 0, 0, 0, 0, 9551839171, 512534936, -5144535947, -9551839171]), (2841603768648501253027491453000408000000, #[0, 0, 0, 0, 0, 0, 0, 0, 0, 1578481286764372, -567118142919473, 0]), (894709489898279013821024843087018096979205621619846312223030984000000, #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0])]
theorem data8 : cellsOK 8 = true := by decide +kernel
theorem psd8 : GramOK 8 44182958122541021303506186386278036126666543749 gram8 = true := by decide +kernel
def gram9 : Array (Int × Array Int) := #[(31043295784798771874400000000, #[0, 0, 0, 0, 0, 3000294, -2999700, 0, -647, -135, 467, 53]), (313568330722252394703314400000000, #[0, 0, 0, 0, 0, 0, 594, 0, -647, -135, 467, 53]), (2161522453675880799504000000, #[0, 0, 0, 0, 0, 0, 0, 0, 145097, 120555, -183149, -145097]), (174562210875054562560000, #[0, 0, 0, 0, 0, 0, 0, 0, 0, 7355225, 8896793, 0]), (22260042927483022226692814537410560000, #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0])]
theorem data9 : cellsOK 9 = true := by decide +kernel
theorem psd9 : GramOK 9 215621347371923 gram9 = true := by decide +kernel
def gram10 : Array (Int × Array Int) := #[(2964817234659958119842400000000, #[0, 3000294, 0, -2999700, 0, 0, 0, 0, 53, -467, 135, -647]), (29947618887300236968528082400000000, #[0, 0, 0, 594, 0, 0, 0, 0, 53, -467, 135, -647]), (206438100779906397786384000000, #[0, 0, 0, 0, 0, 0, 0, 0, 145097, -183149, 120555, -145097]), (4364055271876364064000000, #[0, 0, 0, 0, 0, 0, 0, 0, 0, 28098689, 8896793, 0]), (556501073187075555667320363435264000000, #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0])]
theorem data10 : cellsOK 10 = true := by decide +kernel
theorem psd10 : GramOK 10 20593106198534483 gram10 = true := by decide +kernel
def gram11 : Array (Int × Array Int) := #[(156594190977369481174856912819083230746440365600000000, #[0, 0, 0, 3000294, -2999700, 0, 0, 0, -131, -49, -651, -463]), (24541945594532974004845868250012593611200000000, #[0, 0, 0, 0, 7580242494, 0, 0, -7575742350, -1830922, -1891575, -3411625, -2669222]), (156594190977369481174856912819083230746440365600000000, #[0, 0, 0, 0, 0, 0, 3000294, -2999700, -647, 135, -467, 53]), (51815541274729627172641720445984194800000000, #[0, 0, 0, 0, 0, 0, 0, 5683681872, -3958668765, -1802037079, -3721860229, -1725013107]), (830877365715487649229561252883833312000000, #[0, 0, 0, 0, 0, 0, 0, 0, 9551839171, -5144535947, 512534936, -9551839171]), (273841884579017568296010528000000, #[0, 0, 0, 0, 0, 0, 0, 0, 0, 403225392655891, -567118142919473, 0]), (86222060784007621789455452853829411888973397289743387744000000, #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0])]
theorem data11 : cellsOK 11 = true := by decide +kernel
theorem psd11 : GramOK 11 1087676085787600156981623244892207211377 gram11 = true := by decide +kernel
def gram12 : Array (Int × Array Int) := #[(2964817234659958119842400000000, #[3000294, -2999700, 0, 0, 0, 0, 0, 0, 53, 467, -135, -647]), (29947618887300236968528082400000000, #[0, 594, 0, 0, 0, 0, 0, 0, 53, 467, -135, -647]), (206438100779906397786384000000, #[0, 0, 0, 0, 0, 0, 0, 0, 145097, 183149, -120555, -145097]), (4364055271876364064000000, #[0, 0, 0, 0, 0, 0, 0, 0, 0, 28098689, 8896793, 0]), (556501073187075555667320363435264000000, #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0])]
theorem data12 : cellsOK 12 = true := by decide +kernel
theorem psd12 : GramOK 12 20593106198534483 gram12 = true := by decide +kernel
def gram13 : Array (Int × Array Int) := #[(499983798386576853772397167234276541370771825030712800000000, #[3000294, 0, -2999700, 0, 0, 0, 0, 0, -131, 49, 651, -463]), (78359070036797334980034193438339959675236865600000000, #[0, 0, 7580242494, 0, 0, -7575742350, 0, 0, -1830922, 1891575, 3411625, -2669222]), (12270972797266487002422934125006296805600000000, #[0, 0, 0, 0, 0, 19159055403444, -19140112297350, 0, -11705627855, 8068655433, 11906781683, -7237478239]), (661236309461812202449218591855080850295174800000000, #[0, 0, 0, 0, 0, 0, 2841840936, 0, -1979555343, 900712285, 1861004023, -862285593]), (2652877598530449042182044630566434680052256000000, #[0, 0, 0, 0, 0, 0, 0, 0, 9551839171, 5144535947, -512534936, -9551839171]), (874339621122615770162305062461664000000, #[0, 0, 0, 0, 0, 0, 0, 0, 0, 403225392655891, -567118142919473, 0]), (275295227661008927329546105565236337532063268190721942222471072000000, #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0])]
theorem data13 : cellsOK 13 = true := by decide +kernel
theorem psd13 : GramOK 13 3472800730296054400020816538556267393538802351 gram13 = true := by decide +kernel
def gram14 : Array (Int × Array Int) := #[(6361079987500432385681846531459641213606026391281367200000000, #[0, 3000294, 0, -2999700, 0, 0, 0, 0, 53, -467, 135, -647]), (996928928214643165238828793512480177624771294400000000, #[0, 0, 0, 7580242494, -7575742350, 0, 0, 0, -63164, -2482333, -962283, -4436980]), (156118337713619902457266220553854045354400000000, #[0, 0, 0, 0, 19159055403444, 0, 0, -19140112297350, -3949610347, -10734363675, -6896237425, -14993495747]), (8412626706503896835140308069632528980045105200000000, #[0, 0, 0, 0, 0, 0, 0, 2841840936, -863262897, -1861352519, -901060781, -1978578039]), (33751426857741349196493778090571467907989344000000, #[0, 0, 0, 0, 0, 0, 0, 0, 9551839171, -512534936, 5144535947, -9551839171]), (2841603768648501253027491453000408000000, #[0, 0, 0, 0, 0, 0, 0, 0, 0, 1578481286764372, -567118142919473, 0]), (894709489898279013821024843087018096979205621619846312223030984000000, #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0])]
theorem data14 : cellsOK 14 = true := by decide +kernel
theorem psd14 : GramOK 14 44182958122541021303506186386278036126666543749 gram14 = true := by decide +kernel
def gram15 : Array (Int × Array Int) := #[(31043295784798771874400000000, #[0, 0, 0, 0, 0, 0, 3000294, -2999700, -647, 135, -467, 53]), (313568330722252394703314400000000, #[0, 0, 0, 0, 0, 0, 0, 594, -647, 135, -467, 53]), (2161522453675880799504000000, #[0, 0, 0, 0, 0, 0, 0, 0, 145097, -120555, 183149, -145097]), (174562210875054562560000, #[0, 0, 0, 0, 0, 0, 0, 0, 0, 7355225, 8896793, 0]), (22260042927483022226692814537410560000, #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0])]
theorem data15 : cellsOK 15 = true := by decide +kernel
theorem psd15 : GramOK 15 215621347371923 gram15 = true := by decide +kernel
end BellNoKey
end
section
open scoped BigOperators Kronecker
open Matrix
namespace BellNoKey
def productVector {I J : Type*} (u : I → ℝ) (v : J → ℝ) : I × J → ℝ :=
  fun i => u i.1 * v i.2
def gramMoment {K I : Type*} [Fintype K] (m : K → ℝ) (w : K → I → ℝ) :
    Matrix I I ℝ := ∑ k, m k • vecMulVec (w k) (w k)
theorem gramMoment_psd {K I : Type*} [Fintype K] [Fintype I]
    (m : K → ℝ) (w : K → I → ℝ) (hm : ∀ k, 0 ≤ m k) :
    (gramMoment m w).PosSemidef := by
  unfold gramMoment
  apply Matrix.posSemidef_sum
  intro k _
  have hk : (vecMulVec (w k) (w k)).PosSemidef := by simpa using Matrix.posSemidef_vecMulVec_self_star (w k)
  exact hk.smul (hm k)
theorem kronecker_gap_psd {I J : Type*} [Fintype I] [Fintype J]
    (A B : Matrix I I ℝ) (C D : Matrix J J ℝ)
    (hB : B.PosSemidef) (hD : D.PosSemidef)
    (hAB : (A - B).PosSemidef) (hCD : (C - D).PosSemidef) :
    (A ⊗ₖ C - B ⊗ₖ D).PosSemidef := by
  have hC : C.PosSemidef := by simpa using hCD.add hD
  have h := (hAB.kronecker hC).add (hB.kronecker hCD)
  convert h using 1
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.kroneckerMap_apply]
  ring
theorem gramMoment_product {I J U V : Type*} [Fintype U] [Fintype V]
    (m : U → ℝ) (n : V → ℝ) (u : U → I → ℝ) (v : V → J → ℝ) :
    gramMoment (fun uv : U × V => m uv.1 * n uv.2)
      (fun uv => productVector (u uv.1) (v uv.2)) =
      gramMoment m u ⊗ₖ gramMoment n v := by
  ext i j
  simp only [gramMoment, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.vecMulVec_apply, Matrix.kroneckerMap_apply, productVector,
    Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring
theorem tensor_gram_gap {I J U V : Type*} [Fintype I] [Fintype J]
    [Fintype U] [Fintype V]
    (D : Matrix I I ℝ) (E : Matrix J J ℝ)
    (m : U → ℝ) (n : V → ℝ) (u : U → I → ℝ) (v : V → J → ℝ)
    (hm : ∀ z, 0 ≤ m z) (hn : ∀ z, 0 ≤ n z)
    (hD : (D - gramMoment m u).PosSemidef)
    (hE : (E - gramMoment n v).PosSemidef) :
    (D ⊗ₖ E - gramMoment (fun uv : U × V => m uv.1 * n uv.2)
      (fun uv => productVector (u uv.1) (v uv.2))).PosSemidef := by
  rw [gramMoment_product m n u v]
  exact kronecker_gap_psd D (gramMoment m u) E (gramMoment n v)
    (gramMoment_psd m u hm) (gramMoment_psd n v hn) hD hE
theorem productVector_dot {I J : Type*} [Fintype I] [Fintype J]
    (a b : I → ℝ) (c d : J → ℝ) :
    productVector a c ⬝ᵥ productVector b d = (a ⬝ᵥ b) * (c ⬝ᵥ d) := by
  simp only [dotProduct, productVector, Fintype.sum_prod_type, Finset.sum_mul,
    Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring
theorem productVector_mulVec {I J : Type*} [Fintype I] [Fintype J]
    (D : Matrix I I ℝ) (E : Matrix J J ℝ) (a : I → ℝ) (b : J → ℝ) :
    (D ⊗ₖ E) *ᵥ productVector a b = productVector (D *ᵥ a) (E *ᵥ b) := by
  ext i
  simp only [Matrix.mulVec, dotProduct, productVector, Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply, Finset.sum_mul, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  ring
theorem tensor_first_moment {I J U V : Type*} [Fintype I] [Fintype J]
    [Fintype U] [Fintype V]
    (D : Matrix I I ℝ) (E : Matrix J J ℝ)
    (a : I → ℝ) (b : J → ℝ)
    (m : U → ℝ) (n : V → ℝ) (u : U → I → ℝ) (v : V → J → ℝ)
    (hD : ∀ i, (D *ᵥ a) i = ∑ z, m z * u z i)
    (hE : ∀ i, (E *ᵥ b) i = ∑ z, n z * v z i) :
    ∀ i, ((D ⊗ₖ E) *ᵥ productVector a b) i =
      ∑ z : U × V, (m z.1 * n z.2) * productVector (u z.1) (v z.2) i := by
  intro i
  rw [productVector_mulVec]
  simp only [productVector, hD, hE, Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum]
  conv_lhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z _
  apply Finset.sum_congr rfl
  intro t _
  ring
end BellNoKey
end
section
open Matrix
open scoped Kronecker BigOperators
namespace BellNoKey
structure MomentTable (E I Z : Type*) [Fintype I] [Fintype Z] where
  ell : I → ℝ
  w : Z → I → ℝ
  weights : E → Z → ℝ
  matrix : E → Matrix I I ℝ
  nonnegative : ∀ e z, 0 ≤ weights e z
  norm : ∀ z, ell ⬝ᵥ w z = 1
  first : ∀ e i, (matrix e *ᵥ ell) i = ∑ z, weights e z * w z i
  gap : ∀ e, (matrix e - gramMoment (weights e) w).PosSemidef
noncomputable def MomentTable.tensor {E F I J Z W : Type*}
    [Fintype I] [Fintype J] [Fintype Z] [Fintype W]
    (A : MomentTable E I Z) (B : MomentTable F J W) :
    MomentTable (E × F) (I × J) (Z × W) where
  ell := productVector A.ell B.ell
  w z := productVector (A.w z.1) (B.w z.2)
  weights e z := A.weights e.1 z.1 * B.weights e.2 z.2
  matrix e := A.matrix e.1 ⊗ₖ B.matrix e.2
  nonnegative e z := mul_nonneg (A.nonnegative e.1 z.1) (B.nonnegative e.2 z.2)
  norm z := by rw [productVector_dot, A.norm, B.norm, mul_one]
  first e := tensor_first_moment _ _ _ _ _ _ _ _ (A.first e.1) (B.first e.2)
  gap e := tensor_gram_gap _ _ _ _ _ _ (A.nonnegative e.1) (B.nonnegative e.2)
    (A.gap e.1) (B.gap e.2)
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
noncomputable def MomentTable.empty.{e,i,z} :
    MomentTable PUnit.{e+1} PUnit.{i+1} PUnit.{z+1} where
  ell := fun _ => 1
  w := fun _ _ => 1
  weights := fun _ _ => 1
  matrix := fun _ => Matrix.of fun _ _ => 1
  nonnegative := fun _ _ => zero_le_one
  norm := by intro z; simp [dotProduct]
  first := by intro e i; simp [mulVec, dotProduct]
  gap := by
    intro e
    have h : Matrix.of (fun (_ : PUnit.{i+1}) (_ : PUnit.{i+1}) => (1 : ℝ)) -
      gramMoment (fun (_ : PUnit.{z+1}) => 1) (fun _ _ => 1) = 0 := by
      ext i j
      simp [gramMoment, Matrix.vecMulVec_apply]
    rw [h]
    exact Matrix.PosSemidef.zero
noncomputable def MomentTable.power {E I Z : Type*} [Fintype I] [Fintype Z]
    (T : MomentTable E I Z) (n : Nat) :
    MomentTable (Copies E n) (Copies I n) (Copies Z n) :=
  match n with
  | 0 => .empty
  | n+1 => T.tensor (T.power n)
end BellNoKey
end
section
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
section
noncomputable section
namespace BellNoKey
open Matrix
open scoped Kronecker BigOperators
theorem summation_eq_sum_fin (n : Nat) (f : Nat → Int) :
    summation n f = ∑ i : Fin n, f i := by
  induction n with
  | zero => simp [summation]
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, ← ih]
    simp only [summation, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
noncomputable def actualEll (i : Fin 12) : ℝ := (ellNum i : ℝ) / (ellDen : ℝ)
noncomputable def actualW (z : Fin 9) (i : Fin 12) : ℝ := (wNum z i : ℝ) / (wDen : ℝ)
noncomputable def actualWeights (k : Fin 16) (z : Fin 9) : ℝ :=
  (mNum (cellAt k) z : ℝ) / (mDen : ℝ)
noncomputable def actualD (k : Fin 16) : Matrix (Fin 12) (Fin 12) ℝ :=
  fun i j => (dNum (cellAt k) i j : ℝ) / (dDen : ℝ)
theorem exact_all_cell_data (k : Fin 16) : cellsOK k = true := by
  fin_cases k
  · exact data0
  · exact data1
  · exact data2
  · exact data3
  · exact data4
  · exact data5
  · exact data6
  · exact data7
  · exact data8
  · exact data9
  · exact data10
  · exact data11
  · exact data12
  · exact data13
  · exact data14
  · exact data15
theorem actualWeights_nonnegative (k : Fin 16) (z : Fin 9) :
    0 ≤ actualWeights k z := by
  have h := exact_all_cell_data k
  simp only [cellsOK, Bool.and_eq_true] at h
  have h' := List.all_eq_true.mp h.1.2 z (List.mem_range.mpr z.isLt)
  have hz := of_decide_eq_true (Bool.and_eq_true_iff.mp h').1
  apply div_nonneg
  · exact_mod_cast hz
  · norm_num [mDen]
theorem actualW_norm (z : Fin 9) : actualEll ⬝ᵥ actualW z = 1 := by
  have h := exact_all_cell_data (0 : Fin 16)
  simp only [cellsOK, Bool.and_eq_true] at h
  have h' := List.all_eq_true.mp h.1.2 z (List.mem_range.mpr z.isLt)
  have hz := beq_iff_eq.mp (Bool.and_eq_true_iff.mp h').2
  simp only [dotProduct, actualEll, actualW, div_mul_div_comm, ← Finset.sum_div,
    ← Int.cast_mul, ← Int.cast_sum]
  rw [summation_eq_sum_fin] at hz
  rw [hz]
  norm_num [ellDen, wDen]
theorem actual_first_moment (k : Fin 16) (i : Fin 12) :
    (actualD k *ᵥ actualEll) i = ∑ z, actualWeights k z * actualW z i := by
  have h := exact_all_cell_data k
  simp only [cellsOK, Bool.and_eq_true] at h
  have hi := beq_iff_eq.mp (List.all_eq_true.mp h.2 i (List.mem_range.mpr i.isLt))
  simp only [Matrix.mulVec, dotProduct, actualD, actualEll, actualWeights, actualW,
    div_mul_div_comm, ← Finset.sum_div, ← Int.cast_mul, ← Int.cast_sum]
  apply (div_eq_div_iff (by norm_num [dDen,ellDen]) (by norm_num [mDen,wDen])).2
  simp only [summation_eq_sum_fin] at hi
  exact_mod_cast (by simpa [mul_comm] using hi :
    (∑ j : Fin 12, dNum (cellAt k) i j * ellNum j) * (mDen * wDen) =
      (∑ v : Fin 9, mNum (cellAt k) v * wNum v i) * (dDen * ellDen))
theorem actual_gap (k : Fin 16) :
    (actualD k - gramMoment (actualWeights k) actualW).PosSemidef := by
  let S : ℝ := (mDen : ℝ) * (wDen : ℝ) * (wDen : ℝ) * (dDen : ℝ)
  have hS : 0 < S := by norm_num [S, mDen, wDen, dDen]
  have heq : S • (actualD k - gramMoment (actualWeights k) actualW) =
      integerResidualMatrix k := by
    ext i j
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply, actualD,
      gramMoment, Matrix.sum_apply, actualWeights, actualW, Matrix.vecMulVec_apply,
      div_mul_div_comm, ← Finset.sum_div, integerResidualMatrix, residual, summation_eq_sum_fin, Int.cast_sum, Int.cast_sub,
      Int.cast_mul, S]
    norm_num [mDen, wDen, dDen] <;> ring
  have hs : (S • (actualD k - gramMoment (actualWeights k) actualW)).PosSemidef :=
    heq.symm ▸ exact_all_residuals_posSemidef k
  simpa [smul_smul, inv_mul_cancel₀ (ne_of_gt hS)] using hs.smul (inv_nonneg.mpr hS.le)
noncomputable def actualMomentTable : MomentTable (Fin 16) (Fin 12) (Fin 9) where
  ell := actualEll
  w := actualW
  weights := actualWeights
  matrix := actualD
  nonnegative := actualWeights_nonnegative
  norm := actualW_norm
  first := actual_first_moment
  gap := actual_gap
end BellNoKey
end
end
section
noncomputable section
namespace BellNoKey
open Matrix
open scoped Kronecker BigOperators
def localOutcome (i : Fin 4) : Int := if i.val % 2 == 0 then -1 else 1
def inputCell (a b : Fin 4) : Fin 16 :=
  ⟨(a.val / 2) * 8 + (b.val / 2) * 4 + (a.val % 2) * 2 + b.val % 2, by
    have ha := a.isLt
    have hb := b.isLt
    omega⟩
end BellNoKey
end
end
section
noncomputable section
namespace BellNoKey
open Matrix
open scoped Kronecker BigOperators
def MomentTable.relabel {E F I Z : Type*} [Fintype I] [Fintype Z]
    (T : MomentTable E I Z) (f : F → E) : MomentTable F I Z where
  ell := T.ell
  w := T.w
  weights e := T.weights (f e)
  matrix e := T.matrix (f e)
  nonnegative e := T.nonnegative (f e)
  norm := T.norm
  first e := T.first (f e)
  gap e := T.gap (f e)
def pairCopies {A B : Type} : (n : Nat) → Copies A n × Copies B n → Copies (A × B) n
  | 0, _ => PUnit.unit
  | n+1, (a,b) => ((a.1,b.1),pairCopies n (a.2,b.2))
def exactHistoryTable (n : Nat) :
    MomentTable (Copies (Fin 4) n × Copies (Fin 4) n) (Copies (Fin 12) n) (Copies (Fin 9) n) :=
  ((actualMomentTable.relabel fun p => inputCell p.1 p.2).power n).relabel (pairCopies n)
end BellNoKey
end
end
section
noncomputable section
namespace BellNoKey
open Matrix
open scoped Kronecker BigOperators
variable {A B I Z : Type*} [Fintype A] [Fintype B] [Fintype I] [Fintype Z]
def rowMass (T : MomentTable (A × B) I Z) (f : A → ℝ) (j : B) (z : Z) : ℝ :=
  ∑ i, f i * T.weights (i,j) z
end BellNoKey
end
end
section
noncomputable section
namespace BellNoKey
open Matrix
open scoped Kronecker BigOperators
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
  ∑ z, rowMass (exactHistoryTable n) P.leftTotal j z
def bobAlice {n} (P : ReplayWeights n K) (j : Copies (Fin 4) n) (k : K) : ℝ :=
  ∑ z, rowMass (exactHistoryTable n) (P.l k) j z
def eveMass {n} (P : ReplayWeights n K) (z : Copies (Fin 9) n) : ℝ :=
  ∑ j, P.rightTotal j * rowMass (exactHistoryTable n) P.leftTotal j z
def eveAlice {n} (P : ReplayWeights n K) (z : Copies (Fin 9) n) (k : K) : ℝ :=
  ∑ j, P.rightTotal j * rowMass (exactHistoryTable n) (P.l k) j z
def transcriptMass {n} (P : ReplayWeights n K) : ℝ := ∑ j, P.rightTotal j * P.bobMass j
end ReplayWeights
end BellNoKey
end
end
section
noncomputable section
namespace BellNoKey
open Matrix
open scoped Kronecker BigOperators
def lookupCopy {I : Type} : (n : Nat) → Copies I n → Fin n → I
  | 0, _, k => Fin.elim0 k
  | n+1, x, k => if h : k.val = 0 then x.1
    else lookupCopy n x.2 ⟨k.val-1, by have hh := k.isLt; omega⟩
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
  | 0 => none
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
end BellNoKey
end
end
section
noncomputable section
namespace BellNoKey
open Matrix
open scoped Kronecker BigOperators
def inputBit (i : Fin 4) : Fin 2 := ⟨i.val / 2, by
  have h := i.isLt
  omega⟩
def outcomeBit (i : Fin 4) : Bool := i.val % 2 == 1
abbrev Strategy := (Fin 2 → Bool) × (Fin 2 → Bool)
def localResponseInt (strat : Strategy) (a b : Fin 4) : Int :=
  if strat.1 (inputBit a) == outcomeBit a && strat.2 (inputBit b) == outcomeBit b then 1 else 0
def coefficient (a b : Fin 4) : Int := sign (cellAt (inputCell a b))
def BellLocal (p : Fin 4 → Fin 4 → ℝ) : Prop :=
  ∃ wts : Strategy → ℝ, (∀ s, 0 ≤ wts s) ∧ (∑ s, wts s) = 1 ∧
    ∀ a b, p a b = ∑ s, wts s * (localResponseInt s a b : ℝ)
def counterexampleBehavior (a b : Fin 4) : ℝ :=
  (pNum (cellAt (inputCell a b)) : ℝ) / (mDen : ℝ)
end BellNoKey
end
end
section
open scoped BigOperators
namespace BellNoKey
def CounterexampleStatement : Prop :=
  (¬ BellLocal counterexampleBehavior) ∧
  ∀ (n : Nat) (Msg K SeedA SeedB : Type) [DecidableEq Msg] [Fintype K] [DecidableEq K]
    [Fintype SeedA] [Fintype SeedB] (P : FiniteAdaptive n Msg K SeedA SeedB)
    (record : List (Bool × Msg)) (k0 : K), 0 < (P.weights record).transcriptMass →
    ∃ g : Copies (Fin 9) n → K,
      ((∑ j, ∑ k, (P.weights record).bobAlice j k * (P.weights record).r k j) /
        (P.weights record).transcriptMass)^2 ≤
      (∑ z, (P.weights record).eveAlice z (g z)) / (P.weights record).transcriptMass
end BellNoKey
end
section
noncomputable section
namespace BellNoKey
open Matrix
open scoped Kronecker BigOperators
theorem bell_nonlocal_no_key : CounterexampleStatement := by sorry
end BellNoKey
end
end
end
