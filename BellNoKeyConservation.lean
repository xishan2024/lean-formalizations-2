module

public import BellNoKeyProtocol

@[expose] public section
noncomputable section
open scoped BigOperators
namespace BellNoKey

variable {n : Nat}

theorem sum_copies_succ {I : Type} [Fintype I] (f : Copies I (n+1) → ℝ) :
    (∑ i, f i) = ∑ a : I, ∑ t : Copies I n, f (a,t) :=
  Fintype.sum_prod_type (fun p : I × Copies I n => f p)

def pairing (f g : History n → ℝ) := ∑ i, f i * g i

theorem pairing_prepend (a b : Fin 4 → ℝ) (f g : History n → ℝ) :
    pairing (prepend a f) (prepend b g) = (∑ i, a i * b i) * pairing f g := by
  unfold pairing
  rw [sum_copies_succ, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by simp only [prepend]; ring

/-- A product of one-port tests with equal sums at both settings. -/
inductive Test : {n : Nat} → (History n → ℝ) → Prop where
  | unit : Test (n := 0) (fun _ => 1)
  | cons {n : Nat} (a : Fin 4 → ℝ) {f : History n → ℝ}
      (ha : ∀ x, a (port x false) + a (port x true) = a 0 + a 1)
      (hf : Test f) : Test (prepend a f)

theorem pad_none (a : Fin 4 → ℝ) : (∑ i, pad none i * a i) = a 0 + a 1 := by
  simp [pad, hit, port, add_mul, Finset.sum_add_distrib]

theorem pad_some (x : Fin 4) (a : Fin 4 → ℝ) : (∑ i, pad (some x) i * a i) = a x := by
  simp [pad, hit]

theorem Read.conserve {s u v : Tape n} (h : Read s u v) {f : History n → ℝ} (hf : Test f) :
    pairing (matchesTape s) f = pairing (matchesTape u) f + pairing (matchesTape v) f := by
  induction h with
  | here x t =>
    cases hf with
    | cons a ha h =>
      simp only [matchesTape, pairing_prepend, pad_none, pad_some, ← add_mul, ha x]
  | next a _ ih =>
    cases hf with
    | cons b _ h =>
      simp only [matchesTape, pairing_prepend, ih h, mul_add]

theorem replay_add (s t : Ensemble n) (i) : replay (s+t) i = replay s i + replay t i := by
  simp [replay]

theorem replay_single (w : ℝ) (s : Tape n) (i) : replay {(w,s)} i = w * matchesTape s i := by
  simp [replay]

theorem replay_sum {K : Type} [Fintype K] (a : K → Ensemble n) (i) :
    replay (∑ k, a k) i = ∑ k, replay (a k) i := by
  let φ : Ensemble n →+ ℝ := {
    toFun := fun s => replay s i
    map_zero' := by simp [replay]
    map_add' := fun s t => replay_add s t i }
  exact map_sum φ a Finset.univ

theorem pairing_add (s t : Ensemble n) (f : History n → ℝ) :
    pairing (replay (s+t)) f = pairing (replay s) f + pairing (replay t) f := by
  simp only [pairing, replay_add, add_mul, Finset.sum_add_distrib]

theorem pairing_single (w : ℝ) (s : Tape n) (f : History n → ℝ) :
    pairing (replay {(w,s)}) f = w * pairing (matchesTape s) f := by
  simp only [pairing, replay_single, Finset.mul_sum, mul_assoc]

theorem Private.conserve {s t : Ensemble n} (h : Private s t) {f : History n → ℝ}
    (hf : Test f) : pairing (replay s) f = pairing (replay t) f := by
  induction h with
  | stay => rfl
  | coin => rw [pairing_add, pairing_single, pairing_single, pairing_single, add_mul]
  | read w h => rw [pairing_add, pairing_single, pairing_single, pairing_single, h.conserve hf, mul_add]
  | add _ _ ih ik => rw [pairing_add, pairing_add, ih, ik]
  | seq _ _ ih ik => exact ih.trans ik

theorem test_left : ∀ {n} (j : History n) (z : Labels n),
    Test (n := n) (fun i => (singlePathWeights n i j z).prod) := by
  intro n
  induction n with
  | zero => intro j z; exact Test.unit
  | succ n ih =>
    intro j z
    exact Test.cons (fun i => joint i j.1 z.1) (fun x => (joint_marginals x j.1 z.1).1) (ih j.2 z.2)

theorem test_right : ∀ {n} (i : History n) (z : Labels n),
    Test (n := n) (fun j => (singlePathWeights n i j z).prod) := by
  intro n
  induction n with
  | zero => intro i z; exact Test.unit
  | succ n ih =>
    intro i z
    exact Test.cons (fun j => joint i.1 j z.1) (fun x => (joint_marginals x i.1 z.1).2) (ih i.2 z.2)

end BellNoKey
end
end
