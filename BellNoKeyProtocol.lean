module

public import BellNoKeyExtension
public import BellNoKeyResult

@[expose] public section
noncomputable section
open scoped BigOperators
namespace BellNoKey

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

end BellNoKey
end
end
