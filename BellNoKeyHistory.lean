
module

public import BellNoKeySeparate
public import BellNoKeyCommon

@[expose] public section
noncomputable section
open Matrix
open scoped Kronecker
namespace BellNoKey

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

/-- A placement and finite set of product blocks for Eq. (4). -/
structure Separation {A B I Z : Type} [Fintype I] [Fintype Z]
    (T : MomentTable (A × B) I Z) where
  Tag : Type
  U : Tag → Type
  V : Tag → Type
  tagFinite : Fintype Tag
  tagDec : DecidableEq Tag
  uFinite : ∀ c, Fintype (U c)
  vFinite : ∀ c, Fintype (V c)
  uDec : ∀ c, DecidableEq (U c)
  vDec : ∀ c, DecidableEq (V c)
  place : (Σ c, U c × V c) ≃ I
  left : ∀ a c, Matrix (U c) (U c) ℝ
  right : ∀ b c, Matrix (V c) (V c) ℝ
  leftCase : ∀ a c, left a c = 0 ∨ (left a c).PosDef
  repr : letI := tagDec
    ∀ a b, (T.matrix (a,b)).submatrix place place =
      Matrix.blockDiagonal' (fun c => left a c ⊗ₖ right b c)

def Separation.common {A B I Z : Type} [Fintype A] [Fintype B] [Fintype I] [Fintype Z]
    {T : MomentTable (A × B) I Z} (s : Separation T)
    (f d : A → ℝ) (hf : ∀ i, 0 ≤ f i) (hd : ∀ i, f i = 0 → d i = 0) :
    ∃ v : I → ℝ, ∀ j, rowMatrix T f j *ᵥ v = rowMatrix T d j *ᵥ T.ell := by
  letI := s.tagFinite
  letI := s.tagDec
  letI := s.uFinite
  letI := s.vFinite
  letI := s.uDec
  letI := s.vDec
  exact common_of_separated_repr T s.place s.left s.right s.repr s.leftCase f d hf hd

def rearrangeCells {A B A' B' : Type} :
    (A × A') × (B × B') → (A × B) × (A' × B') :=
  fun p => ((p.1.1,p.2.1),(p.1.2,p.2.2))

def Separation.tensor {A B I Z A' B' I' Z' : Type} [Fintype I] [Fintype Z]
    [Fintype I'] [Fintype Z'] {T : MomentTable (A × B) I Z}
    {S : MomentTable (A' × B') I' Z'} (s : Separation T) (t : Separation S) :
    Separation ((T.tensor S).relabel rearrangeCells) := by
  letI := s.tagFinite; letI := t.tagFinite
  letI := s.tagDec; letI := t.tagDec
  letI := s.uFinite; letI := t.uFinite
  letI := s.vFinite; letI := t.vFinite
  letI := s.uDec; letI := t.uDec
  letI := s.vDec; letI := t.vDec
  let e := regroupSeparated s.U s.V t.U t.V
  refine {
    Tag := s.Tag × t.Tag
    U := fun c => s.U c.1 × t.U c.2
    V := fun c => s.V c.1 × t.V c.2
    tagFinite := inferInstance
    tagDec := inferInstance
    uFinite := fun _ => inferInstance
    vFinite := fun _ => inferInstance
    uDec := fun _ => inferInstance
    vDec := fun _ => inferInstance
    place := e.trans (Equiv.prodCongr s.place t.place)
    left := fun a c => s.left a.1 c.1 ⊗ₖ t.left a.2 c.2
    right := fun b c => s.right b.1 c.1 ⊗ₖ t.right b.2 c.2
    leftCase := ?_
    repr := ?_
  }
  · intro a c
    rcases s.leftCase a.1 c.1 with h | h
    · exact Or.inl (by simp [h])
    rcases t.leftCase a.2 c.2 with h' | h'
    · exact Or.inl (by simp [h'])
    exact Or.inr (h.kronecker h')
  · intro a b
    change ((T.matrix (a.1,b.1)).submatrix s.place s.place ⊗ₖ
      (S.matrix (a.2,b.2)).submatrix t.place t.place).submatrix e e = _
    rw [s.repr, t.repr]
    exact regroup_block_kronecker _ _ _ _

def exactOneSeparation :
    Separation (actualMomentTable.relabel fun p => inputCell p.1 p.2) where
  Tag := Fin 9
  U c := Fin (dims c)
  V c := Fin (dims c)
  tagFinite := inferInstance
  tagDec := inferInstance
  uFinite _ := inferInstance
  vFinite _ := inferInstance
  uDec _ := inferInstance
  vDec _ := inferInstance
  place := Equiv.ofBijective denseIndex denseIndex_bijective
  left := separatedLeft
  right := separatedRight
  leftCase := separatedLeft_zero_or_posDef
  repr := actualD_separated

def pairCopies {A B : Type} : (n : Nat) → Copies A n × Copies B n → Copies (A × B) n
  | 0, _ => PUnit.unit
  | n+1, (a,b) => ((a.1,b.1),pairCopies n (a.2,b.2))

def emptySeparation :
    Separation ((MomentTable.empty : MomentTable PUnit PUnit PUnit).relabel
      (pairCopies (A := Fin 4) (B := Fin 4) 0)) where
  Tag := PUnit
  U _ := PUnit
  V _ := PUnit
  tagFinite := inferInstance
  tagDec := inferInstance
  uFinite _ := inferInstance
  vFinite _ := inferInstance
  uDec _ := inferInstance
  vDec _ := inferInstance
  place := {
    toFun := fun _ => PUnit.unit
    invFun := fun _ => ⟨PUnit.unit,PUnit.unit,PUnit.unit⟩
    left_inv := by rintro ⟨c,i,j⟩; cases c; cases i; cases j; rfl
    right_inv := fun _ => Subsingleton.elim _ _ }
  left := fun _ _ => 1
  right := fun _ _ => 1
  leftCase := by intro a c; exact Or.inr Matrix.PosDef.one
  repr := by
    intro a b
    ext ⟨c,i,j⟩ ⟨c',i',j'⟩
    cases c; cases c'; cases i; cases i'; cases j; cases j'
    simp [MomentTable.relabel, MomentTable.empty, Matrix.kroneckerMap_apply]

def exactHistoryTable (n : Nat) :
    MomentTable (Copies (Fin 4) n × Copies (Fin 4) n) (Copies (Fin 12) n) (Copies (Fin 9) n) :=
  ((actualMomentTable.relabel fun p => inputCell p.1 p.2).power n).relabel (pairCopies n)

def exactHistorySeparation : (n : Nat) → Separation (exactHistoryTable n)
  | 0 => emptySeparation
  | n+1 => @Separation.tensor (Fin 4) (Fin 4) (Fin 12) (Fin 9)
      (Copies (Fin 4) n) (Copies (Fin 4) n) (Copies (Fin 12) n) (Copies (Fin 9) n)
      _ _ (copiesFintype _ n) (copiesFintype _ n) _ _ exactOneSeparation (exactHistorySeparation n)

/-- No ad hoc vector assumption remains for the explicit attack, at any
    finite number of independent copies. -/
theorem actualHistoryCommon (n : Nat) (f d : Copies (Fin 4) n → ℝ)
    (hf : ∀ i, 0 ≤ f i) (hd : ∀ i, f i = 0 → d i = 0) :
    ∃ v : Copies (Fin 12) n → ℝ, ∀ j,
      rowMatrix (exactHistoryTable n) f j *ᵥ v =
      rowMatrix (exactHistoryTable n) d j *ᵥ (exactHistoryTable n).ell :=
  (exactHistorySeparation n).common f d hf hd

end BellNoKey
end
end

