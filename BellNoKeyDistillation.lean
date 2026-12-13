module

public import BellNoKeyOverall
public import BellNoKeyProtocol

@[expose] public section
noncomputable section
open scoped BigOperators
open Filter
namespace BellNoKey
namespace ReplayWeights

variable {n : Nat} {K : Type} [Fintype K] (P : ReplayWeights n K)

/-- Joint mass of the two keys and Eve at one public record. -/
def keyMass (k l : K) (z : Labels n) : ℝ :=
  ∑ j, P.r l j * historyRowMass (P.l k) j z

omit [Fintype K] in
/-- Equation (5), summed over complete histories. -/
theorem keyMass_product (k l : K) (z : Labels n) :
    P.keyMass k l z =
      ∑ j, ∑ i, P.l k i * P.r l j * (singlePathWeights n i j z).prod := by
  simp only [keyMass, historyRowMass, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring

theorem keyMass_left (k : K) (z : Labels n) :
    (∑ l, P.keyMass k l z) = P.eveAlice z k := by
  simp only [keyMass, eveAlice, rightTotal, Finset.sum_mul]
  rw [Finset.sum_comm]

theorem keyMass_agree :
    (∑ k, ∑ z, P.keyMass k k z) = P.agreeMass := by
  unfold keyMass agreeMass bobAlice
  conv_lhs =>
    enter [2, k]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.mul_sum, mul_comm]

theorem mass_nonneg : 0 ≤ P.transcriptMass :=
  Finset.sum_nonneg fun j _ => mul_nonneg (P.rightTotal_nonneg j) (P.bobMass_nonneg j)

theorem eve_total : (∑ z, P.eveMass z) = P.transcriptMass := by
  unfold eveMass transcriptMass bobMass
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]

theorem agree_le : P.agreeMass ≤ P.transcriptMass := by
  unfold agreeMass transcriptMass
  refine Finset.sum_le_sum fun j _ => ?_
  rw [mul_comm, rightTotal, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right ?_ (P.rNonneg k j)
  rw [← P.bobAlice_sum j]
  exact Finset.single_le_sum (fun l _ => P.bobAlice_nonneg j l) (Finset.mem_univ k)

theorem agree_nonneg : 0 ≤ P.agreeMass :=
  Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ =>
    mul_nonneg (P.bobAlice_nonneg j k) (P.rNonneg k j)

theorem eve_le (z k) : P.eveAlice z k ≤ P.transcriptMass := by
  calc
    _ ≤ P.eveMass z := by
      rw [← P.eveAlice_sum z]
      exact Finset.single_le_sum (fun l _ => P.eveAlice_nonneg z l) (Finset.mem_univ k)
    _ ≤ _ := by
      rw [← P.eve_total]
      exact Finset.single_le_sum (fun t _ => P.eveMass_nonneg t) (Finset.mem_univ z)

end ReplayWeights

/-! Index by the successful public records. Zero-mass records are allowed. -/
namespace Success
variable {n : Nat} {K T : Type} [Fintype K] [Fintype T] (P : T → ReplayWeights n K)

theorem marginal (u : T × Copies (Fin 9) n) : (∑ k, law P (u,k)) = view P u := by
  simp only [law, view, ← Finset.sum_div, ReplayWeights.eveAlice_sum]

theorem view_total (hs : 0 < mass P) : (∑ u, view P u) = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [view, ← Finset.sum_div, ReplayWeights.eve_total]
  exact div_self hs.ne'

theorem law_total (hs : 0 < mass P) : (∑ x, law P x) = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [marginal, view_total P hs]

private theorem mix (s m a : ℝ) (hm : 0 ≤ m) (ha : 0 ≤ a) (hl : a ≤ m) :
    m / s * (a / m) = a / s := by
  rcases hm.eq_or_lt with h | h
  · have hz := le_antisymm (hl.trans h.ge) ha
    simp [hz]
  · field_simp

/-- Eve sees exactly the public record and her independent-copy labels.
    The right inequality holds for every deterministic guessing rule. -/
theorem guessing [DecidableEq K] (k0 : K) (hs : 0 < mass P) :
    ∃ g : T × Copies (Fin 9) n → K,
      agree P ^ 2 ≤ (∑ u, law P (u, g u)) ∧
      (∑ u, law P (u, g u)) ≤ 1 / (Fintype.card K : ℝ) + tv P := by
  let w := fun t => (P t).transcriptMass / mass P
  let a := fun t => (P t).agreeMass / (P t).transcriptMass
  let p := fun t z k => (P t).eveAlice z k / (P t).transcriptMass
  have hw : (∑ t, w t) = 1 := by
    simp only [w, ← Finset.sum_div]
    exact div_self hs.ne'
  have hrec (t : T) : ∃ g : Copies (Fin 9) n → K, a t ^ 2 ≤ ∑ z, p t z (g z) := by
    simp only [p, ← Finset.sum_div]
    rcases (P t).mass_nonneg.eq_or_lt with h | h
    · exact ⟨fun _ => k0, by simp [a, ← h]⟩
    · exact explicit_replay_attack (P t) k0 h
  obtain ⟨g,hg⟩ := average_record_attack w a p
    (fun t => div_nonneg (P t).mass_nonneg hs.le) hw
    (fun t z k => div_nonneg ((P t).eveAlice_nonneg z k) (P t).mass_nonneg) hrec
  refine ⟨fun u => g u.1 u.2, ?_, deterministic_guess_TV (law P) (view P) _
    (law_total P hs) (view_total P hs)⟩
  have ha : (∑ t, w t * a t) = agree P := by
    rw [agree, Finset.sum_div]
    exact Finset.sum_congr rfl fun t _ =>
      mix _ _ _ (P t).mass_nonneg (P t).agree_nonneg (P t).agree_le
  rw [ha] at hg
  rw [Fintype.sum_prod_type]
  refine hg.trans_eq (Finset.sum_congr rfl fun t _ => ?_)
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun z _ =>
    mix _ _ _ (P t).mass_nonneg ((P t).eveAlice_nonneg z _) ((P t).eve_le z _)

theorem bit_gap [DecidableEq K] (hs : 0 < mass P) (hk : 2 ≤ Fintype.card K) :
    agree P ^ 2 - 1 / 2 ≤ tv P := by
  have hc : (2 : ℝ) ≤ (Fintype.card K : ℝ) := by exact_mod_cast hk
  obtain ⟨k⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card K by omega)
  obtain ⟨_,hl,hu⟩ := guessing P k hs
  exact finite_security_gap _ _ _ _ hl hu (one_div_le_one_div_of_le (by norm_num) hc)

/-- With success-weighted errors, a nontrivial alphabet still incurs
    a gap proportional to the probability of success. -/
theorem weighted_gap [DecidableEq K] (hs : 0 < mass P) (hk : 2 ≤ Fintype.card K) :
    mass P / 2 ≤ 2 * (mass P * (1 - agree P)) + mass P * tv P := by
  have h : (1:ℝ) / 2 ≤ 2 * (1 - agree P) + tv P := by
    nlinarith [bit_gap P hs hk, sq_nonneg (1 - agree P)]
  linarith [mul_le_mul_of_nonneg_left h hs.le]

end Success

/-- The block length, public alphabet and key alphabet can all vary along
    the sequence. Even one reliable, secret bit is impossible. -/
theorem no_distillable_bit {N : ℕ → ℕ} {K T : ℕ → Type}
    [∀ i, Fintype (K i)] [∀ i, DecidableEq (K i)] [∀ i, Fintype (T i)]
    (P : ∀ i, T i → ReplayWeights (N i) (K i))
    (hs : ∀ i, 0 < Success.mass (P i)) (hk : ∀ i, 2 ≤ Fintype.card (K i)) :
    ¬ (Tendsto (fun i => Success.agree (P i)) atTop (nhds 1) ∧
       Tendsto (fun i => Success.tv (P i)) atTop (nhds 0)) := by
  rintro ⟨ha,hδ⟩
  have h := le_of_tendsto_of_tendsto' ((ha.pow 2).sub (tendsto_const_nhds (x := (1:ℝ) / 2)))
    hδ (fun i => Success.bit_gap (P i) (hs i) (hk i))
  norm_num at h

end BellNoKey
end
end
