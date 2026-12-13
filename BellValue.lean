module

public import Physical
public import Geometry
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

@[expose] public section

/-! The qutrit Bell score and the exact value with arbitrary random seeds. -/

namespace QutritPR
open MeasureTheory

def tapeWins {k : Nat} (W : PRWiring k) (i : Incidence) (u : Fin k → Bool) : Prop :=
  let a := W.alice i.1
  let b := W.bob (ray i.1 i.2)
  (a.output u = i.2) ↔ b.output (b.respond (a.inputs u) u) = true

noncomputable def tapeLossCount {k : Nat} (W : PRWiring k) : Nat := by
  classical
  exact (Finset.univ.filter fun p : Incidence × (Fin k → Bool) => ¬ tapeWins W p.1 p.2).card

theorem tapeLossCount_eq {k : Nat} (W : PRWiring k) :
    tapeLossCount W = lossCount W.coupled := by
  classical
  let e := Equiv.prodCongr (Equiv.refl Incidence) (index k)
  unfold tapeLossCount lossCount
  refine Finset.card_equiv e ?_
  rintro ⟨i, u⟩
  rw [Finset.mem_filter, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, e, Equiv.prodCongr_apply, Prod.map_apply,
    Equiv.refl_apply, wins, PRWiring.coupled, Equiv.trans_apply, Equiv.symm_apply_apply,
    Wiring.replyEquiv_apply, tapeWins]

/-- The win probability with uniform independent scored incidence and uniform
compatible PR transcript. Each physical product-law atom has equal weight. -/
noncomputable def score {k : Nat} (W : PRWiring k) : ℝ :=
  1 - (tapeLossCount W : ℝ) / ((93 : Nat) * (2^k : Nat))

noncomputable def cap (k : Nat) : ℝ := 1 - 1 / (93 * (2^k : Nat))

theorem score_nonneg (k : Nat) (W : PRWiring k) : 0 ≤ score W := by
  classical
  have hn : lossCount W.coupled ≤ 93 * 2^k := by
    unfold lossCount
    calc
      _ ≤ (Finset.univ : Finset (Incidence × Fin (2^k))).card :=
        Finset.card_le_card (Finset.filter_subset _ _)
      _ = _ := by simp [incidence_count]
  unfold score
  rw [tapeLossCount_eq]
  have hd : (0 : ℝ) < 93 * ((2^k : Nat) : ℝ) := by positivity
  apply sub_nonneg.mpr
  apply (div_le_iff₀ hd).2
  rw [one_mul]
  exact_mod_cast hn

theorem score_bound (k : Nat) (W : PRWiring k) : score W ≤ cap k := by
  unfold score cap
  rw [tapeLossCount_eq]
  apply sub_le_sub_left
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast everyWiringLoses k W

theorem score_optimal (k : Nat) : score (optimalWiring k) = cap k := by
  simp [score, tapeLossCount_eq, cap, anOptimalWiring]

/-- A randomized strategy is an arbitrary probability law of seed-conditioned
deterministic local wirings. The seed is independent of the game questions
and PR resources, and can combine private and shared randomness. -/
noncomputable def randomizedScore {k : Nat} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (W : Ω → PRWiring k) : ℝ :=
  ∫ ω, score (W ω) ∂μ

/-- A measurable seed-conditioned score is integrable under every probability law. -/
theorem score_integrable {k : Nat} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (W : Ω → PRWiring k)
    (hW : Measurable (fun ω => score (W ω))) :
    Integrable (fun ω => score (W ω)) μ := by
  refine (integrable_const (μ := μ) (cap k)).mono' hW.aestronglyMeasurable ?_
  refine ae_of_all μ fun ω => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (score_nonneg k (W ω))]
  exact score_bound k (W ω)

theorem randomizedScore_bound {k : Nat} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (W : Ω → PRWiring k)
    (hW : Measurable (fun ω => score (W ω))) :
    randomizedScore μ W ≤ cap k := by
  calc
    randomizedScore μ W ≤ ∫ _ : Ω, cap k ∂μ :=
      integral_mono (score_integrable μ W hW) (integrable_const _) fun ω => score_bound k (W ω)
    _ = _ := by simp

theorem randomizedScore_attained {k : Nat} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] :
    randomizedScore μ (fun _ : Ω => optimalWiring k) = cap k := by
  simp [randomizedScore, score_optimal]

/-- The explicit qutrit projective strategy wins surely. At every binary-PR
budget the best score is attained and no measurable mixture can exceed it. -/
theorem exact_qutrit_pr_value :
    quantumWinningProbability = 1 ∧
      (∀ k : Nat, IsGreatest (Set.range (fun W : PRWiring k => score W))
        (1 - 1 / (93 * (2^k : Nat)))) ∧
      (∀ (k : Nat) (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω)
        [IsProbabilityMeasure μ] (W : Ω → PRWiring k),
        Measurable (fun ω => score (W ω)) →
        randomizedScore μ W ≤ 1 - 1 / (93 * (2^k : Nat))) := by
  refine ⟨quantum_value_one, ?_, ?_⟩
  · intro k
    constructor
    · exact ⟨optimalWiring k, score_optimal k⟩
    · rintro _ ⟨W,rfl⟩
      exact score_bound k W
  · intro k Ω _ μ _ W hW
    exact randomizedScore_bound μ W hW

/-- The two-box threshold in Problem 32.K. -/
theorem two_box_value :
    IsGreatest (Set.range (fun W : PRWiring 2 => score W)) (371 / 372) := by
  convert exact_qutrit_pr_value.{0}.2.1 2 using 1
  norm_num

end QutritPR

end
