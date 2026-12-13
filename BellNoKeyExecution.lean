module

public import BellNoKeyConservation
public import BellNoKeyDistillation

@[expose] public section
noncomputable section
open scoped BigOperators
namespace BellNoKey

variable {n : Nat} {K T : Type} [Fintype K] [Fintype T]

/-- Probability of the current public path and Eve's label string. -/
def path (s t : Ensemble n) (z : Labels n) : ℝ :=
  ∑ j, replay t j * historyRowMass (replay s) j z

theorem path_swap (s t : Ensemble n) (z : Labels n) :
    path s t z = ∑ i, replay s i *
      pairing (replay t) (fun j => (singlePathWeights n i j z).prod) := by
  simp only [path, historyRowMass, pairing, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem private_left {s u : Ensemble n} (h : Private s u) (t : Ensemble n) (z : Labels n) :
    path s t z = path u t z := by
  exact Finset.sum_congr rfl fun j _ =>
    congrArg (fun r => replay t j * r) (h.conserve (test_left j z))

theorem private_right {t v : Ensemble n} (h : Private t v) (s : Ensemble n) (z : Labels n) :
    path s t z = path s v z := by
  rw [path_swap, path_swap]
  exact Finset.sum_congr rfl fun i _ =>
    congrArg (fun r => replay s i * r) (h.conserve (test_right i z))

theorem path_add_left (s u t : Ensemble n) (z : Labels n) :
    path (s+u) t z = path s t z + path u t z := by
  simp only [path, historyRowMass, replay_add, add_mul, Finset.sum_add_distrib, mul_add]

theorem path_add_right (s t v : Ensemble n) (z : Labels n) :
    path s (t+v) z = path s t z + path s v z := by
  simp only [path, replay_add, add_mul, Finset.sum_add_distrib]

/-- Exhaustiveness, before summing out Eve. -/
theorem Conversation.exhaustive {s t : Ensemble n} {P : T → ReplayWeights n K}
    (h : Conversation s t P) (z : Labels n) :
    (∑ τ, (P τ).eveMass z) = path s t z := by
  induction h with
  | finish a b P ha hb hl hr =>
    have H : P.leftTotal = replay (∑ k, a k) := by
      funext i
      simp only [ReplayWeights.leftTotal, hl, replay_sum]
    have G : P.rightTotal = replay (∑ k, b k) := by
      funext j
      simp only [ReplayWeights.rightTotal, hr, replay_sum]
    rw [private_left ha, private_right hb]
    simp [ReplayWeights.eveMass, H, G, path]
  | alice step _ _ ih ik =>
    rw [Fintype.sum_sum_type, private_left step, path_add_left]
    exact congrArg₂ (· + ·) ih ik
  | bob step _ _ ih ik =>
    rw [Fintype.sum_sum_type, private_right step, path_add_right]
    exact congrArg₂ (· + ·) ih ik

theorem iidLabels_total (n : Nat) : (∑ z, iidLabels n z) = 1 := by
  induction n with
  | zero => change (∑ _ : PUnit, (1:ℝ)) = 1; simp
  | succ n ih =>
    rw [sum_copies_succ]
    change (∑ z : Fin 9, ∑ w : Labels n, labelLaw z * iidLabels n w) = 1
    simp only [← Finset.mul_sum, ih, mul_one, labelLaw_total]

theorem start_replay (n : Nat) : replay (start n) = matchesTape (blank n) := by
  funext i
  simp [start, replay_single]

private theorem blank_row (j : Fin 4) (t : History n) (z : Fin 9) (w : Labels n) :
    historyRowMass (matchesTape (blank (n+1))) (j,t) (z,w) =
      (joint 0 j z + joint 1 j z) * historyRowMass (matchesTape (blank n)) t w := by
  have h := pairing_prepend (pad none) (fun i => joint i j z)
    (matchesTape (blank n)) (fun i => (singlePathWeights n i t w).prod)
  rw [pad_none] at h
  exact h

private theorem blank_cell (z : Fin 9) :
    (∑ j, pad none j * (joint 0 j z + joint 1 j z)) = labelLaw z := by
  rw [pad_none, ← joint_label false false]
  simp only [Fintype.sum_bool]
  change joint 0 0 z + joint 1 0 z + (joint 0 1 z + joint 1 1 z) =
    joint 1 1 z + joint 1 0 z + (joint 0 1 z + joint 0 0 z)
  ring

theorem start_path (n : Nat) (z : Labels n) :
    path (start n) (start n) z = iidLabels n z := by
  induction n with
  | zero =>
    simp only [path, start_replay, historyRowMass]
    change (∑ _ : PUnit, (1:ℝ) * ∑ _ : PUnit, (1:ℝ) * 1) = 1
    simp
  | succ n ih =>
    change path _ _ z = labelLaw z.1 * iidLabels n z.2
    rw [← ih z.2, ← blank_cell]
    simp only [path, start_replay]
    rw [sum_copies_succ, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    exact (congrArg (fun r => pad none j * matchesTape (blank n) t * r)
      (blank_row (n := n) j t z.1 z.2)).trans (mul_mul_mul_comm _ _ _ _)

/-- Every reachable leaf has the same product attack, summed over
    private branches. The complete tree has total probability one. -/
theorem conversation_normalized {P : T → ReplayWeights n K}
    (h : Conversation (start n) (start n) P) :
    (∀ z, (∑ τ, (P τ).eveMass z) = iidLabels n z) ∧ Success.mass P = 1 := by
  have he (z) := (h.exhaustive z).trans (start_path n z)
  refine ⟨he, ?_⟩
  unfold Success.mass
  simp only [← ReplayWeights.eve_total]
  rw [Finset.sum_comm]
  simp only [he, iidLabels_total]

end BellNoKey
end
end
