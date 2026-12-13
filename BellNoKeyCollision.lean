
module

public import BellNoKeyRectangular

@[expose] public section
noncomputable section
open Matrix
open scoped BigOperators
namespace BellNoKey

variable {K A B I Z : Type*}
variable [Fintype K] [Fintype A] [Fintype B] [Fintype I] [Fintype Z]

/-- Sum the per-key inequality (7) for all possible Alice key outputs.
    This is the unnormalised form of the collision comparison in (9). -/
theorem all_key_collision (T : MomentTable (A × B) I Z)
    (d : K → A → ℝ) (g : B → ℝ)
    (hd : ∀ k i, 0 ≤ d k i) (hg : ∀ j, 0 ≤ g j)
    (f : A → ℝ) (hf : ∀ i, 0 ≤ f i)
    (hsupp : ∀ k i, f i = 0 → d k i = 0)
    (hcommon : ∀ k, ∃ v : I → ℝ, ∀ j,
      rowMatrix T f j *ᵥ v = rowMatrix T (d k) j *ᵥ T.ell) :
    (∑ j, g j * ∑ k, (∑ z, rowMass T (d k) j z)^2 / (∑ z, rowMass T f j z)) ≤
      ∑ z, ∑ k, (∑ j, g j * rowMass T (d k) j z)^2 / (∑ j, g j * rowMass T f j z) := by
  have h : ∀ k, (∑ j, g j * ((∑ z, rowMass T (d k) j z)^2 /
      ∑ z, rowMass T f j z)) ≤
      ∑ z, (∑ j, g j * rowMass T (d k) j z)^2 / (∑ j, g j * rowMass T f j z) := by
    intro k
    obtain ⟨v,hv⟩ := hcommon k
    exact rectangular_table_comparison T f (d k) g hf hg (hsupp k) v hv
  simpa only [Finset.mul_sum, Finset.sum_comm (s := (Finset.univ : Finset K))] using
    Finset.sum_le_sum (fun k (_ : k ∈ (Finset.univ : Finset K)) => h k)

def posterior (k0 : K) [DecidableEq K] (u : K → ℝ) (q : ℝ) (k : K) : ℝ :=
  if q = 0 then (if k = k0 then 1 else 0) else u k / q

theorem posteriorNorm (k0 : K) [DecidableEq K] (u : K → ℝ) (q : ℝ)
    (h : ∑ k, u k = q) : (∑ k, posterior k0 u q k) = 1 := by
  by_cases hq : q = 0
  · simp [posterior,hq]
  · simp [posterior,hq,← Finset.sum_div,h,div_self hq]

theorem posterior_collision_cancel (k0 : K) [DecidableEq K]
    (u : K → ℝ) (q : ℝ) :
    q * (∑ k, posterior k0 u q k ^ 2) = ∑ k, (u k)^2 / q := by
  by_cases hq : q = 0
  · simp [hq]
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [posterior, if_neg hq]
    field_simp

/-- Normalize both rows of an unnormalised collision comparison by the same
    positive probability of the public transcript. -/
theorem normalizeCollision (k0 : K) [DecidableEq K]
    (jMass : B → ℝ) (zMass : Z → ℝ) (g : B → ℝ)
    (jKey : B → K → ℝ) (zKey : Z → K → ℝ) (τWeight : ℝ)
    (hτ : 0 < τWeight)
    (h : (∑ j, g j * ∑ k, jKey j k ^ 2 / jMass j) ≤
         ∑ z, ∑ k, zKey z k ^ 2 / zMass z) :
    (∑ j, ((g j * jMass j) / τWeight) *
      (∑ k, posterior k0 (jKey j) (jMass j) k ^ 2)) ≤
      (∑ z, (zMass z / τWeight) *
        (∑ k, posterior k0 (zKey z) (zMass z) k ^ 2)) := by
  have hL :
      (∑ j, ((g j * jMass j) / τWeight) *
        (∑ k, posterior k0 (jKey j) (jMass j) k ^ 2)) =
      (∑ j, g j * ∑ k, jKey j k ^ 2 / jMass j) / τWeight := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro j _
    rw [← posterior_collision_cancel k0 (jKey j) (jMass j)]
    ring
  have hR :
      (∑ z, (zMass z / τWeight) *
        (∑ k, posterior k0 (zKey z) (zMass z) k ^ 2)) =
      (∑ z, ∑ k, zKey z k ^ 2 / zMass z) / τWeight := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro z _
    rw [← posterior_collision_cancel k0 (zKey z) (zMass z)]
    ring
  rw [hL, hR]
  exact div_le_div_of_nonneg_right h hτ.le

end BellNoKey
end
end

