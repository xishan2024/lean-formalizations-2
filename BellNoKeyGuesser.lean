module

public import BellNoKeyAdaptive
public import BellNoKeyViolation
public import BellNoKeySecurity

@[expose] public section
noncomputable section
open scoped BigOperators
namespace BellNoKey

variable {n : Nat} {K : Type} [Fintype K] [DecidableEq K]

private theorem mass_mul_posterior (k0 : K) (u : K → ℝ) (q : ℝ)
    (hu : ∀ k, 0 ≤ u k) (hs : (∑ k, u k) = q) (k : K) :
    q * posterior k0 u q k = u k := by
  by_cases hq : q = 0
  · have hz : u k = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hu j)).mp (hs.trans hq) k (Finset.mem_univ k)
    simp [hq, hz]
  · simp only [posterior, if_neg hq]
    field_simp

/-- The probability of equal output keys at a fixed public record and
    a rule for Eve depending only on that record and the label string. -/
theorem explicit_replay_attack (P : ReplayWeights n K) (k0 : K)
    (hτ : 0 < P.transcriptMass) :
    ∃ g : Copies (Fin 9) n → K,
      ((∑ j, ∑ k, P.bobAlice j k * P.r k j) / P.transcriptMass)^2 ≤
        (∑ z, P.eveAlice z (g z)) / P.transcriptMass := by
  classical
  have hm (z : Copies (Fin 9) n) :
      ∃ k : K, ∀ l : K, posterior k0 (P.eveAlice z) (P.eveMass z) l ≤
        posterior k0 (P.eveAlice z) (P.eveMass z) k := by
    obtain ⟨k, _, hk⟩ := Finset.exists_max_image Finset.univ
      (posterior k0 (P.eveAlice z) (P.eveMass z)) ⟨k0, Finset.mem_univ k0⟩
    exact ⟨k, fun l => hk l (Finset.mem_univ l)⟩
  choose g hg using hm
  refine ⟨g, ?_⟩
  have h := explicit_no_key_fixed_record P k0 hτ
    (fun z => posterior k0 (P.eveAlice z) (P.eveMass z) (g z)) hg
  have hl : (∑ j, (P.rightTotal j * P.bobMass j / P.transcriptMass) *
      (∑ k, posterior k0 (P.bobAlice j) (P.bobMass j) k *
        posterior k0 (fun l => P.r l j) (P.rightTotal j) k)) =
      (∑ j, ∑ k, P.bobAlice j k * P.r k j) / P.transcriptMass := by
    simp only [Finset.mul_sum, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    calc
      _ = ((P.bobMass j * posterior k0 (P.bobAlice j) (P.bobMass j) k) *
            (P.rightTotal j * posterior k0 (fun l => P.r l j) (P.rightTotal j) k)) /
             P.transcriptMass := by ring
      _ = _ := by
        rw [mass_mul_posterior k0 _ _ (P.bobAlice_nonneg j) (P.bobAlice_sum j),
          mass_mul_posterior k0 (fun l => P.r l j) (P.rightTotal j)
            (fun k => P.rNonneg k j) (show (∑ l, P.r l j) = P.rightTotal j from rfl)]
  have hr : (∑ z, (P.eveMass z / P.transcriptMass) *
      posterior k0 (P.eveAlice z) (P.eveMass z) (g z)) =
      (∑ z, P.eveAlice z (g z)) / P.transcriptMass := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro z _
    rw [div_mul_eq_mul_div,
      mass_mul_posterior k0 _ _ (P.eveAlice_nonneg z) (P.eveAlice_sum z)]
  simpa only [hl, hr] using h

theorem finite_adaptive_replay_attack {Msg SeedA SeedB : Type} [DecidableEq Msg]
    [Fintype SeedA] [Fintype SeedB] (P : FiniteAdaptive n Msg K SeedA SeedB)
    (record : List (Bool × Msg)) (k0 : K) (hτ : 0 < (P.weights record).transcriptMass) :
    ∃ g : Copies (Fin 9) n → K,
      ((∑ j, ∑ k, (P.weights record).bobAlice j k * (P.weights record).r k j) /
        (P.weights record).transcriptMass)^2 ≤
      (∑ z, (P.weights record).eveAlice z (g z)) / (P.weights record).transcriptMass :=
  explicit_replay_attack (P.weights record) k0 hτ

end BellNoKey
end
end

