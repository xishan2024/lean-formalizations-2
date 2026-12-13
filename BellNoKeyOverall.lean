module

public import BellNoKeyGuesser

@[expose] public section
noncomputable section
open scoped BigOperators
namespace BellNoKey

/-- Averaging the per-record guarantees preserves the quadratic global
    bound. Eve's deterministic rule is indexed by the public record. -/
theorem average_record_attack {T J K : Type*} [Fintype T] [Fintype J]
    (w a : T → ℝ) (p : T → J → K → ℝ)
    (hw : ∀ t, 0 ≤ w t) (hs : (∑ t, w t) = 1)
    (hp : ∀ t j k, 0 ≤ p t j k)
    (hf : ∀ t, ∃ g : J → K, a t ^ 2 ≤ ∑ j, p t j (g j)) :
    ∃ g : T → J → K,
      (∑ t, w t * a t)^2 ≤ ∑ t, w t * ∑ j, p t j (g t j) := by
  classical
  choose g hg using hf
  exact ⟨g, agreement_average w a (fun t => ∑ j, p t j (g t j)) hw
    (fun t => Finset.sum_nonneg fun j _ => hp t j (g t j)) hs hg⟩

/-- Quantitative impossibility for a key alphabet of at least two
    outcomes, when secrecy is measured by total variation from a uniform
    key independent of Eve's full observation. -/
theorem no_key_TV {Z K : Type*} [Fintype Z] [Fintype K] [DecidableEq K]
    (p : Z × K → ℝ) (q : Z → ℝ) (g : Z → K) (a : ℝ)
    (hP : (∑ x, p x) = 1) (hQ : (∑ z, q z) = 1)
    (hK : 2 ≤ Fintype.card K)
    (hg : a ^ 2 ≤ ∑ z, p (z, g z)) :
    a ^ 2 - 1 / 2 ≤ (∑ x : Z × K, |p x - q x.1 / (Fintype.card K : ℝ)|) / 2 := by
  have hc : (2 : ℝ) ≤ (Fintype.card K : ℝ) := by exact_mod_cast hK
  have hi : 1 / (Fintype.card K : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hc
  exact finite_security_gap _ _ _ _ hg (deterministic_guess_TV p q g hP hQ) hi

end BellNoKey
end
end

