module

public import Challenge32M
public import BellNoKeyDistillation
public import BellNoKeyExecution
public import BellNoKeyTimeline

@[expose] public section
namespace BellNoKey

theorem protocol_security : ProtocolStatement := by
  intro n K T _ _ _ P h
  obtain ⟨hl,ht⟩ := conversation_normalized h
  exact ⟨hl, ht, fun A k₀ => Success.guessing (fun τ : A => P τ.val) k₀⟩

theorem bell_nonlocal_no_key : CounterexampleStatement :=
  ⟨counterexample_not_local, chsh_exact,
    fun i j z => actualWeights_nonnegative (inputCell i j) z,
    joint_behavior, behavior_total, joint_label, joint_marginals,
    fun _ _ _ _ P k₀ => explicit_replay_attack P k₀,
    protocol_security, no_distillable_bit⟩

end BellNoKey
end
