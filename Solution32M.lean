module

public import Challenge32M
public import BellNoKeyOverall

@[expose] public section
namespace BellNoKey

theorem bell_nonlocal_no_key : CounterexampleStatement :=
  ⟨counterexample_not_local, fun _ _ _ _ _ _ _ _ _ _ P record k0 hτ =>
    finite_adaptive_replay_attack P record k0 hτ⟩

end BellNoKey
end

