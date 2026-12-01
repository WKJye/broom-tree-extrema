import PhaseTerminal
open HeavyJump
namespace BroomPhase
set_option maxRecDepth 200000
set_option maxHeartbeats 20000000

private theorem lo24 : allBeat 23 2 197491822664603 8796093022208=true := by decide +kernel
private theorem up24 : allBeat 23 1 789967290660459 35184372088832=true := by decide +kernel
private theorem lo25 : allBeat 24 3 415929849024775 17592186044416=true := by decide +kernel
private theorem up25 : allBeat 24 1 831859698051597 35184372088832=true := by decide +kernel
private theorem sk25 : skipBeat 24 3 415929849024775 17592186044416=true := by decide +kernel

theorem last24 : 197491822664603/8796093022208<last 23 ∧ last 23<789967290660459/35184372088832 ∧
    ∀ j,wins 23 j (last 23) ↔ j=1 ∨ j=2 :=
  terminal_bounds (by decide) (by decide) (by norm_num) (by norm_num)
    (allBeat_ok (by decide) (by decide) (by decide) (by decide) lo24)
    (allBeat_ok (by decide) (by decide) (by decide) (by decide) up24) (by intro j l u;omega)

theorem last25 : 415929849024775/17592186044416<last 24 ∧ last 24<831859698051597/35184372088832 ∧
    ∀ j,wins 24 j (last 24) ↔ j=1 ∨ j=3 :=
  terminal_bounds (by decide) (by decide) (by norm_num) (by norm_num)
    (allBeat_ok (by decide) (by decide) (by decide) (by decide) lo25)
    (allBeat_ok (by decide) (by decide) (by decide) (by decide) up25)
    (skipBeat_ok (by decide) (by decide) (by decide) sk25)
end BroomPhase
