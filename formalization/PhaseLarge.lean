import PhaseThresholdIds
import PhaseLargeData
open HeavyJump HeavyMono.First
namespace BroomPhase
private theorem a : firstWeight 999=first1000.time := first_id first1000_ok
  (by simpa [first1000] using localOK_sound (by decide : 2≤620) (by decide : 620≤999) (by decide : 0<1) (by decide : 1≤1) init1000_ok)
private theorem b : firstWeight 9999=first10000.time := first_id first10000_ok
  (by simpa [first10000] using localOK_sound (by decide : 2≤6657) (by decide : 6657≤9999) (by decide : 0<1) (by decide : 1≤1) init10000_ok)
theorem first1000_bracket : first1000.atSwitch (firstWeight 999) := a ▸ first1000.time_spec first1000_ok
theorem first10000_bracket : first10000.atSwitch (firstWeight 9999) := b ▸ first10000.time_spec first10000_ok
theorem last1000_bracket : last1000.atSwitch (last 999) :=
  last_id last1000_ok (by decide) rfl ▸ last1000.time_spec last1000_ok
theorem last10000_bracket : last10000.atSwitch (last 9999) :=
  last_id last10000_ok (by decide) rfl ▸ last10000.time_spec last10000_ok
end BroomPhase
