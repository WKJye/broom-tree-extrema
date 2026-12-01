import PhaseRows
namespace BroomPhase
set_option maxRecDepth 50000
set_option maxHeartbeats 300000000
def first1000 : Row := ⟨999,620,619,44339475395,17179869184,11084868849,4294967296⟩
def last1000 : Row := ⟨999,141,1,1343403601652497075,562949953421312,671701800826270537,281474976710656⟩
def first10000 : Row := ⟨9999,6657,6656,29657171499,17179869184,7414292875,4294967296⟩
def last10000 : Row := ⟨9999,1183,1,1292014803368934999,35184372088832,330755789662447959743,9007199254740992⟩
theorem first1000_ok : first1000.ok=true := by decide +kernel
theorem last1000_ok : last1000.ok=true := by decide +kernel
theorem first10000_ok : first10000.ok=true := by decide +kernel
theorem init1000_ok : localOK 999 620 1 1=true := by decide +kernel
theorem init10000_ok : localOK 9999 6657 1 1=true := by decide +kernel
theorem last10000_ok : last10000.ok=true := by decide +kernel
end BroomPhase
