import PhasePartition
import PhaseData00
import PhaseData01
import PhaseData02
import PhaseData03
import PhaseData04
import PhaseData05
import PhaseData06
import PhaseData07
import PhaseData08
import PhaseData09
import PhaseData10
import PhaseData11
import PhaseData12
import PhaseData13
import PhaseData14
import PhaseData15

open HeavyJump
namespace BroomPhase
set_option maxRecDepth 50000
set_option maxHeartbeats 150000000
structure Bundle where
  leaves : ℕ
  initial : ℕ
  rows : List Row
def book : List Bundle := [
  ⟨2,1,[]⟩,
  ⟨3,1,[]⟩,
  ⟨4,1,[]⟩,
  ⟨5,2,rows5⟩,
  ⟨6,2,rows6⟩,
  ⟨7,3,rows7⟩,
  ⟨8,3,rows8⟩,
  ⟨9,4,rows9⟩,
  ⟨10,4,rows10⟩,
  ⟨11,5,rows11⟩,
  ⟨12,5,rows12⟩,
  ⟨13,6,rows13⟩,
  ⟨14,6,rows14⟩,
  ⟨15,7,rows15⟩,
  ⟨16,7,rows16⟩,
  ⟨17,8,rows17⟩,
  ⟨18,8,rows18⟩,
  ⟨19,9,rows19⟩,
  ⟨20,10,rows20⟩,
  ⟨21,10,rows21⟩,
  ⟨22,11,rows22⟩,
  ⟨23,11,rows23⟩,
  ⟨24,12,rows24⟩,
  ⟨25,12,rows25⟩,
  ⟨26,13,rows26⟩,
  ⟨27,13,rows27⟩,
  ⟨28,14,rows28⟩,
  ⟨29,14,rows29⟩,
  ⟨30,15,rows30⟩,
  ⟨31,15,rows31⟩,
  ⟨32,16,rows32⟩,
  ⟨33,17,rows33⟩,
  ⟨34,17,rows34⟩,
  ⟨35,18,rows35⟩,
  ⟨36,18,rows36⟩,
  ⟨37,19,rows37⟩,
  ⟨38,19,rows38⟩,
  ⟨39,20,rows39⟩,
  ⟨40,20,rows40⟩,
  ⟨41,21,rows41⟩,
  ⟨42,22,rows42⟩,
  ⟨43,22,rows43⟩,
  ⟨44,23,rows44⟩,
  ⟨45,23,rows45⟩,
  ⟨46,24,rows46⟩,
  ⟨47,24,rows47⟩,
  ⟨48,25,rows48⟩,
  ⟨49,26,rows49⟩,
  ⟨50,26,rows50⟩,
  ⟨51,27,rows51⟩,
  ⟨52,27,rows52⟩,
  ⟨53,28,rows53⟩,
  ⟨54,28,rows54⟩,
  ⟨55,29,rows55⟩,
  ⟨56,29,rows56⟩,
  ⟨57,30,rows57⟩,
  ⟨58,31,rows58⟩,
  ⟨59,31,rows59⟩,
  ⟨60,32,rows60⟩,
  ⟨61,32,rows61⟩,
  ⟨62,33,rows62⟩,
  ⟨63,33,rows63⟩,
  ⟨64,34,rows64⟩,
  ⟨65,35,rows65⟩,
  ⟨66,35,rows66⟩,
  ⟨67,36,rows67⟩,
  ⟨68,36,rows68⟩,
  ⟨69,37,rows69⟩,
  ⟨70,38,rows70⟩,
  ⟨71,38,rows71⟩,
  ⟨72,39,rows72⟩,
  ⟨73,39,rows73⟩,
  ⟨74,40,rows74⟩,
  ⟨75,40,rows75⟩,
  ⟨76,41,rows76⟩,
  ⟨77,42,rows77⟩,
  ⟨78,42,rows78⟩,
  ⟨79,43,rows79⟩,
  ⟨80,43,rows80⟩,
  ⟨81,44,rows81⟩,
  ⟨82,44,rows82⟩,
  ⟨83,45,rows83⟩,
  ⟨84,46,rows84⟩,
  ⟨85,46,rows85⟩,
  ⟨86,47,rows86⟩,
  ⟨87,47,rows87⟩,
  ⟨88,48,rows88⟩,
  ⟨89,49,rows89⟩,
  ⟨90,49,rows90⟩,
  ⟨91,50,rows91⟩,
  ⟨92,50,rows92⟩,
  ⟨93,51,rows93⟩,
  ⟨94,51,rows94⟩,
  ⟨95,52,rows95⟩,
  ⟨96,53,rows96⟩,
  ⟨97,53,rows97⟩,
  ⟨98,54,rows98⟩,
  ⟨99,54,rows99⟩,
  ⟨100,55,rows100⟩,
  ⟨101,56,rows101⟩,
  ⟨102,56,rows102⟩,
  ⟨103,57,rows103⟩,
  ⟨104,57,rows104⟩,
  ⟨105,58,rows105⟩,
  ⟨106,59,rows106⟩,
  ⟨107,59,rows107⟩,
  ⟨108,60,rows108⟩,
  ⟨109,60,rows109⟩,
  ⟨110,61,rows110⟩,
  ⟨111,62,rows111⟩,
  ⟨112,62,rows112⟩,
  ⟨113,63,rows113⟩,
  ⟨114,63,rows114⟩,
  ⟨115,64,rows115⟩,
  ⟨116,64,rows116⟩,
  ⟨117,65,rows117⟩,
  ⟨118,66,rows118⟩,
  ⟨119,66,rows119⟩,
  ⟨120,67,rows120⟩,
  ⟨121,67,rows121⟩,
  ⟨122,68,rows122⟩,
  ⟨123,69,rows123⟩,
  ⟨124,69,rows124⟩,
  ⟨125,70,rows125⟩,
  ⟨126,70,rows126⟩,
  ⟨127,71,rows127⟩,
  ⟨128,72,rows128⟩]

def Bundle.metadata (g : Bundle) : Bool :=
  let m := g.leaves-1
  let s := g.initial
  decide (1≤m ∧ 1≤s ∧ s≤m) && chain m s 1 1 g.rows &&
  (if s=1 then decide (m≤3) else localOK m s 1 1)

theorem metadata_ok : book.all Bundle.metadata=true := by decide +kernel
theorem all_rows : book.all (fun g=>g.rows.all Row.ok)=true := by
  simp only [book,List.all_cons,List.all_nil,Bool.and_true,rows5_ok,rows6_ok,rows7_ok,rows8_ok,rows9_ok,rows10_ok,rows11_ok,rows12_ok,rows13_ok,rows14_ok,rows15_ok,rows16_ok,rows17_ok,rows18_ok,rows19_ok,rows20_ok,rows21_ok,rows22_ok,rows23_ok,rows24_ok,rows25_ok,rows26_ok,rows27_ok,rows28_ok,rows29_ok,rows30_ok,rows31_ok,rows32_ok,rows33_ok,rows34_ok,rows35_ok,rows36_ok,rows37_ok,rows38_ok,rows39_ok,rows40_ok,rows41_ok,rows42_ok,rows43_ok,rows44_ok,rows45_ok,rows46_ok,rows47_ok,rows48_ok,rows49_ok,rows50_ok,rows51_ok,rows52_ok,rows53_ok,rows54_ok,rows55_ok,rows56_ok,rows57_ok,rows58_ok,rows59_ok,rows60_ok,rows61_ok,rows62_ok,rows63_ok,rows64_ok,rows65_ok,rows66_ok,rows67_ok,rows68_ok,rows69_ok,rows70_ok,rows71_ok,rows72_ok,rows73_ok,rows74_ok,rows75_ok,rows76_ok,rows77_ok,rows78_ok,rows79_ok,rows80_ok,rows81_ok,rows82_ok,rows83_ok,rows84_ok,rows85_ok,rows86_ok,rows87_ok,rows88_ok,rows89_ok,rows90_ok,rows91_ok,rows92_ok,rows93_ok,rows94_ok,rows95_ok,rows96_ok,rows97_ok,rows98_ok,rows99_ok,rows100_ok,rows101_ok,rows102_ok,rows103_ok,rows104_ok,rows105_ok,rows106_ok,rows107_ok,rows108_ok,rows109_ok,rows110_ok,rows111_ok,rows112_ok,rows113_ok,rows114_ok,rows115_ok,rows116_ok,rows117_ok,rows118_ok,rows119_ok,rows120_ok,rows121_ok,rows122_ok,rows123_ok,rows124_ok,rows125_ok,rows126_ok,rows127_ok,rows128_ok]

theorem leaf_counts : book.map Bundle.leaves=List.range' 2 127 := by decide +kernel
theorem transitions_counted : (book.flatMap Bundle.rows).length=3424 := by decide +kernel

/-- Each row is a unique two-head switch in its stated rational interval. Every weight
on the full half-line with two distinct winners is one of these switching times. -/
theorem complete_table {g : Bundle} (hg : g∈book) :
    (∀ r∈g.rows,r.atSwitch r.time) ∧
    (∀ w : ℝ,1≤w → (transition (g.leaves-1) w ↔ ∃ r∈g.rows,w=r.time)) ∧
    (∀ w : ℝ,1≤w → {j | wins (g.leaves-1) j w}=selected g.initial w g.rows) := by
  have rows := List.all_eq_true.mp all_rows g hg
  have good := List.all_eq_true.mp rows
  refine ⟨fun r hr=>r.time_spec (good r hr),?_⟩
  have C := List.all_eq_true.mp metadata_ok g hg
  simp only [Bundle.metadata,Bool.and_eq_true,decide_eq_true_eq] at C
  obtain ⟨⟨⟨m1,s1,sm⟩,ord⟩,initial⟩ := C
  have start : Strict (g.leaves-1) g.initial (1/1) := by
    rw [div_one]
    split_ifs at initial with e
    · rw [e];have m3 : g.leaves-1≤3 := of_decide_eq_true initial
      exact ⟨by decide,m1,fun j jl ju ne=>no_switch_at_most_four m1 (by omega) le_rfl (by omega) ju⟩
    · simpa using localOK_sound (by omega : 2≤g.initial) sm (by decide : 0<1) (by decide : 1≤1) initial
  constructor
  · simpa using full_axis good ord (by decide : 0<1) (by decide : 1≤1) (by simpa using start)
  · simpa using full_winners good ord (by decide : 0<1) (by decide : 1≤1) (by simpa using start)
end BroomPhase
