import PhasePartition
open HeavyJump HeavyMono.First Real Set
namespace BroomPhase
theorem first_id {r : Row} (cert : r.ok=true) (start : Strict r.m r.before 1) :
    firstWeight r.m=r.time := by
  have par := r.params cert
  have tm := r.time_spec cert
  obtain ⟨_,_,wl,_,ta,ts,sm⟩ := par
  have best : optimal r.m 1=r.before := start.only (optimal_spec (by omega) 1)
  have eq : lost r.m=Ioi r.time := by
    ext v;constructor
    · rintro ⟨hv,j,jl,jm,lt⟩
      rw [best] at lt
      by_contra b;have b' : v≤r.time := le_of_not_gt b
      have win : wins r.m r.before v := by
        rcases b'.eq_or_lt with e|l
        · rw [e];exact (tm.2.1 _).mpr (Or.inl rfl)
        rcases le_total r.left v with u|u
        · exact (tm.2.2.1 _ ⟨u,l⟩).win
        · exact (between_strict le_rfl hv u start (tm.2.2.1 _ ⟨le_rfl,tm.1.1⟩)).win
      exact not_lt_of_ge (win.2.2 j jl jm) lt
    · intro vv
      have wt := wl.trans tm.1.1.le
      have bw := (tm.2.1 r.after).mpr (Or.inr rfl)
      have gap := score_compare_forward ta ts sm wt vv (bw.2.2 r.before (by omega) sm)
      refine ⟨wt.trans (show r.time≤v from vv.le),r.after,ta,(by omega),?_⟩;rw [best];exact gap
  rw [firstWeight,eq,if_pos nonempty_Ioi,csInf_Ioi]
theorem last_id {r : Row} (cert : r.ok=true) (hm : 4≤r.m) (ha : r.after=1) :
    last r.m=r.time := by
  obtain ⟨wl,c,j,hl,win⟩ := last_spec hm
  have tm := r.time_spec cert
  obtain ⟨_,_,one,_,_,gt,_⟩ := r.params cert
  rw [ha] at gt
  apply unique_terminal_weight wl (one.trans tm.1.1.le) hl (by omega : 2≤r.before) c win
  · exact (tm.2.1 _).mpr (Or.inr ha.symm)
  · exact (tm.2.1 _).mpr (Or.inl rfl)
end BroomPhase
