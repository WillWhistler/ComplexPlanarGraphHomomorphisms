module

public import SymPlGH.Paper.Section14PlusWrapSplit

/-! One simultaneous level of reference subdivision, as a program. -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Paper.Section14Record (NB BB LNB filterWithProgram filterWithProgram_run)

open SymPlGH.Record.Direct.CompileProg (ifProgram ifProgram_run andP andP_run
  wordNodeCodeProgram wordNodeCodeProgram_run)
open SymPlGH.Record.Direct.CoreProg (natProgram natProgram_run mapWithProgram mapWithProgram_run
  flatMapWithProgram flatMapWithProgram_run entProgram entProgram_run inProgram inProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (ltP ltP_run subP subP_run notP notP_run getDP getDP_run
  isNatProgram isNatProgram_run singleProgram singleProgram_run consP consP_run)

section Cuts

variable {I : Type} {eI : BitEncoding I} (m : Program I ℕ eI NB) (cs : Program I (List ℕ) eI LNB)

/-- Is there a cut strictly inside the interval? -/
def cutInsideP : Program I Bool eI BB :=
  anyBoolFramedListProgram.comp (mapWithProgram cs
    (andP (ltP (natProgram 0) (entProgram NB)) (ltP (entProgram NB) (inProgram m))))

theorem cutInsideP_run (i : I) :
    (cutInsideP m cs).run i = (cs.run i).any (fun c => decide (0 < c ∧ c < m.run i)) := by
  rw [cutInsideP, Program.comp_run, mapWithProgram_run, Bool.eq_iff_iff,
    anyBoolFramedListProgram_eq_true_iff, List.any_eq_true]
  simp only [List.mem_map, andP_run, ltP_run, natProgram_run, entProgram_run, inProgram_run]
  simp
  exact exists_congr fun _ => and_congr Iff.rfl (and_congr Iff.rfl decide_eq_true_iff)

/-- Keep cuts before the split point. -/
def cutBeforeP : Program I (List ℕ) eI LNB :=
  filterWithProgram cs (ltP (entProgram NB) (inProgram m))

theorem cutBeforeP_run (i : I) : (cutBeforeP m cs).run i = cutBefore (m.run i) (cs.run i) := by
  simp only [cutBeforeP, cutBefore, filterWithProgram_run, ltP_run, entProgram_run, inProgram_run]
  rfl

/-- Keep cuts after the split point and translate their origin. -/
def cutAfterP : Program I (List ℕ) eI LNB :=
  mapWithProgram (filterWithProgram cs (ltP (inProgram m) (entProgram NB)))
    (subP (entProgram NB) (inProgram m))

theorem cutAfterP_run (i : I) : (cutAfterP m cs).run i = cutAfter (m.run i) (cs.run i) := by
  simp only [cutAfterP, cutAfter, mapWithProgram_run, filterWithProgram_run, subP_run, ltP_run,
    entProgram_run, inProgram_run]
  rfl

end Cuts

/-- The children of one reference. The two slots retain their numbers when the
orientation reverses their order. A dual reverses orientation without moving cuts. -/
def cutChildrenP : Program (CutJob × CutDB) (List CutJob) (prodBitEncoding cutJobB cutDBB) cutJobsB :=
  let z := projectFirst cutJobB cutDBB
  let db := projectSecond cutJobB cutDBB
  let ib := (projectFirst _ _).comp z
  let i := (projectFirst NB BB).comp ib
  let b := (projectSecond NB BB).comp ib
  let ac := (projectSecond _ _).comp z
  let a := (projectFirst _ _).comp ac
  let cs := (projectSecond _ _).comp ac
  let tables := (projectSecond _ _).comp db
  let addrs := (projectFirst LNB LNB).comp tables
  let lens := (projectSecond LNB LNB).comp tables
  let xa := (getDP i addrs 0).fanout a
  let code := wordNodeCodeProgram.comp (getDP i ((projectFirst _ _).comp db) .empty)
  let t := (projectFirst NB _).comp code
  let xy := (projectSecond NB _).comp code
  let x := (projectFirst NB NB).comp xy
  let y := (projectSecond NB NB).comp xy
  let l := (projectSecond _ _).comp (catAddressP.comp (((getDP x addrs 0).fanout (natProgram 0)).fanout xa))
  let r := (projectSecond _ _).comp (catAddressP.comp (((getDP y addrs 0).fanout (natProgram 1)).fanout xa))
  let d := (projectSecond _ _).comp (dualAddressP.comp ((getDP x addrs 0).fanout xa))
  let lx := getDP x lens 0
  let ly := getDP y lens 0
  let xb := x.fanout b
  let yb := y.fanout b
  let keep := singleProgram z
  let rev := consP (yb.fanout (r.fanout (cutBeforeP ly cs)))
    (singleProgram (xb.fanout (l.fanout (cutAfterP ly cs))))
  let fwd := consP (xb.fanout (l.fanout (cutBeforeP lx cs)))
    (singleProgram (yb.fanout (r.fanout (cutAfterP lx cs))))
  let dual := singleProgram ((x.fanout (notP b)).fanout (d.fanout cs))
  ifProgram (cutInsideP (getDP i lens 0) cs)
    (ifProgram (isNatProgram t 3) (ifProgram b rev fwd) (ifProgram (isNatProgram t 4) dual keep))
    keep

theorem cutChildrenP_run (z : CutJob) (db : CutDB) :
    cutChildrenP.run (z, db) = cutChildren db z := by
  obtain ⟨⟨i, b⟩, a, cs⟩ := z
  simp only [cutChildrenP, cutChildren, ifProgram_run, cutInsideP_run, cutBeforeP_run, cutAfterP_run,
    isNatProgram_run, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    getDP_run, natProgram_run, wordNodeCodeProgram_run, singleProgram_run, consP_run, notP_run,
    catAddressP_run, dualAddressP_run]
  cases db.1.getD i .empty with
  | empty => rfl
  | letter _ o => cases o <;> rfl
  | cat _ _ => cases b <;> rfl
  | dual _ => rfl

/-- Run the same subdivision on each reference in list order. -/
def cutWaveP : Program (List CutJob × CutDB) (List CutJob) (prodBitEncoding cutJobsB cutDBB) cutJobsB :=
  flatMapWithProgram (projectFirst cutJobsB cutDBB)
    (cutChildrenP.comp ((entProgram cutJobB).fanout (inProgram (projectSecond cutJobsB cutDBB))))

theorem cutWaveP_run (l : List CutJob) (db : CutDB) : cutWaveP.run (l, db) = cutWave db l := by
  simp only [cutWaveP, cutWave, flatMapWithProgram_run, Program.comp_run, Program.fanout_run,
    entProgram_run, inProgram_run, projectFirst_run, projectSecond_run, cutChildrenP_run]

end SymPlGH.Paper.Section14Composite
