module

public import SymPlGH.Even.Direct.Seed.SeedInput
public import SymPlGH.Source.Numeric.NumericCheckerboardPrefixColours

/-!
# The shores of the live map

Lemma 14.23: at every clock of the schedule, the shore of a live dart (the shore of the
site of its original dart) is kept by the rotation and changed by the pairing (`liveMapAt_shored`).
A step erases a vertex of degree two and splices the rotations of its two neighbours, which lie on
one shore; the schedule carries a checkerboard colouring of every live map whose shores are those
of the original darts (`numericCheckerboardSchedulePrefix_colours`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Source SymPlGH.TwoSorted SymPlGH.Record SymPlGH.Record.Direct.SeedMap SymPlGH.Algorithm.Pfaffian

/-- The shores of a live map are coherent: the rotation keeps the shore and the pairing changes
it. -/
def LiveMap.Shored (M : LiveMap) : Prop :=
  ∀ i < M.count, M.shore (M.rot i) = M.shore i ∧ M.shore (M.pair i) = !M.shore i

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {D : FramedProductData P R}

/-- **The shores of the live map are coherent at every clock** (for Lemma 14.13), with the shore of a live
dart read on the site of its original dart. -/
theorem liveMapAt_shored (x : Input D) (clock : ℕ) : (liveMapAt (fun x => dartShore x) x clock).Shored := by
  have colours := MapCode.numericCheckerboardSchedulePrefix_colours (board D x) x.val.property.1 (seedColouring x)
    ((fieldedEvenCheckerboardSeedProgram D.residuePalette).run x.val.val).val.seed.val (List.replicate clock ())
  obtain ⟨next,rows,empty | ⟨plane,_,nextColour,retained,_,len,reads⟩⟩ := colours
  · intro i hi
    exfalso
    change i < (fieldedEvenCheckerboardSchedulePrefix D.residuePalette x.val.val (List.replicate clock ())).1.2.1.1.length at hi
    have rows' : (fieldedEvenCheckerboardSchedulePrefix D.residuePalette x.val.val (List.replicate clock ())).1.2.1 =
        next.checkerboardMoveRows := rows
    rw [rows'] at hi
    simp [numericSuccessorTable_length,empty.1] at hi
  · set s := fieldedEvenCheckerboardSchedulePrefix D.residuePalette x.val.val (List.replicate clock ())
    have rows' : s.1.2.1 = next.checkerboardMoveRows := rows
    have count : (liveMapAt (fun x => dartShore x) x clock).count = next.dartCount := by
      change s.1.2.1.1.length = _
      rw [rows']
      simp [numericSuccessorTable_length]
    have rotEq : ∀ d : Fin next.dartCount, (liveMapAt (fun x => dartShore x) x clock).rot d.val = (next.rotation d).val := by
      intro d
      change s.1.2.1.1.getD d.val 0 = _
      rw [rows']
      simp [List.getD_eq_getElem?_getD,numericSuccessorTable]
    have pairEq : ∀ d : Fin next.dartCount, (liveMapAt (fun x => dartShore x) x clock).pair d.val = (next.pairing d).val := by
      intro d
      change s.1.2.1.2.getD d.val 0 = _
      rw [rows']
      simp [List.getD_eq_getElem?_getD,numericSuccessorTable]
    have shoreEq : ∀ d : Fin next.dartCount, (liveMapAt (fun x => dartShore x) x clock).shore d.val = nextColour.shore d := by
      intro d
      change dartShore x (s.1.1.getD d.val 0) = _
      obtain ⟨r,sh,_⟩ := reads d
      have r' : (retained d).val = s.1.1[d.val]?.getD 0 := r
      rw [List.getD_eq_getElem?_getD,← r',dartShore_of_lt x (retained d).isLt,sh]
      rfl
    intro i hi
    rw [count] at hi
    set d : Fin next.dartCount := ⟨i,hi⟩
    have ri := rotEq d
    have pi := pairEq d
    simp only [d] at ri pi
    rw [ri,pi,shoreEq,shoreEq,show (liveMapAt (fun x => dartShore x) x clock).shore i = nextColour.shore d from shoreEq d]
    exact ⟨shore_rotation nextColour d,shore_pairing nextColour d⟩

end SymPlGH.Record.Direct
