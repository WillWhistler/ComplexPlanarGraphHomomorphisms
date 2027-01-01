module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsTangleSlots
public import SymPlGH.Paper.Section14RecordPlusRunsEntranceCover
public import SymPlGH.Paper.Section14RecordPlusRunsMoveRotContent

/-!
# The runs through a face whose content is a state (Lemma 14.40, Lemma 14.22)

In a face whose content is a tangle with no source (a box), the letters on one run of the content lie on one run of
the diagram (`linkedAt_wLinked`); a letter of the target of the content is joined to the letter of the reading at its
place. So two letters of the reading whose places the box pairs lie on one run (`boxFace_pair`), and a letter of the
reading whose place goes to a marker lies on the run of that marker, an end (`boxFace_end`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {R : Record}

/-- A letter of the target of the content of a face is joined to the letter of the reading at its place. -/
theorem tgt_wJoin {f : ℕ} (hf : f < R.faces.length) {j : ℕ}
    (hj : j < (runTgt (Cat.plusProgram R.program) (Record.nodeTagged Cat K R (Record.faceContent R f)) 0).length)
    {s : ℕ × ℕ × ℕ} (hs : (Record.readingSlots Cat R f)[j]? = some s) :
    Record.WJoin Cat K R
      (.content f ((tgtL (Cat.plusProgram R.program) (Record.nodeTagged Cat K R (Record.faceContent R f)) 0).getD j
        (0, 0)))
      (.side s.1 s.2.1 s.2.2) := by
  refine ⟨hf, j, (runTgt (Cat.plusProgram R.program) (Record.nodeTagged Cat K R (Record.faceContent R f)) 0)[j].2,
    ?_, hs⟩
  rw [List.getElem?_eq_getElem hj]
  simp [tgtL, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]

/-- **Two letters of the reading of a box whose places the box pairs lie on one run.** -/
theorem boxFace_pair {f : ℕ} (hf : f < R.faces.length) {π : TPt → TPt}
    (hT : Tangle (Cat.plusProgram R.program) (Record.nodeTagged Cat K R (Record.faceContent R f)) 0 π)
    {j j' : ℕ}
    (hj : j < (runTgt (Cat.plusProgram R.program) (Record.nodeTagged Cat K R (Record.faceContent R f)) 0).length)
    (hjj : π (.t j) = .t j')
    {s s' : ℕ × ℕ × ℕ} (hs : (Record.readingSlots Cat R f)[j]? = some s)
    (hs' : (Record.readingSlots Cat R f)[j']? = some s') :
    Record.WLinked Cat K R (.side s.1 s.2.1 s.2.2) (.side s'.1 s'.2.1 s'.2.2) := by
  have hv := hT.valid (.t j) hj
  rw [hjj] at hv
  have hl := hT.link (.t j) hj
  rw [hjj] at hl
  have h1 := tgt_wJoin (Cat := Cat) (K := K) hf hj hs
  have h2 := tgt_wJoin (Cat := Cat) (K := K) hf hv hs'
  have h3 := linkedAt_wLinked (Cat := Cat) (K := K) hf hl
  exact (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ h1)).trans _ _ _
    (h3.trans _ _ _ (Relation.EqvGen.rel _ _ h2))

/-- **A letter of the reading of a box whose place goes to a marker lies on the run of that marker**, an end. -/
theorem boxFace_end {f : ℕ} (hf : f < R.faces.length) {π : TPt → TPt}
    (hT : Tangle (Cat.plusProgram R.program) (Record.nodeTagged Cat K R (Record.faceContent R f)) 0 π)
    {j : ℕ}
    (hj : j < (runTgt (Cat.plusProgram R.program) (Record.nodeTagged Cat K R (Record.faceContent R f)) 0).length)
    {e₀ : ℕ × ℕ} (hje : π (.t j) = .e e₀)
    {s : ℕ × ℕ × ℕ} (hs : (Record.readingSlots Cat R f)[j]? = some s) :
    Record.WLinked Cat K R (.side s.1 s.2.1 s.2.2) (.content f e₀) ∧ Record.WEnd Cat K R (.content f e₀) := by
  have hv := hT.valid (.t j) hj
  rw [hje] at hv
  have hl := hT.link (.t j) hj
  rw [hje] at hl
  have h1 := tgt_wJoin (Cat := Cat) (K := K) hf hj hs
  have h3 := linkedAt_wLinked (Cat := Cat) (K := K) hf hl
  refine ⟨(Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ h1)).trans _ _ _ h3, hf, ?_⟩
  exact (endsAt_zero _ e₀).mp hv

end SymPlGH.Paper.Section14Record
