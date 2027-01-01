module

public import SymPlGH.Paper.Section14RecordTableLedgerRun

/-!
# The sides of the maps of the rotations at the records of the run (proof of Lemma 14.23, Section 14.10)

The entrance has sides for the maps of its rotations and every move keeps them, so every record of the run has them
(`Section14Pieces.rotSides_records`), and so has the closed record of an outcome (`Section14Pieces.outcome_rotSides`). The same holds for the shape of the expressions for their targets
(`Section14Pieces.tgtShape_records`, `Section14Pieces.outcome_tgtShape`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

namespace Section14Pieces

variable {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} {D : FramedProductData P R} (S : Section14Pieces D)

/-- **Every record of the run has sides for the maps of its rotations.** -/
theorem rotSides_records (x : Input D) : ∀ r ∈ (S.run x).records, r.RotSides := by
  have h := runMoves_rotSides (selectMove_spec D S.K S.Kt S.letters S.decs S.PM) S.moves S.movesPlus S.movesTgtShape S.close
    S.movesRotSides x (edges D x / 2) 0 (S.entrance x) (S.runState_entrance x) (S.entranceRotSides x)
  intro r hr
  simp only [Section14Pieces.run, recordRun] at hr
  rcases List.mem_cons.1 hr with rfl | hr
  · exact S.entranceRotSides x
  · exact h.1 r hr

/-- **The closed record of an outcome of the run has sides for the maps of its rotations.** -/
theorem outcome_rotSides {x : Input D} {r : Record} {root : ℕ} (h : (S.run x).outcome = some (r, root)) :
    r.RotSides := by
  obtain ⟨-, -, h3, -⟩ := S.run_spec
  obtain ⟨-, -, -, -, hmem, -⟩ := h3 x r root h
  exact S.rotSides_records x r hmem

/-- **Every record of the run has the shape of the expressions for their targets.** -/
theorem tgtShape_records (x : Input D) : ∀ r ∈ (S.run x).records, ExprsTgtShape r.exprs := by
  have h := runMoves_tgtShape (selectMove_spec D S.K S.Kt S.letters S.decs S.PM) S.moves S.movesPlus S.close
    S.movesRotSides S.movesTgtShape x (edges D x / 2) 0 (S.entrance x) (S.runState_entrance x) (S.entranceTgtShape x)
  intro r hr
  simp only [Section14Pieces.run, recordRun] at hr
  rcases List.mem_cons.1 hr with rfl | hr
  · exact S.entranceTgtShape x
  · exact h.1 r hr

/-- **The closed record of an outcome of the run has the shape of the expressions for their targets.** -/
theorem outcome_tgtShape {x : Input D} {r : Record} {root : ℕ} (h : (S.run x).outcome = some (r, root)) :
    ExprsTgtShape r.exprs := by
  obtain ⟨-, -, h3, -⟩ := S.run_spec
  obtain ⟨-, -, -, -, hmem, -⟩ := h3 x r root h
  exact S.tgtShape_records x r hmem

end Section14Pieces

end SymPlGH.Paper.Section14Record
