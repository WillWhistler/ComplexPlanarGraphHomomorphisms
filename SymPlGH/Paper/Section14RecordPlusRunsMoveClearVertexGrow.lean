module

public import SymPlGH.Paper.Section14RecordPlusRunsFaceCoverGrow
public import SymPlGH.Paper.Section14RecordMoveClearVertexCoreVerts

/-!
# The program of the clearing of a vertex, written first (Theorem 14.10, Lemma 14.11)

The clearing of the tree of a vertex (`Record.clearVertex`) writes the nodes of the strings of the stacks of the
cleared tree to the program. The record `Record.clearGrown r x` is `r` with that program and nothing else changed;
it keeps the invariant of the expansion and the cover of the faces (`clearGrown_plusCover`), and the clearing is a
change of `clearGrown r x` at the same program (`clearVertex_program_grown`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

/-- **The record with the program of the clearing of the vertex of `x`**, and nothing else changed. -/
def Record.clearGrown (r : Record) (x : ℕ) : Record :=
  match r.clearData x with
  | none => r
  | some (_, _, _, ws) => { r with program := ws }

theorem Record.clearGrown_progGrow {K : RecordKit} {letters : List ℕ} {r : Record} (hI : StageInv K letters r)
    (x : ℕ) : Record.ProgGrow r (r.clearGrown x) := by
  unfold Record.clearGrown
  split
  · exact ⟨⟨[], by simp⟩, rfl, rfl, rfl, rfl, rfl⟩
  · rename_i ρ ch gp ws hcd
    obtain ⟨-, more, hws⟩ := clearData_program hcd hI.backward hI.treesBelow hI.fit
    exact ⟨⟨more, hws⟩, rfl, rfl, rfl, rfl, rfl⟩

/-- **The clearing is at the program of `clearGrown`.** -/
theorem clearVertex_program_grown (r : Record) (x : ℕ) : (r.clearVertex x).program = (r.clearGrown x).program := by
  unfold Record.clearVertex Record.clearGrown
  cases r.clearData x with
  | none => rfl
  | some v => rfl

variable {Pd : PlusData} (Cat : PlusCatalogue Pd) (K : RecordKit)

/-- **The program of the clearing, written first, keeps the invariant of the expansion and the cover of the
faces.** -/
theorem clearGrown_plusCover (hCat : Cat.FlatRename) (hNew : Cat.FlatNew) (hK : K.DetachedLocal)
    {letters : List ℕ} {r : Record} (hI : StageInv K letters r) (x : ℕ)
    (hr : PlusInv Cat K r ∧ FaceCover Cat K r) :
    PlusInv Cat K (r.clearGrown x) ∧ FaceCover Cat K (r.clearGrown x) :=
  plusInvCover_extend hCat hNew hK hI.growInv (Record.clearGrown_progGrow hI x) hr

end SymPlGH.Paper.Section14Record
