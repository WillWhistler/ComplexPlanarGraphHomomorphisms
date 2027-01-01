module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBCovered
public import SymPlGH.Paper.Section14RecordPlusRunsGrowSame
public import SymPlGH.Paper.Section14RecordPlusRunsFaceCoverGrow
public import SymPlGH.Paper.Section14RecordMoveWBClearPassInvStage

/-!
# The pass of a deleted corner: the head of the row (Theorem 14.10, `Clearing`; Lemma 14.23)

The row of the runs of the pass of the deleted corner at `k` starts at the record `r` before the pass: the program
grows to that of the pass (`Record.ExtOK`), and the expressions grow to those of the pass, the two chains of placed
cups on the content of the face of `k` and on the map of its form (`Record.sameDiagram_grow`). The record
`Record.passGrown` reached so keeps the runs of the diagram and the cover of the faces, and its expressions are
covered (`passGrown_head`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {Pd : PlusData} {Cat : PlusCatalogue Pd} {K : RecordKit} {letters : List ℕ} {r : Record} {k : ℕ}

/-- **The record before the pass with the program and the expressions of the pass.** -/
def Record.passGrown (r : Record) (k : ℕ) : Record :=
  { r with program := (r.passRec k).program, exprs := (r.passRec k).exprs }

/-- The record before the pass with the program of the pass. -/
def Record.passGrownP (r : Record) (k : ℕ) : Record := { r with program := (r.passRec k).program }

theorem passGrown_program : (r.passGrown k).program = (r.passRec k).program := rfl
theorem passGrown_exprs : (r.passGrown k).exprs = (r.passRec k).exprs := rfl
theorem passGrown_faces : (r.passGrown k).faces = r.faces := rfl

/-- **The head of the row of the runs of the pass**: the record with the program and the expressions of the pass keeps
the runs of the diagram and the cover of the faces, and its expressions are covered. -/
theorem passGrown_head (htr : Cat.TransColour) (hCat : Cat.FlatRename) (hNew : Cat.FlatNew) (hK : K.DetachedLocal)
    (hS : StageInv K letters r) (hs : PassSpot r k) (hSP : StageInv K letters (r.passRec k))
    (hP : PlusInv Cat K r ∧ FaceCover Cat K r) :
    PlusRunInvW Cat K (r.passGrown k) ∧ FaceCover Cat K (r.passGrown k) ∧ Record.Covered Cat K (r.passGrown k) := by
  obtain ⟨⟨more, hm⟩, ⟨new, hnew⟩⟩ := passRec_extends hS hs
  have hgrow : Record.ProgGrow r (r.passGrownP k) := ⟨⟨more, hm⟩, rfl, rfl, rfl, rfl, rfl⟩
  have hPa : PlusInv Cat K (r.passGrownP k) := plusInv_extend Cat K hCat hNew hK hS.growInv hgrow hP.1
  have hFa : FaceCover Cat K (r.passGrownP k) := faceCover_extend hCat hNew hK hS.growInv hgrow hP.1 hP.2
  have hlenP : r.program.length ≤ (r.passGrownP k).program.length := by
    show r.program.length ≤ (r.passRec k).program.length; rw [hm]; simp
  have hEa : r.Extends (r.passGrownP k) := ⟨⟨more, hm⟩, ⟨[], (List.append_nil r.exprs).symm⟩⟩
  have hTa : (r.passGrownP k).WellTyped K :=
    wellTyped_extend ⟨hS.backward, hS.exprsBelow, hS.typed, hK⟩ hEa
      (fun i h₁ h₂ => absurd h₂ (by show ¬ i < r.exprs.length; omega))
  have hbelow : ∀ e ∈ (r.passGrownP k).exprs, e.NodesBelow (r.passGrownP k).program.length := fun e he =>
    ENode.nodesBelow_mono hlenP e (hS.exprsBelow e he)
  have hfl0 : ∀ f, Record.faceContent r f < r.exprs.length ∨ r.faces.length ≤ f := by
    intro f
    by_cases hf : f < r.faces.length
    · obtain ⟨its, hl, -⟩ := hS.contentItems _ (List.getElem_mem hf)
      left
      have := Record.exprLegs_lt hl
      show (r.faces.getD f ([], [], 0)).2.2 < _
      rw [List.getD_eq_getElem _ _ hf]; exact this
    · exact .inr (by omega)
  have hlt : ∀ f, Record.faceContent (r.passGrownP k) f < (r.passGrownP k).exprs.length := by
    intro f
    show Record.faceContent r f < r.exprs.length
    rcases hfl0 f with h | h
    · exact h
    · obtain ⟨c, hc, -⟩ := hs.face_k
      obtain ⟨its, hl, -⟩ := hS.contentItems c hc
      have := Record.exprLegs_lt hl
      show (r.faces.getD f ([], [], 0)).2.2 < _
      rw [List.getD_eq_default _ _ h]; show 0 < _; omega
  have hSD : Record.SameDiagram Cat K (r.passGrownP k) (r.passGrown k) :=
    Record.sameDiagram_grow htr hCat hK hSP.backward hTa hbelow hS.exprBackward hPa.covered rfl
      (by show (r.passRec k).exprs = r.exprs ++ new; exact hnew) rfl rfl rfl hlt
  have hlegs : ∀ f, (r.passGrown k).exprLegs K (Record.faceContent (r.passGrown k) f) =
      (r.passGrownP k).exprLegs K (Record.faceContent (r.passGrownP k) f) := by
    intro f
    have hE2 : (r.passGrownP k).Extends (r.passGrown k) :=
      ⟨⟨[], by rw [List.append_nil]; rfl⟩, ⟨new, by show (r.passRec k).exprs = r.exprs ++ new; exact hnew⟩⟩
    exact exprLegs_extend (K := K) (r := r.passGrownP k) (r' := r.passGrown k) hK hE2 hSP.backward hbelow
      (itemsOn_of_wellTyped hTa) _ (hlt f)
  refine ⟨hSD.plusRunInvW hPa.runs, hSD.face_cover hlegs hFa, ?_⟩
  exact passRec_covered hCat hK hS hs hP.1.covered

end SymPlGH.Paper.Section14Record
