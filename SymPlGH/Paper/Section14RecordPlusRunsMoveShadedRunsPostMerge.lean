module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedRunsStubDrop
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedPreCover
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedNormRun
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedMergeSb

/-!
# The record after the merge of the two faces across the bigon (Lemma 14.40)

After the juxtaposition, the rotation and the closings against the removed crossings, the record carries the
crossings and readout leaves of the trees before the normal forms with the removed crossings taken out, and its faces
are those of the record after the move, before the normal forms: the faces away from the bigon with their old items
re-rooted, and the merged face reading the merged items with the removed crossings filtered out, holding the merged
content (`Record.sbPostMerge`). It is the face list of the record after the move, the merged face first when one of
the two faces across the bigon is the first face, last otherwise (`Record.sbMF`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

namespace Record

variable (r : Record) (d : ℕ)

/-- The keys of the removed crossings. -/
def sbStubKeysM : List ℕ := (NormStep.stubs (r.sbParts d).steps).map Prod.fst

/-- The index of the merged face. -/
def sbMF : ℕ := if r.sbI₁ d = 0 ∨ r.sbI₂ d = 0 then 0 else (r.sbPreFaces d).length

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen)

/-- The merged face before the normal forms. -/
def sbPostFace : List ℕ × List (List RItem) × ℕ :=
  (((r.sbF d ops).faces.getD (r.sbMF d) ([], [], 0)).1,
    [stubsFilter (NormStep.stubs (r.sbParts d).steps) (r.sbMergedRot d)], (r.sbPipe d ops).contentOf 0)

/-- The faces after the merge, before the normal forms, in the order of the record after the move. -/
def sbPostMergeFaces : List (List ℕ × List (List RItem) × ℕ) :=
  if r.sbI₁ d = 0 ∨ r.sbI₂ d = 0 then r.sbPostFace d ops :: r.sbPreFaces d
  else r.sbPreFaces d ++ [r.sbPostFace d ops]

/-- **The record after the merge**: the program and the expressions of the move, the crossings and readout leaves
of the trees before the normal forms without the removed crossings, and the faces after the merge. -/
def sbPostMerge : Record :=
  ({ r.sbR d ops with exprs := (r.sbF d ops).exprs }).withState
    ((treesState (r.sbPreTrees d) (r.sbS₀ d)).dropKeys (r.sbStubKeysM d)) (r.sbPostMergeFaces d ops)

theorem sbPostMerge_program : (r.sbPostMerge d ops).program = (r.sbF d ops).program := rfl
theorem sbPostMerge_exprs : (r.sbPostMerge d ops).exprs = (r.sbF d ops).exprs := rfl
theorem sbPostMerge_faces : (r.sbPostMerge d ops).faces = r.sbPostMergeFaces d ops := rfl

theorem sbPostFaces_length : (r.sbPostMergeFaces d ops).length = (r.sbPreFaces d).length + 1 := by
  unfold sbPostMergeFaces; split <;> simp

theorem sbMF_lt : r.sbMF d < (r.sbPostMergeFaces d ops).length := by
  rw [sbPostFaces_length]; unfold sbMF; split <;> omega

theorem sbPostFaces_mF : (r.sbPostMergeFaces d ops).getD (r.sbMF d) ([], [], 0) = r.sbPostFace d ops := by
  unfold sbPostMergeFaces sbMF
  split
  · rfl
  · rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (le_refl _)]; simp

end Record

end SymPlGH.Paper.Section14Record
