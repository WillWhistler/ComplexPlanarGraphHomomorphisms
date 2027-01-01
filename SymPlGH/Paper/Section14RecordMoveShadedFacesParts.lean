module

public import SymPlGH.Paper.Section14RecordMoveShadedFacesValue
public import SymPlGH.Paper.Section14RecordMoveShadedExtends

/-!
# The merged face of the shaded bigon on records, by its parts (proof of Lemma 14.23)

The parts of the merged face of `Record.shadedBigon` named one by one: the first face `W₁` (of `Q_y`) and the second
face `W₂` (of `P_x`), each listed to end at its corner (`Record.sbG₁`, `Record.sbG₂`); the new entries of `w₁` and `w₂`
and the darts of the merged face; the items renamed by the steps of the normal forms; the eight nodes of the content
with their rotations; the closings of the removed crossings; and the merged face itself (`Record.sbMerged`). The
record after the move has these expressions and this face (`Record.sb_exprs`, `Record.sb_faces`), and the old
contents keep their values (`Record.sb_contentMap_old`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

namespace Record

variable (r : Record) (d : ℕ)

/-- The first face: of the corner `Q_y`. -/
def sbF₁ : List ℕ × List (List RItem) × ℕ := r.faces.getD (faceOf r (r.graph.sbQ d)) ([], [], 0)
/-- The second face: of the corner `P_x`. -/
def sbF₂ : List ℕ × List (List RItem) × ℕ := r.faces.getD (faceOf r (r.graph.sbP d)) ([], [], 0)
/-- The first face listed to end at `Q_y`. -/
def sbG₁ : List ℕ × List (List RItem) × ℕ × ℕ := endAt r.program (r.sbF₁ d) (r.graph.sbQ d)
/-- The second face listed to end at `P_x`. -/
def sbG₂ : List ℕ × List (List RItem) × ℕ × ℕ := endAt r.program (r.sbF₂ d) (r.graph.sbP d)

/-- The items with the re-rooted keys renamed. -/
def sbRR (it : RItem) : RItem := (it.reroot r.sbKeyBound (r.sbParts d).vy.2).reroot r.sbKeyBound (r.sbParts d).vx.2

/-- The new entry of `w₁`. -/
def sbE₁' : List RItem :=
  (r.sbG₁ d).2.1.headD [] ++ (r.sbParts d).xg.ritems ++
    ((r.sbG₂ d).2.1.getLastD []).drop (stretchItemsOf (r.sbParts d).J).length

/-- The new entry of `w₂`. -/
def sbE₂' : List RItem :=
  (r.sbG₂ d).2.1.headD [] ++ (r.sbParts d).yg.ritems ++
    ((r.sbG₁ d).2.1.getLastD []).drop (stretchItemsOf (r.sbParts d).I).length

/-- The darts of the merged face. -/
def sbMdarts : List ℕ := (r.sbG₁ d).1.dropLast ++ (r.sbG₂ d).1.dropLast

/-- The entries of the merged face, renamed by the normal forms. -/
def sbMents : List (List RItem) :=
  ((r.sbE₁' d :: ((r.sbG₁ d).2.1.drop 1).dropLast) ++ (r.sbE₂' d :: ((r.sbG₂ d).2.1.drop 1).dropLast)).map
    fun e => NormStep.applyAll (r.sbParts d).steps (e.map (r.sbRR d))

/-- **The reading of the merged face before the normal forms** (the items re-keyed): the content of the merged face is
written on it, and the closings of the removed crossings find their sides in it. -/
def sbReading₀ : List RItem :=
  Record.faceReading (r.sbMdarts d, ((r.sbE₁' d :: ((r.sbG₁ d).2.1.drop 1).dropLast) ++
    (r.sbE₂' d :: ((r.sbG₂ d).2.1.drop 1).dropLast)).map fun e => e.map (r.sbRR d), 0)

/-- The rotation of the first content. -/
def sbK₁ : ℕ := (r.sbG₁ d).2.2.2 + sbItemsLen r.program (stretchItemsOf (r.sbParts d).I)
/-- The rotation of the second content. -/
def sbK₂ : ℕ := (r.sbG₂ d).2.2.2 + sbItemsLen r.program (stretchItemsOf (r.sbParts d).J)
/-- The letters of the string of the trees of the left side. -/
def sbLL : ℕ :=
  (itemsString r.program (stretchContour (((r.sbParts d).J ++ (r.sbParts d).I).filter fun f => !f.1))).length
/-- The letters of the string of `I`. -/
def sbLI : ℕ := (itemsString r.program (stretchContour (r.sbParts d).I)).length
/-- The last rotation. -/
def sbMr : ℕ := r.sbLI d + sbItemsLen r.program (((r.sbG₂ d).2.1.getLastD []).drop (stretchItemsOf (r.sbParts d).J).length)

/-- The eight nodes of the merged content. -/
def sbNodes : List ENode :=
  mergedNodes r.exprs.length (r.sbF₁ d).2.2 (r.sbK₁ d) (r.sbF₂ d).2.2 (r.sbK₂ d) (r.sbParts d).sLL.1
    (r.sbParts d).sI.1 (r.sbLL d) (r.sbLI d) (r.sbMr d)

/-- The closings of the removed crossings. -/
def sbCl : List ENode × List RItem × ℕ :=
  stubCloses (r.sbParts d).ny.2.1.1 (NormStep.stubs (r.sbParts d).steps)
    (r.sbReading₀ d) (r.exprs.length + 7) (r.exprs.length + 8)

/-- **The merged face** of the shaded bigon, before the renumbering of the darts. -/
def sbMerged₀ : List ℕ × List (List RItem) × ℕ :=
  (r.sbMdarts d, (r.sbMents d).map fun e => e.filter fun it =>
    decide (it.key ∉ (NormStep.stubs (r.sbParts d).steps).map Prod.fst), (r.sbCl d).2.2)

/-- **The merged face** of the shaded bigon. -/
def sbMerged : List ℕ × List (List RItem) × ℕ := renumberFace (ubKeep r.graph d) (r.sbMerged₀ d)

/-- The other faces after the shaded bigon. -/
def sbOthers : List (List ℕ × List (List RItem) × ℕ) :=
  ((List.range r.faces.length).filter fun i => decide (i ≠ faceOf r (r.graph.sbQ d) ∧ i ≠ faceOf r (r.graph.sbP d))).map
    fun i => renumberFace (ubKeep r.graph d) (let f := r.faces.getD i ([], [], 0)
      (f.1, f.2.1.map fun e => NormStep.applyAll (r.sbParts d).steps (e.map (r.sbRR d)), f.2.2))

theorem sb_exprs : (r.sb d).exprs = r.exprs ++ r.sbNodes d ++ (r.sbCl d).1 := by
  simp only [Record.sb, Record.shadedBigon, Option.get_some]
  rfl

theorem sb_program : (r.sb d).program = (r.sbParts d).ny.2.1.1 := by
  simp only [Record.sb, Record.shadedBigon, Option.get_some]

theorem sb_faces : (r.sb d).faces =
    if faceOf r (r.graph.sbQ d) = 0 ∨ faceOf r (r.graph.sbP d) = 0 then r.sbMerged d :: r.sbOthers d
    else r.sbOthers d ++ [r.sbMerged d] := by
  simp only [Record.sb, Record.shadedBigon, Option.get_some]
  rfl

theorem sb_merged_mem : r.sbMerged d ∈ (r.sb d).faces := by
  rw [sb_faces]
  split
  · exact List.mem_cons_self
  · exact List.mem_append_right _ (List.mem_singleton_self _)

end Record

end SymPlGH.Paper.Section14Record
