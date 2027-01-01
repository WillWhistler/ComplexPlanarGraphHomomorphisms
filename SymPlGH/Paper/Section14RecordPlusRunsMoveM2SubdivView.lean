module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveM2Move
public import SymPlGH.Paper.Section14RecordMoveM2RotAgreeStage
public import SymPlGH.Paper.Section14RecordMoveM2InvRotStage

/-!
# The view of the rotated record against the record (Lemma 14.8)

The view of the rotated record (`Record.m2RotView`) has the dart code, the trees, the stretches and the key bound of
the record, and its program extends the program of the record (`M2SameShape`); so the parts of the contraction read
from these (the dart `ra`, the moved interval, the two re-rooted trees) are those of the record. Its faces have the
darts and the items at every dart of the faces of the record, with the same numbers (`m2RotView_faces`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

/-- **Two records with the same dart code, trees, stretches and key bound**, the program of the second extending
that of the first. -/
structure M2SameShape (r v : Record) : Prop where
  graph : v.graph = r.graph
  vertexTrees : v.vertexTrees = r.vertexTrees
  stretches : v.stretches = r.stretches
  program : ∃ more, v.program = r.program ++ more
  keyBound : v.keyBound = r.keyBound

namespace M2SameShape

theorem refl (r : Record) : M2SameShape r r := ⟨rfl, rfl, rfl, ⟨[], by simp⟩, rfl⟩

theorem trans {r v w : Record} (h₁ : M2SameShape r v) (h₂ : M2SameShape v w) : M2SameShape r w := by
  obtain ⟨m, hm⟩ := h₁.program
  obtain ⟨m', hm'⟩ := h₂.program
  exact ⟨h₂.graph.trans h₁.graph, h₂.vertexTrees.trans h₁.vertexTrees, h₂.stretches.trans h₁.stretches,
    ⟨m ++ m', by rw [hm', hm, List.append_assoc]⟩, h₂.keyBound.trans h₁.keyBound⟩

theorem of_rotAgree {r r₁ : Record} (hA : M2RotAgree r r₁) : M2SameShape r r₁ :=
  ⟨hA.graph, hA.vertexTrees, hA.stretches, hA.program, hA.keyBound⟩

theorem rotDarts (r : Record) (fi k : ℕ) : M2SameShape r (r.rotDarts fi k) :=
  ⟨rfl, rfl, rfl, ⟨[], by simp [Record.rotDarts]⟩, keyBound_rotDarts r fi k⟩

variable {r v : Record} (h : M2SameShape r v) (d : ℕ)
include h

theorem rtrees : v.rtrees = r.rtrees := by
  unfold Record.rtrees; rw [h.vertexTrees, h.stretches]

theorem trees : v.trees = r.trees := by
  unfold Record.trees; rw [h.vertexTrees, h.stretches]

theorem m2z : v.m2z d = r.m2z d := by
  unfold Record.m2z; rw [h.graph]

theorem atVertex : v.atVertex = r.atVertex := by
  funext i j; unfold Record.atVertex; rw [h.graph]

theorem treeAt : v.treeAt = r.treeAt := by
  funext j; unfold Record.treeAt; rw [h.vertexTrees, h.atVertex]

theorem rerootAt : v.rerootAt = r.rerootAt := by
  funext B j; unfold Record.rerootAt; rw [h.treeAt, h.graph]

theorem stretchOf : v.stretchOf = r.stretchOf := by
  funext i; unfold Record.stretchOf; rw [h.stretches]

theorem stretchItems : v.stretchItems = r.stretchItems := by
  funext i; unfold Record.stretchItems; rw [h.stretches]

theorem m2Interval : v.m2Interval = r.m2Interval := by
  funext z; unfold Record.m2Interval; rw [h.stretchOf, h.treeAt, h.graph]

theorem m2Fz : v.m2Fz d = r.m2Fz d := by
  unfold Record.m2Fz; rw [h.m2Interval, h.m2z]

theorem m2Ra : v.m2Ra d = r.m2Ra d := by
  unfold Record.m2Ra; rw [h.graph, h.m2z]

theorem m2Tx : v.m2Tx d = r.m2Tx d := by
  unfold Record.m2Tx; rw [h.rerootAt, h.keyBound, h.m2Ra]

theorem m2Tx' : v.m2Tx' d = r.m2Tx' d := by
  unfold Record.m2Tx'; rw [h.rerootAt, h.keyBound, h.graph, h.m2z]

end M2SameShape

section View

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen)

theorem m2RotView_of_not {r : Record} {d : ℕ} (hw : r.m2Wrap d = false) : r.m2RotView ops d = r := by
  unfold Record.m2RotView; rw [hw]; rfl

theorem m2RotView_of_wrap {r : Record} {d : ℕ} (hw : r.m2Wrap d = true) :
    r.m2RotView ops d = (m2RotStage ops r d).rotDarts (r.m2WhiteIdx d)
      ((r.m2White d).1.idxOf (r.graph.R (r.graph.L (r.m2z d)))) := by
  unfold Record.m2RotView; rw [hw]; rfl

/-- **The view of the rotated record has the shape of the record.** -/
theorem m2RotView_sameShape (r : Record) (d : ℕ) : M2SameShape r (r.m2RotView ops d) := by
  cases hw : r.m2Wrap d
  · rw [m2RotView_of_not ops hw]; exact M2SameShape.refl r
  · rw [m2RotView_of_wrap ops hw]
    exact (M2SameShape.of_rotAgree (m2RotStage_agree ops r d)).trans (M2SameShape.rotDarts _ _ _)

end View

end SymPlGH.Paper.Section14Record
