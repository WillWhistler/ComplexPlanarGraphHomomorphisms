module

public import SymPlGH.Paper.Section14RecordMoveM2InvRun

/-!
# The record before the contraction and its rotated content (Lemma 14.8 on records, proof of Lemma 14.23)

The contraction first rotates the content of the white face around `z` when its list of darts starts at `z` or at
`L b` (`m2RotStage`). The rotation writes to the program, the expressions and the forms, and gives that face a new
content: the graph, the trees of the vertices, the stretches, the darts and entries of every face and the exponent
stay, and the program is extended (`M2RotAgree`). So every part of the contraction read off the graph, the trees and
the readings is the same for the rotated record (`M2RotAgree.m2z`, `M2RotAgree.treeAt`, `M2RotAgree.keyBound`,
`M2RotAgree.m2Fz`, `M2RotAgree.m2Tx`, ...).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

/-- **Two records that agree but for the program, the expressions, the forms and the contents**: the same graph,
trees of the vertices, stretches, darts and entries of the faces and exponent, the program of the second extending
that of the first. -/
structure M2RotAgree (r r₁ : Record) : Prop where
  graph : r₁.graph = r.graph
  vertexTrees : r₁.vertexTrees = r.vertexTrees
  stretches : r₁.stretches = r.stretches
  faces : r₁.faces.map (fun f => (f.1, f.2.1)) = r.faces.map (fun f => (f.1, f.2.1))
  program : ∃ more, r₁.program = r.program ++ more
  q : r₁.q = r.q

namespace M2RotAgree

theorem refl (r : Record) : M2RotAgree r r := ⟨rfl, rfl, rfl, rfl, ⟨[], by simp⟩, rfl⟩

theorem trans {r r₁ r₂ : Record} (hA : M2RotAgree r r₁) (hB : M2RotAgree r₁ r₂) : M2RotAgree r r₂ := by
  obtain ⟨m, hm⟩ := hA.program
  obtain ⟨m', hm'⟩ := hB.program
  exact ⟨hB.graph.trans hA.graph, hB.vertexTrees.trans hA.vertexTrees, hB.stretches.trans hA.stretches,
    hB.faces.trans hA.faces, ⟨m ++ m', by rw [hm', hm, List.append_assoc]⟩, hB.q.trans hA.q⟩

variable {r r₁ : Record} (hA : M2RotAgree r r₁) (d : ℕ)
include hA

theorem rtrees : r₁.rtrees = r.rtrees := by
  unfold Record.rtrees; rw [hA.vertexTrees, hA.stretches]

theorem trees : r₁.trees = r.trees := by
  unfold Record.trees; rw [hA.vertexTrees, hA.stretches]

theorem faces_darts : r₁.faces.map Prod.fst = r.faces.map Prod.fst := by
  have := congrArg (List.map Prod.fst) hA.faces
  simpa [List.map_map, Function.comp_def] using this

theorem faces_entries : r₁.faces.map (fun f => f.2.1) = r.faces.map (fun f => f.2.1) := by
  have := congrArg (List.map Prod.snd) hA.faces
  simpa [List.map_map, Function.comp_def] using this

theorem allItems : r₁.allItems = r.allItems := by
  have e := congrArg (fun L => L.flatMap fun e : List (List RItem) => e.flatten) hA.faces_entries
  simpa [Record.allItems, List.flatMap_map] using e

theorem usedKeys : r₁.usedKeys = r.usedKeys := by
  unfold Record.usedKeys
  rw [hA.rtrees]
  have e := congrArg (fun L => L.flatMap fun e : List (List RItem) => e.flatten) hA.faces_entries
  simp only [List.flatMap_map] at e
  rw [e]

theorem keyBound : r₁.keyBound = r.keyBound := by
  unfold Record.keyBound; rw [hA.usedKeys]

theorem m2z : r₁.m2z d = r.m2z d := by
  unfold Record.m2z; rw [hA.graph]

theorem atVertex : r₁.atVertex = r.atVertex := by
  funext i j; unfold Record.atVertex; rw [hA.graph]

theorem treeAt : r₁.treeAt = r.treeAt := by
  funext j; unfold Record.treeAt; rw [hA.vertexTrees, hA.atVertex]

theorem rerootAt : r₁.rerootAt = r.rerootAt := by
  funext B j; unfold Record.rerootAt; rw [hA.treeAt, hA.graph]

theorem stretchOf : r₁.stretchOf = r.stretchOf := by
  funext i; unfold Record.stretchOf; rw [hA.stretches]

theorem stretchItems : r₁.stretchItems = r.stretchItems := by
  funext i; unfold Record.stretchItems; rw [hA.stretches]

theorem m2Interval : r₁.m2Interval = r.m2Interval := by
  funext z; unfold Record.m2Interval; rw [hA.stretchOf, hA.treeAt, hA.graph]

theorem m2Fz : r₁.m2Fz d = r.m2Fz d := by
  unfold Record.m2Fz; rw [hA.m2Interval, hA.m2z]

theorem m2Ra : r₁.m2Ra d = r.m2Ra d := by
  unfold Record.m2Ra; rw [hA.graph, hA.m2z]

theorem m2Tx : r₁.m2Tx d = r.m2Tx d := by
  unfold Record.m2Tx; rw [hA.rerootAt, hA.keyBound, hA.m2Ra]

theorem m2Tx' : r₁.m2Tx' d = r.m2Tx' d := by
  unfold Record.m2Tx'; rw [hA.rerootAt, hA.keyBound, hA.graph, hA.m2z]

end M2RotAgree

end SymPlGH.Paper.Section14Record
