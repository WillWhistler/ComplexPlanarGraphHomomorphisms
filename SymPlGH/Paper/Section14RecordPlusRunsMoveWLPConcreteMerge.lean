module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWLPConcreteMergeData

/-!
# The bigon merged into the face beyond keeps the runs of the diagram (Lemma 14.11, proof of Lemma 14.23)

From the record with the emitted vector (`Record.wlpTrackRun`) to the record `R` after the move for one term, the
bigon and the face beyond merge into one face: the content of the face beyond after the move is the juxtaposition of
the emitted vector and the rotated old content followed by the closing along `U` and the last rotation
(`wlpMerge_row_some`, `wlpMerge_row_none`), and it reads the reading this row reaches (`beyond_split`). The other faces
keep their readings and contents (`Record.wlpMerge_other_face`), the keys other than that of `U` keep their sides
(`Record.wlpMerge_sideAgree`), and the shared leaves agree (`Record.wlpMerge_shared`); the nodes written past the
program before the closing occur nowhere else (`Record.wlpMerge_absent_all`). So `R` keeps the runs of the diagram
(`Record.wlpMerge_plusRunInvW`, from `Record.mergeL_plusRunInvW`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {letters : List ℕ} {Kt : OpenKit}
  {bank : Bool → ℕ → Prop} {Gen : NVal → Prop} {ops : KitFormOps K Kt letters bank Gen} {cT : ℕ → ℕ}
  {dT : Bool → ℕ → ℕ}

namespace Record

variable (r : Record) (d : ℕ)

/-- **The face of the record with the emitted vector of a face after the move**: the merged face goes to the bigon,
the others to their faces. -/
def wlpMergeMap (f : ℕ) : ℕ := if f = r.wlpMergeIdx d then r.wlpBigonIdx d else r.wlpFaceMap d f

end Record

section FaceMap

variable {r R : Record} {d : ℕ} {lk : LeafEmission} {U : Option (ℕ × ℕ × Bool)} {cz : ℕ} {th : RForest}
  (hS : StageInv K letters r) (hR : wlpStep ops lk r d = some R)
  (hs : hubSplit (r.vertexTreeAt (r.graph.leafR₂ d)) = some (U, cz, th)) (hF : LeafFaces r d U)
include hS hR hs hF

theorem Record.wlpMergeMap_lt : ∀ f < R.faces.length, r.wlpMergeMap d f < r.faces.length := by
  intro f hf
  unfold Record.wlpMergeMap
  split
  · exact hF.bigon_lt
  · exact (wlpStep_face_getD hS hR hs hF hf).2

theorem Record.wlpMergeMap_mF : r.wlpMergeMap d (r.wlpMergeIdx d) = r.wlpBigonIdx d := by
  unfold Record.wlpMergeMap; rw [if_pos rfl]

theorem Record.wlpMergeMap_ne : ∀ f < R.faces.length, r.wlpMergeMap d f ≠ r.wlpBeyondIdx d := by
  intro f _
  unfold Record.wlpMergeMap
  split
  · exact hF.bigon_ne_beyond
  · rename_i hfm
    intro h
    rw [← Record.wlpFaceMap_mergeIdx hF] at h
    exact hfm (Record.wlpFaceMap_inj r d h)

theorem Record.wlpMergeMap_inj : ∀ f < R.faces.length, ∀ f' < R.faces.length,
    r.wlpMergeMap d f = r.wlpMergeMap d f' → f = f' := by
  intro f _ f' _ h
  unfold Record.wlpMergeMap at h
  split at h <;> split at h
  · rename_i h1 h2; rw [h1, h2]
  · exact absurd h.symm (Record.wlpFaceMap_ne_bigon r d f')
  · exact absurd h (Record.wlpFaceMap_ne_bigon r d f)
  · exact Record.wlpFaceMap_inj r d h

theorem Record.wlpMergeMap_onto : ∀ g < r.faces.length, g ≠ r.wlpBeyondIdx d →
    ∃ f < R.faces.length, r.wlpMergeMap d f = g := by
  intro g hg hgy
  have hl := wlpStep_faces_length hS hR hs hF
  have hmlt := (Record.wlpMerge_beyond_face (lk := lk) hS hR hs hF).1
  by_cases hgb : g = r.wlpBigonIdx d
  · exact ⟨r.wlpMergeIdx d, hmlt, by rw [Record.wlpMergeMap_mF hS hR hs hF, hgb]⟩
  · have hb := hF.bigon_lt
    refine ⟨if g < r.wlpBigonIdx d then g else g - 1, by split_ifs <;> omega, ?_⟩
    have hφ : r.wlpFaceMap d (if g < r.wlpBigonIdx d then g else g - 1) = g := by
      unfold Record.wlpFaceMap; split_ifs <;> omega
    unfold Record.wlpMergeMap
    rw [if_neg, hφ]
    intro h
    apply hgy
    rw [← hφ, h, Record.wlpFaceMap_mergeIdx hF]

end FaceMap

end SymPlGH.Paper.Section14Record
