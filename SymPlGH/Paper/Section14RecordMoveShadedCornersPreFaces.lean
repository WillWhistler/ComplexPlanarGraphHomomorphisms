module

public import SymPlGH.Paper.Section14RecordMoveShadedCornersPieces
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedPreCover

/-!
# The faces away from the bigon as runs of the trees before the normal forms (proof of Lemma 14.23)

Every entry of a face other than the two across the bigon, re-keyed for the move, is a concatenation of runs of the
contour of the trees before the normal forms, laid out with a corner leaf after each tree (`SbCorners.preFaces_pieces`,
`SbAt.preFaces_pieces`), whichever face across the bigon is the outer face.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Paper.Section14OpenUnmarked
open Record

section Pieces

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {r : Record} {nm : Naming} {D : Type} [Fintype D]
  [DecidableEq D] {e : D ≃ Fin r.graph.count} {st : OState D} {c : D}

/-- **The entries of the faces away from the bigon, re-keyed, are concatenations of runs of the contour of the trees
before the normal forms** (laid out with a corner leaf after each tree). -/
theorem SbCorners.preFaces_pieces (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st) (hI : RunInv K r)
    (hs : StageInv K letters r) {d : ℕ} {e₀ : D} {pl : BBPlan D} (C : SbCorners K r nm e st c e₀ pl)
    (he₀ : (e e₀).val = r.graph.sbE₁ d) (hS : SBShape r d) (hFS : SBFaceShape r d)
    (hdc : d < r.graph.count) (hFd : r.graph.F d < r.graph.count)
    (hRR : ∀ x < r.graph.count, r.graph.R x < r.graph.count ∧ r.graph.R (r.graph.R x) = x) :
    PiecesOK (treesState (r.sbPreTrees d) (r.sbS₀ d)).cits (r.sbPreFaces d) := by
  intro f' hf' its hits
  unfold Record.sbPreFaces at hf'
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hf'
  unfold Record.sbOtherIdx at hi
  simp only [List.mem_filter, List.mem_range, decide_eq_true_eq] at hi
  obtain ⟨hi, hi₁, hi₂⟩ := hi
  have hfi : r.faces.getD i ([], [], 0) = r.faces[i] := List.getD_eq_getElem _ _ hi
  rw [hfi] at hits
  obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hits
  set f := r.faces[i] with hfdef
  have hf : f ∈ r.faces := List.getElem_mem hi
  have hlen := hI.facesNodup.2.2 f hf
  obtain ⟨fds, R, reading, hm, hwhite⟩ := face_match_of_mem hd hu f hf
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hl
  have hQ : f.1[k]'(by omega) ≠ r.graph.sbQ d := fun e' => hi₁ (sb_face_idx_unique hI.facesNodup.1 ([], [], 0)
    hi hFS.i₁_lt (by rw [hfi, ← e']; exact List.getElem_mem _) hFS.q_mem)
  have hP : f.1[k]'(by omega) ≠ r.graph.sbP d := fun e' => hi₂ (sb_face_idx_unique hI.facesNodup.1 ([], [], 0)
    hi hFS.i₂_lt (by rw [hfi, ← e']; exact List.getElem_mem _) hFS.p_mem)
  have hO : ∀ a ∈ f.2.1[k], a ∈ sbO r d := by
    intro a ha
    unfold sbO
    refine List.mem_flatMap.mpr ⟨r.faces.getD i ([], [], 0), List.mem_map.mpr ⟨i, ?_, rfl⟩, ?_⟩
    · simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]; exact ⟨hi, hi₁, hi₂⟩
    · rw [hfi]; exact List.mem_flatten.mpr ⟨_, List.getElem_mem _, ha⟩
  have hn := sb_rr_nodup hI hS hFS hdc hFd hRR
  rw [List.map_map] at hn
  have apart : ∀ a ∈ f.2.1[k], ∀ b ∈ sbB r d, (r.sbRR d a).keySide ≠ (r.sbRR d b).keySide := fun a ha b hb =>
    map_nodup_apart (g := RItem.keySide ∘ r.sbRR d) hn (hO a ha) hb
  have hB₁ : ∀ b ∈ r.sbE₁' d, b ∈ sbB r d := fun b hb => List.mem_flatten.mpr ⟨_, by simp, hb⟩
  have hB₂ : ∀ b ∈ r.sbE₂' d, b ∈ sbB r d := fun b hb => List.mem_flatten.mpr ⟨_, by simp, hb⟩
  have hav : ∀ a ∈ f.2.1[k], r.sbRR d a ∉ (r.sbE₁' d).map (r.sbRR d) ∧
      r.sbRR d a ∉ (r.sbE₂' d).map (r.sbRR d) := by
    intro a ha
    refine ⟨fun hm => ?_, fun hm => ?_⟩
    · obtain ⟨b, hb, e'⟩ := List.mem_map.mp hm
      exact apart a ha b (hB₁ b hb) (by rw [e'])
    · obtain ⟨b, hb, e'⟩ := List.mem_map.mp hm
      exact apart a ha b (hB₂ b hb) (by rw [e'])
  exact C.entry_runs hd hu hI hs he₀ hS hFS hdc hFd hRR hf hm hwhite (by omega) hQ hP hav

end Pieces

namespace SbAt

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {r : Record} {d : ℕ} {nm : Naming} {D : Type} [Fintype D]
  [DecidableEq D] {e : D ≃ Fin r.graph.count} {st : OState D} {ds : List D} {c e₀ : D}

/-- **The entries of the faces away from the bigon, re-keyed, are concatenations of runs of the contour of the trees
before the normal forms**, at a record of the run where the shaded bigon applies. -/
theorem preFaces_pieces (h : SbAt Kt K letters decs PM r d nm e st ds c e₀) :
    PiecesOK (treesState (r.sbPreTrees d) (r.sbS₀ d)).cits (r.sbPreFaces d) := by
  obtain ⟨k, hv⟩ := h.valid
  exact (h.bigonCorners hv).preFaces_pieces h.den h.uinv h.run h.stage h.dart h.shape h.faceShape h.lt h.F_lt h.RR

end SbAt

end SymPlGH.Paper.Section14Record
