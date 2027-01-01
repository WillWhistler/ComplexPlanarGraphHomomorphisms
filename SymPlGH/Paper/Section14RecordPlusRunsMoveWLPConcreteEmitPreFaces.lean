module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWLPConcreteEmitTrack

/-!
# The faces of the record before the emission (Lemma 14.11, Lemma 14.40)

Away from the bigon and the face beyond the leg of `P_z`, the record `Record.wlpTrackPre` has the faces of the record
of the move; the face beyond has its old content, or, when its content is rotated, the rotated node
(`Record.wlpTrackPre_face_other`, `Record.wlpTrackPre_content_beyond`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

theorem rotWrap_getD_other {s : Record} {fi f : ℕ} (R : List RItem) (c'' : ℕ) (h : f ≠ fi) :
    (s.rotWrap fi R c'').faces.getD f ([], [], 0) = s.faces.getD f ([], [], 0) := by
  show (s.faces.set fi _).getD f _ = _
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_set_ne (Ne.symm h)]

theorem rotWrap_content_self {s : Record} {fi : ℕ} (R : List RItem) (c'' : ℕ) (h : fi < s.faces.length) :
    Record.faceContent (s.rotWrap fi R c'') fi = c'' := by
  unfold Record.faceContent
  show ((s.faces.set fi _).getD fi _).2.2 = _
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_set_self h]; rfl

section Pre

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen) (cT : ℕ → ℕ) (dT : Bool → ℕ → ℕ)

/-- **Away from the bigon and the face beyond, the record before the emission has the faces of the move.** -/
theorem Record.wlpTrackPre_face_other (r F : Record) (d : ℕ) {f : ℕ} (h1 : f ≠ r.wlpBigonIdx d)
    (h2 : f ≠ r.wlpBeyondIdx d) :
    (r.wlpTrackPre ops cT dT d F).faces.getD f ([], [], 0) = r.faces.getD f ([], [], 0) := by
  have hA : (r.wlpTrackAlign ops d F).faces.getD f ([], [], 0) = r.faces.getD f ([], [], 0) := by
    unfold Record.wlpTrackAlign
    split
    · rfl
    · exact rotWrap_getD_other (s := r.withPEOf F) _ _ h1
  unfold Record.wlpTrackPre
  split
  · exact hA
  · rw [rotWrap_getD_other _ _ h2, hA]

/-- **The content of the face beyond in the record before the emission**: the old content, or the rotated node. -/
theorem Record.wlpTrackPre_content_beyond (r F : Record) (d : ℕ) (h1 : r.wlpBeyondIdx d ≠ r.wlpBigonIdx d)
    (hlt : r.wlpBeyondIdx d < r.faces.length) :
    Record.faceContent (r.wlpTrackPre ops cT dT d F) (r.wlpBeyondIdx d) =
      if r.wlpPre d = [] then Record.faceContent r (r.wlpBeyondIdx d) else r.wlpPreNode ops cT dT d := by
  have hA : (r.wlpTrackAlign ops d F).faces.getD (r.wlpBeyondIdx d) ([], [], 0) =
      r.faces.getD (r.wlpBeyondIdx d) ([], [], 0) := by
    unfold Record.wlpTrackAlign
    split
    · rfl
    · exact rotWrap_getD_other (s := r.withPEOf F) _ _ h1
  obtain ⟨-, -, -, -, hlA⟩ := Record.wlpTrackAlign_basics ops r F d
  unfold Record.wlpTrackPre
  by_cases h : r.wlpPre d = []
  · rw [if_pos h, if_pos h]; unfold Record.faceContent; rw [hA]
  · rw [if_neg h, if_neg h]; exact rotWrap_content_self _ _ (by rw [hlA]; exact hlt)

end Pre

end SymPlGH.Paper.Section14Record
