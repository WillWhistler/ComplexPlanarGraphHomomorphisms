module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveM2SubdivFields
public import SymPlGH.Paper.Section14RecordPlusRunsMoveM2Relab
public import SymPlGH.Paper.Section14RecordMoveM2FacesWhole
public import SymPlGH.Paper.Section14RecordMoveM2FacesRec

/-!
# The readings of the faces after the subdivision of the contraction (Lemma 14.8)

The reading of a face after the subdivision (`m2Subdiv`) is that of its surviving darts, the last first, with their
new entries (`m2Subdiv_faceReading`), and the reading of a face after the re-rooting is the old one re-labelled
(`m2Relab_faceReading`). The new entries are the old ones but at `L b` and at `ra`; when `ra = L b` and its entry holds only the stretch of `a`,
it reads the moved interval and the near side and then the far side of `K₀` after it (`m2Entry_raLb_len`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

/-! ## The new entries -/

section Entry

variable (old : ℕ → List RItem) (Lb rc ra na nc : ℕ) (moved : List RItem) (K₀ Y : ℕ)

theorem m2Entry_raLb_len (hLb : ra = Lb) (hna : (old Lb).length = na) :
    m2Entry old Lb rc ra na nc moved K₀ Y ra =
      old Lb ++ moved ++ [⟨K₀, some false, Y⟩, ⟨K₀, some true, Y⟩] ++ (old rc).drop nc := by
  subst hLb
  have hle : na ≤ (old ra).length := le_of_eq hna.symm
  have hge : (old ra).length ≤ na := le_of_eq hna
  simp only [m2Entry, if_true]
  rw [List.append_assoc (old ra), List.take_append_of_le_length hle, List.drop_append_of_le_length hle,
    List.take_of_length_le hge, List.drop_of_length_le hge]
  simp

end Entry

/-! ## The readings -/

variable {r rs : Record} {d : ℕ}

theorem m2SubdivFace_reading (f : List ℕ × List (List RItem) × ℕ) :
    Record.faceReading (r.m2SubdivFace d f) =
      (f.1.filter (r.graph.m2Keep (r.m2z d))).reverse.flatMap (r.m2SubdivE d f) := by
  unfold Record.faceReading Record.m2SubdivFace
  simp only
  rw [← List.map_reverse, List.flatMap_def]

/-- **The reading of a face after the subdivision.** -/
theorem m2Subdiv_faceReading (hs : m2Subdiv r d = some rs) {g : ℕ} (hg : g < r.faces.length) :
    Record.faceReading (rs.faces.getD g ([], [], 0)) =
      ((r.faces[g]).1.filter (r.graph.m2Keep (r.m2z d))).reverse.flatMap (r.m2SubdivE d (r.faces[g])) := by
  rw [m2Subdiv_faces hs, List.getD_eq_getElem _ _ (by simpa using hg), List.getElem_map, m2SubdivFace_reading]

theorem m2Relab_faces_getD {g : ℕ} (hg : g < r.faces.length) :
    (r.m2Relab d).faces.getD g ([], [], 0) =
      ((r.faces[g]).1, (r.faces[g]).2.1.map (List.map (relabel r.keyBound ((r.m2Tx d).keys ++ (r.m2Tx' d).keys))),
        (r.faces[g]).2.2) := by
  unfold Record.m2Relab
  rw [List.getD_eq_getElem _ _ (by simpa using hg), List.getElem_map]

/-- **The reading of a face after the re-rooting**: the old one, dart by dart, re-labelled. -/
theorem m2Relab_faceReading {g : ℕ} (hg : g < r.faces.length) (hnd : (r.faces[g]).1.Nodup)
    (hlen : (r.faces[g]).2.1.length = (r.faces[g]).1.length) :
    Record.faceReading ((r.m2Relab d).faces.getD g ([], [], 0)) =
      (r.faces[g]).1.reverse.flatMap (r.m2Old d (r.faces[g])) := by
  rw [m2Relab_faces_getD hg]
  unfold Record.faceReading
  simp only
  rw [face_entries_eq _ hnd hlen]
  simp only [List.map_map]
  rw [← List.map_reverse, List.flatMap_def]
  rfl

theorem m2Relab_faces_length : (r.m2Relab d).faces.length = r.faces.length := by
  unfold Record.m2Relab; simp

theorem m2Relab_faceContent (g : ℕ) : Record.faceContent (r.m2Relab d) g = Record.faceContent r g := by
  unfold Record.faceContent Record.m2Relab
  by_cases hg : g < r.faces.length
  · rw [List.getD_eq_getElem _ _ (by simpa using hg), List.getElem_map, List.getD_eq_getElem _ _ hg]
  · rw [List.getD_eq_default _ _ (by simpa using hg), List.getD_eq_default _ _ (by omega)]

end SymPlGH.Paper.Section14Record
