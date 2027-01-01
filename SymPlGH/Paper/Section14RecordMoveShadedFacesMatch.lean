module

public import SymPlGH.Paper.Section14RecordMoveShadedFacesLink
public import SymPlGH.Paper.Section14RecordMoveShadedFacesContent
public import SymPlGH.Paper.Section14RecordMoveWBPieces

/-!
# The opposite faces of the shaded bigon on the record (proof of Lemma 14.23)

The white faces of the state are the inner faces of the record (`face_of_white`); the face holding a dart is the face
the record finds for it (`faceOf_getD`). Read through labellings (`labelled_of_faceMatch`), the map of an opposite face
of the black bigon is the content of the record's face at its reading.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Paper.Section14OpenUnmarked

/-- **The face that the record finds for a dart** is the face holding it, the darts of the faces being distinct. -/
theorem faceOf_getD {r : Record} (hnd : (r.faces.flatMap Prod.fst).Nodup) {f : List ℕ × List (List RItem) × ℕ}
    (hf : f ∈ r.faces) {i : ℕ} (hi : i ∈ f.1) : r.faces.getD (faceOf r i) ([], [], 0) = f ∧
      faceOf r i < r.faces.length := by
  obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hf
  have huniq : ∀ m (hm : m < r.faces.length), i ∈ (r.faces[m]).1 → m = n := by
    intro m hm him
    by_contra hne
    have hpw := (List.nodup_flatMap.mp hnd).2
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · exact (List.pairwise_iff_getElem.mp hpw m n hm hn h) him hi
    · exact (List.pairwise_iff_getElem.mp hpw n m hn hm h) hi him
  have hlt : faceOf r i < r.faces.length :=
    List.findIdx_lt_length_of_exists ⟨r.faces[n], List.getElem_mem _, by simp [hi]⟩
  have hp := List.findIdx_getElem (xs := r.faces) (p := fun f : List ℕ × List (List RItem) × ℕ => decide (i ∈ f.1))
    (w := hlt)
  simp only [decide_eq_true_eq] at hp
  have hfind : faceOf r i = n := huniq _ hlt hp
  refine ⟨?_, hlt⟩
  rw [hfind, List.getD_eq_getElem _ _ hn]

/-- **A white face of the state is an inner face of the record.** -/
theorem face_of_white {Kt : OpenKit} {K : RecordKit} {r : Record} {nm : Naming} {Dt : Type} [Fintype Dt]
    [DecidableEq Dt] {e : Dt ≃ Fin r.graph.count} {st : OState Dt} (hd : DenotesE Kt K r nm e st) {w : WRec Dt}
    (hw : w ∈ st.whites) : ∃ f ∈ r.faces, FaceMatch K r nm e st.frame.dc.entry st.ltr f w.ds w.R
      (st.frame.dc.reading w.ds) := by
  obtain ⟨outer, inner, hfaces, -, ws, hperm, hws⟩ := hd.2.1.2.2.2.2.2.2.2
  obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem (hperm.mem_iff.mpr hw)
  have hn' : n < inner.length := by rw [hws.length_eq]; exact hn
  refine ⟨inner[n], by rw [hfaces]; exact List.mem_cons_of_mem _ (List.getElem_mem _), ?_⟩
  exact (List.forall₂_iff_get.mp hws).2 n hn' hn

/-- A dart of a face of the state listed through the record has its number in the record's face. -/
theorem mem_face_of_dartsOf {Dt : Type} {m : ℕ} (e : Dt ≃ Fin m) {l : List ℕ} {x : Dt} (hx : x ∈ dartsOf e l) :
    (e x).val ∈ l := by
  obtain ⟨i, hi, hix⟩ := List.mem_filterMap.mp hx
  split at hix
  · rename_i h
    simp only [Option.some.injEq] at hix
    subst hix
    simpa using hi
  · cases hix

/-- **A map matched with a content reads it at every valid labelling.** -/
theorem labelled_of_faceMatch {K : RecordKit} {r : Record} {nm : Naming} {Dt : Type} {m : ℕ} {e : Dt ≃ Fin m}
    {entry : Dt → Dt → List SymPlGH.Decision.Even.Open.Item} {ltr : ℕ → Letter} {f : List ℕ × List (List RItem) × ℕ}
    {ds : List Dt} {R : List ℕ → ℂ} {reading : List SymPlGH.Decision.Even.Open.Item}
    (h : FaceMatch K r nm e entry ltr f ds R reading) (ℓ : ℕ → ℕ)
    (hv : Valid K.A.dim ((readingLegs r.program nm (Record.faceReading f)).map ltr)
      ((readingLegs r.program nm (Record.faceReading f)).map ℓ)) :
    R ((itemLegs reading).map ℓ) = contentMap K r f.2.2 ((readingLegs r.program nm (Record.faceReading f)).map ℓ) := by
  obtain ⟨-, j, t, -, hrd, hR⟩ := h
  rw [hrd, ← List.map_rotate, itemLegs, List.filterMap_map]
  have e : (List.filterMap (Sum.getLeft? ∘ (Sum.inl : ℕ → ℕ ⊕ ℕ))
      ((readingLegs r.program nm (Record.faceReading f)).rotate t)) =
      (readingLegs r.program nm (Record.faceReading f)).rotate t := by
    simp [Function.comp_def]
  rw [e, List.map_rotate]
  exact hR _ hv

end SymPlGH.Paper.Section14Record
