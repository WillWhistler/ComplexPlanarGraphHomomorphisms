module

public import SymPlGH.Paper.Section14RecordMoveM2Geometry
public import SymPlGH.Paper.Section14RecordMoveM2FacesOld
public import SymPlGH.Paper.Section14RecordMoveM2InvRun

/-!
# The faces of the record before the contraction (Lemma 14.8)

Every face of a record that describes an unmarked state is matched by a face of the state listed as a cycle of the
face walk (`M2Run.face_matched`), so every dart of it has the legs of its items as its entry, with the dart before it
in the walk (`M2Run.old_entry`); every dart of a white face of the state lies on a face of the record
(`M2Run.white_mem_face`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Source SymPlGH.Decision.Even.Open
open SymPlGH.Paper.Section14OpenUnmarked

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {Dt : Type} [Fintype Dt] [DecidableEq Dt]
  {r : Record} {nm : Naming} {d : ℕ} {st : OState Dt}

/-- **Every face of the record is matched by a face of the state listed as a cycle of the walk.** -/
theorem M2Run.face_matched (hu : UInv Kt letters decs PM st) (R : M2Run Kt K letters decs PM r nm d st)
    {f : List ℕ × List (List RItem) × ℕ} (hf : f ∈ r.faces) :
    ∃ (ds : List Dt) (Rm : List ℕ → ℂ) (rd : List SymPlGH.Decision.Even.Open.Item),
      FaceMatch K r nm R.e st.frame.dc.entry st.ltr f ds Rm rd ∧ IsCycleList (facePerm st.S) ds ∧
        (ds ∈ st.whites.map (·.ds) ∨ ds ∈ facePieces st.pieces) := by
  obtain ⟨outer, inner, hfs, ⟨ds₀, hp, hm₀⟩, ws, hws, hF⟩ := R.hFaces
  rw [hfs] at hf
  rcases List.mem_cons.mp hf with rfl | hf
  · have hds : ds₀ ∈ facePieces st.pieces := by rw [hp]; exact List.mem_singleton_self _
    exact ⟨ds₀, _, _, hm₀, (hu.records.outerCycle ds₀ hds).1, Or.inr hds⟩
  · obtain ⟨w, hw, hmw⟩ := forall₂_exists_of_mem_left hF f hf
    have hw' : w.ds ∈ st.whites.map (·.ds) := List.mem_map_of_mem (hws.mem_iff.mp hw)
    exact ⟨w.ds, _, _, hmw, (hu.records.whiteCycle w.ds hw').1, Or.inl hw'⟩
where
  forall₂_exists_of_mem_left {α β : Type} {P : α → β → Prop} : ∀ {l : List α} {l' : List β},
      List.Forall₂ P l l' → ∀ a ∈ l, ∃ b ∈ l', P a b
    | [], [], .nil, _, ha => absurd ha List.not_mem_nil
    | _ :: _, _ :: _, .cons h t, a, ha => by
      rcases List.mem_cons.mp ha with rfl | ha
      · exact ⟨_, List.mem_cons_self, h⟩
      · obtain ⟨b, hb, h'⟩ := forall₂_exists_of_mem_left t a ha
        exact ⟨b, List.mem_cons_of_mem _ hb, h'⟩

/-- **The entries of the faces of the record before the contraction**: each dart of a face, with the dart before it
in the walk, reads the legs of its items. -/
theorem M2Run.old_entry (hu : UInv Kt letters decs PM st) (hI : RunInvCore K r)
    (R : M2Run Kt K letters decs PM r nm d st) {f : List ℕ × List (List RItem) × ℕ} (hf : f ∈ r.faces) {w : Dt}
    (hw : (R.e w).val ∈ f.1) :
    st.deco.entry w ((facePerm st.S)⁻¹ w) =
      (readingLegs r.program nm (faceItems f (R.e w).val)).map Sum.inl := by
  obtain ⟨ds, Rm, rd, hm, hc, -⟩ := R.face_matched hu hf
  obtain ⟨hN, hlt, hlen⟩ := hI.facesNodup
  exact faceMatch_entry R.e hm hc ((List.nodup_flatMap.mp hN).1 f hf) (hlt f hf) (hlen f hf) hw

/-- **Every dart of a white face of the state lies on a face of the record.** -/
theorem M2Run.white_mem_face (hu : UInv Kt letters decs PM st) (R : M2Run Kt K letters decs PM r nm d st)
    {w : Dt} (hw : st.C.faceColour w = false) : ∃ f ∈ r.faces, (R.e w).val ∈ f.1 := by
  have hcov := hu.records.face_cover w
  simp only [List.flatten_append, List.mem_append] at hcov
  obtain ⟨outer, inner, hfs, ⟨ds₀, hp, hm₀⟩, ws, hws, hF⟩ := R.hFaces
  have hdarts : ∀ {f : List ℕ × List (List RItem) × ℕ} {ds : List Dt} {Rm : List ℕ → ℂ}
      {rd : List SymPlGH.Decision.Even.Open.Item},
      FaceMatch K r nm R.e st.frame.dc.entry st.ltr f ds Rm rd → w ∈ ds → (R.e w).val ∈ f.1 := by
    intro f ds Rm rd hm hwd
    obtain ⟨-, j, t, hds, -⟩ := hm
    rw [hds, List.mem_rotate] at hwd
    exact (mem_dartsOf R.e).mp hwd
  rcases hcov with (hb | hwh) | ho
  · obtain ⟨L, hL, hwL⟩ := List.mem_flatten.mp hb
    have := (hu.records.blackCycle L hL).2 w hwL
    rw [hw] at this; cases this
  · obtain ⟨L, hL, hwL⟩ := List.mem_flatten.mp hwh
    obtain ⟨w', hw', rfl⟩ := List.mem_map.mp hL
    obtain ⟨f, hf, hmf⟩ := forall₂_exists_of_mem_right' hF w' (hws.mem_iff.mpr hw')
    exact ⟨f, by rw [hfs]; exact List.mem_cons_of_mem _ hf, hdarts hmf hwL⟩
  · obtain ⟨L, hL, hwL⟩ := List.mem_flatten.mp ho
    rw [hp] at hL
    simp only [facePieces, List.mem_singleton] at hL
    subst hL
    exact ⟨outer, by rw [hfs]; exact List.mem_cons_self, hdarts hm₀ hwL⟩
where
  forall₂_exists_of_mem_right' {α β : Type} {P : α → β → Prop} : ∀ {l : List α} {l' : List β},
      List.Forall₂ P l l' → ∀ b ∈ l', ∃ a ∈ l, P a b
    | [], [], .nil, _, hb => absurd hb List.not_mem_nil
    | _ :: _, _ :: _, .cons h t, b, hb => by
      rcases List.mem_cons.mp hb with rfl | hb
      · exact ⟨_, List.mem_cons_self, h⟩
      · obtain ⟨a, ha, h'⟩ := forall₂_exists_of_mem_right' t b hb
        exact ⟨a, List.mem_cons_of_mem _ ha, h'⟩

end SymPlGH.Paper.Section14Record
