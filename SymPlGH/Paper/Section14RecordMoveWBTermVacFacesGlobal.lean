module

public import SymPlGH.Paper.Section14RecordMoveWBTermVacFacesLocsState

/-!
# The unshaded bigon on records: the faces of a described state, dart by dart (Theorem 14.10)

When a record describes a state with the unmarked invariant, each face of the record is matched by a face of the
state whose darts form a cycle of the face walk (`vac_faces_state`), every white dart lies in a face of the record
(`vac_white_dart_face`), and at every dart of a face the entry of the state is the list of legs of the record's
entry (`vac_entries_state`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item
open SymPlGH.Paper.Section14OpenUnmarked

theorem vac_forall₂_partner_right {α β : Type} {P : α → β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ P l₁ l₂ → ∀ {a : α}, a ∈ l₁ → ∃ b ∈ l₂, P a b
  | _, _, .nil, _, h => by simp at h
  | _, _, .cons hab rest, a, h => by
      rcases List.mem_cons.mp h with rfl | h'
      · exact ⟨_, List.mem_cons_self, hab⟩
      · obtain ⟨b, hb, p⟩ := vac_forall₂_partner_right rest h'
        exact ⟨b, List.mem_cons_of_mem _ hb, p⟩

theorem vac_mem_dartsOf {Dt : Type} {m : ℕ} (e : Dt ≃ Fin m) {l : List ℕ} {w : Dt} :
    w ∈ dartsOf e l ↔ (e w).val ∈ l := by
  unfold dartsOf
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨i, hi, h⟩
    split at h
    · cases h; simpa using hi
    · cases h
  · intro h
    exact ⟨(e w).val, h, by simp⟩

section Faces

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {r : Record} {nm : Naming} {Dt : Type} [Fintype Dt]
  [DecidableEq Dt] {e : Dt ≃ Fin r.graph.count} {t : OState Dt}

/-- **Every face of the record is matched by a face of the state** whose darts form a cycle of the face walk. -/
theorem vac_faces_state (hu : UInv Kt letters decs PM t) (hD : DenotesE Kt K r nm e t) :
    ∀ f ∈ r.faces, ∃ (ds : List Dt) (R : List ℕ → ℂ) (rd : List SymPlGH.Decision.Even.Open.Item),
      FaceMatch K r nm e t.deco.entry t.ltr f ds R rd ∧ IsCycleList (facePerm t.S) (dartsOf e f.1) ∧
        ∀ w, w ∈ ds ↔ w ∈ dartsOf e f.1 := by
  obtain ⟨outer, inner, hfaces, ⟨ds₀, hp, hmo⟩, ws, hws, hF⟩ := hD.2.1.2.2.2.2.2.2.2
  intro f hf
  rw [hfaces] at hf
  rcases List.mem_cons.mp hf with rfl | hf
  · obtain ⟨j, -, hds, -⟩ := hmo.2
    have hcyc : IsCycleList (facePerm t.S) ds₀ :=
      (hu.records.outerCycle ds₀ (by rw [hp]; simp [facePieces])).1
    rw [hds] at hcyc
    exact ⟨ds₀, t.outerMap, t.frame.outerReading, hmo, hcyc.of_rotate, fun w => by rw [hds, List.mem_rotate]⟩
  · obtain ⟨w, hw, hm⟩ := vac_forall₂_partner_right hF hf
    obtain ⟨j, -, hds, -⟩ := hm.2
    have hcyc : IsCycleList (facePerm t.S) w.ds :=
      (hu.records.whiteCycle w.ds (List.mem_map_of_mem (hws.subset hw))).1
    rw [hds] at hcyc
    exact ⟨w.ds, w.R, _, hm, hcyc.of_rotate, fun x => by rw [hds, List.mem_rotate]⟩

/-- **Every white dart lies in a face of the record.** -/
theorem vac_white_dart_face (hu : UInv Kt letters decs PM t) (hD : DenotesE Kt K r nm e t) {w : Dt}
    (hw : t.C.faceColour w = false) : ∃ f ∈ r.faces, (e w).val ∈ f.1 := by
  obtain ⟨outer, inner, hfaces, ⟨ds₀, hp, hmo⟩, ws, hws, hF⟩ := hD.2.1.2.2.2.2.2.2.2
  have hc := hu.records.face_cover w
  simp only [List.flatten_append, List.mem_append, List.mem_flatten] at hc
  rcases hc with (⟨L, hL, hwL⟩ | ⟨L, hL, hwL⟩) | ⟨L, hL, hwL⟩
  · rw [(hu.records.blackCycle L hL).2 w hwL] at hw
    exact absurd hw (by decide)
  · obtain ⟨w', hw', rfl⟩ := List.mem_map.mp hL
    obtain ⟨f, hf, hm⟩ := forall₂_partner_left hF (hws.symm.subset hw')
    obtain ⟨j, -, hds, -⟩ := hm.2
    rw [hds, List.mem_rotate, vac_mem_dartsOf] at hwL
    exact ⟨f, by rw [hfaces]; exact List.mem_cons_of_mem _ hf, hwL⟩
  · rw [hp] at hL
    simp only [facePieces, List.mem_singleton] at hL
    subst hL
    obtain ⟨j, -, hds, -⟩ := hmo.2
    rw [hds, List.mem_rotate, vac_mem_dartsOf] at hwL
    exact ⟨outer, by rw [hfaces]; exact List.mem_cons_self, hwL⟩

/-- **At every dart of a face the entry of the state is the list of legs of the record's entry.** -/
theorem vac_entries_state (hu : UInv Kt letters decs PM t) (hD : DenotesE Kt K r nm e t)
    (hnd : (r.faces.flatMap Prod.fst).Nodup) (hlt : ∀ f ∈ r.faces, ∀ i ∈ f.1, i < r.graph.count) :
    ∀ w, (∃ f ∈ r.faces, (e w).val ∈ f.1) → t.deco.entry w ((facePerm t.S)⁻¹ w) =
      (readingLegs r.program nm (r.vacEntryOf (e w).val)).map Sum.inl := by
  rintro w ⟨f, hf, hwf⟩
  obtain ⟨ds, R, rd, hm, hcyc, -⟩ := vac_faces_state hu hD f hf
  exact vac_entry_at hnd hf (hlt f hf) hcyc hm.1 (vac_mem_dartsOf e |>.mpr hwf)

end Faces

section Entries

variable {K : RecordKit} {letters : List ℕ} {r : Record}

/-- **The stretch on the edge of a dart starts its entry.** -/
theorem vac_stretch_prefix (hs : StageInv K letters r) {j : ℕ} (hK : ∃ f ∈ r.faces, j ∈ f.1) :
    r.stretchItems (r.graph.R j) <+: r.vacEntryOf j := by
  obtain ⟨f, hf, hkf⟩ := hK
  obtain ⟨i, hi, hjk⟩ := List.getElem_of_mem hkf
  have hl := hs.facesNodup.2.2 f hf
  have hmem : (f.1[i], f.2.1[i]'(by omega)) ∈ f.1.zip f.2.1 := by
    rw [List.mem_iff_getElem]
    exact ⟨i, by simp; omega, by simp⟩
  have := hs.entriesStart f hf _ hmem
  rw [vacEntryOf_eq hs.facesNodup.1 hf hkf, ← hjk, ((List.nodup_flatMap.mp hs.facesNodup.1).1 f hf).idxOf_getElem i hi,
    List.getD_eq_getElem _ _ (by omega)]
  exact this

/-- **The items of an entry are old.** -/
theorem vac_entry_old (hs : StageInv K letters r) (j : ℕ) : ∀ it ∈ r.vacEntryOf j, VacOld r it := by
  intro it hit
  have hall : it ∈ r.allItems := by
    unfold Record.vacEntryOf at hit
    cases hfind : r.faces.find? (fun f => decide (j ∈ f.1)) with
    | none => rw [hfind] at hit; simp at hit
    | some g =>
      rw [hfind] at hit
      exact mem_allItems_of_entry (List.mem_of_find?_eq_some hfind) (by simpa using hit)
  obtain ⟨u, hu, hitu⟩ := List.mem_flatMap.mp (hs.itemsOfTrees it hall)
  exact ⟨fun hk => by
    have := Record.key_lt_vacFreshKey (r := r) (List.mem_flatMap.mpr ⟨u, hu, RTree.vac_ritems_key_mem u it hitu⟩)
    omega, RTree.vac_ritems_node_lt u (hs.treesBelow u hu) it hitu⟩

/-- **Without a crossing above the leaf, the entries are where `VacLocN` puts them.** -/
theorem vac_locN_all {nm : Naming} {Dt : Type} [Fintype Dt] [DecidableEq Dt] {e : Dt ≃ Fin r.graph.count}
    {t : OState Dt} {kb : Dt} (hs : StageInv K letters r)
    (hfr : t.deco.fringeLegs (t.S.right kb) = readingLegs r.program nm (r.stretchItems (e (t.S.right kb)).val))
    (hright : r.graph.R (e kb).val = (e (t.S.right kb)).val) :
    ∀ w : Dt, (∃ f ∈ r.faces, (e w).val ∈ f.1) →
      VacLocN r nm (r.stretchItems (r.graph.R (e kb).val)).length kb (t.deco.fringeLegs (t.S.right kb)) w
        (r.vacEntryOf (e w).val) := by
  intro w hw
  refine ⟨vac_entry_old hs _, fun hwk => ?_⟩
  subst hwk
  obtain ⟨Z, hZ⟩ := vac_stretch_prefix hs hw
  rw [← hZ, List.take_left, hfr, hright]

end Entries

end SymPlGH.Paper.Section14Record
