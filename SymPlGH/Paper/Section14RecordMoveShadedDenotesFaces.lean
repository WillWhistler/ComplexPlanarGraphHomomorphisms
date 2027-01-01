module

public import SymPlGH.Paper.Section14RecordMoveShadedDenotesShape
public import SymPlGH.Paper.Section14RecordMoveShadedFacesParts

/-!
# The two faces across a shaded bigon in the record (Lemma 14.9(a), proof of Lemma 14.23)

In a record that describes an unmarked open state every unshaded dart lies in a face of the record
(`white_mem_face`), and two darts of one face of the record lie on one face of the state (`sameCycle_of_face`). So
the two faces across a shaded bigon where the move applies are faces of the record (`Record.sbF₁_mem`,
`Record.sbF₂_mem`), at different places, with different contents (`Record.sb_faces_ne`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Source.Permutation
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Paper.Section14OpenUnmarked

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {Dt : Type} [Fintype Dt] [DecidableEq Dt]

/-- **The faces of the state that the faces of the record are**: each face of the record has its darts listed, from
some dart, by a face cycle of the state. -/
theorem face_cycle_of_denotes {r : Record} {nm : Naming} {e : Dt ≃ Fin r.graph.count} {st : OState Dt}
    (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st) {f : List ℕ × List (List RItem) × ℕ}
    (hf : f ∈ r.faces) : ∃ L : List Dt, IsCycleList (facePerm st.S) L ∧ ∀ z, z ∈ L ↔ (e z).val ∈ f.1 := by
  obtain ⟨-, ⟨-, -, -, -, -, -, -, outer, inner, hfaces, ⟨ds₀, hp, hom⟩, ws, hws, hF⟩, -⟩ := hd
  rw [hfaces] at hf
  rcases List.mem_cons.mp hf with rfl | hf
  · obtain ⟨-, j, t, hds, -⟩ := hom
    refine ⟨ds₀, (hu.records.outerCycle ds₀ (by rw [hp]; exact List.mem_singleton_self _)).1, fun z => ?_⟩
    rw [hds, List.mem_rotate, sb_mem_dartsOf]
  · obtain ⟨w, hw, hR⟩ := exists_forall₂_left_of_mem hF.flip f hf |>.imp fun w h => h
    obtain ⟨-, j, t, hds, -⟩ := hR
    refine ⟨w.ds, (hu.records.whiteCycle w.ds (List.mem_map.mpr ⟨w, hws.mem_iff.mp hw, rfl⟩)).1, fun z => ?_⟩
    rw [hds, List.mem_rotate, sb_mem_dartsOf]

/-- **Every unshaded dart lies in a face of the record.** -/
theorem white_mem_face {r : Record} {nm : Naming} {e : Dt ≃ Fin r.graph.count} {st : OState Dt}
    (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st) {z : Dt} (hz : st.C.faceColour z = false) :
    ∃ f ∈ r.faces, (e z).val ∈ f.1 := by
  obtain ⟨-, ⟨-, -, -, -, -, -, -, outer, inner, hfaces, ⟨ds₀, hp, hom⟩, ws, hws, hF⟩, -⟩ := hd
  have hc := hu.records.face_cover z
  simp only [List.flatten_append, List.mem_append] at hc
  rcases hc with (h | h) | h
  · obtain ⟨L, hL, hzL⟩ := List.mem_flatten.mp h
    rw [(hu.records.blackCycle L hL).2 z hzL] at hz; exact absurd hz (by decide)
  · obtain ⟨L, hL, hzL⟩ := List.mem_flatten.mp h
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hL
    obtain ⟨f, hf, hR⟩ := exists_forall₂_left_of_mem hF w (hws.mem_iff.mpr hw)
    obtain ⟨-, j, t, hds, -⟩ := hR
    refine ⟨f, by rw [hfaces]; exact List.mem_cons_of_mem _ hf, ?_⟩
    rw [hds, List.mem_rotate, sb_mem_dartsOf] at hzL
    exact hzL
  · obtain ⟨L, hL, hzL⟩ := List.mem_flatten.mp h
    rw [hp] at hL
    simp only [facePieces, List.mem_singleton] at hL
    subst hL
    obtain ⟨-, j, t, hds, -⟩ := hom
    refine ⟨outer, by rw [hfaces]; exact List.mem_cons_self, ?_⟩
    rw [hds, List.mem_rotate, sb_mem_dartsOf] at hzL
    exact hzL

theorem faceOf_mem {r : Record} {i : ℕ} (h : ∃ f ∈ r.faces, i ∈ f.1) :
    r.faces.getD (Section14Record.faceOf r i) ([], [], 0) ∈ r.faces ∧ i ∈ (r.faces.getD (Section14Record.faceOf r i) ([], [], 0)).1 := by
  have hlt : Section14Record.faceOf r i < r.faces.length := by
    unfold faceOf
    obtain ⟨f, hf, hi⟩ := h
    exact List.findIdx_lt_length_of_exists ⟨f, hf, by simpa using hi⟩
  have hget : r.faces.getD (Section14Record.faceOf r i) ([], [], 0) = r.faces[Section14Record.faceOf r i] := by
    rw [List.getD_eq_getElem _ _ hlt]
  rw [hget]
  refine ⟨List.getElem_mem hlt, ?_⟩
  have hlt' : List.findIdx (fun f : List ℕ × List (List RItem) × ℕ => decide (i ∈ f.1)) r.faces < r.faces.length := hlt
  have := List.findIdx_getElem (w := hlt') (p := fun f : List ℕ × List (List RItem) × ℕ => decide (i ∈ f.1))
  simp only [decide_eq_true_eq] at this
  exact this

theorem faceOf_lt {r : Record} {i : ℕ} (h : ∃ f ∈ r.faces, i ∈ f.1) : Section14Record.faceOf r i < r.faces.length := by
  unfold faceOf
  obtain ⟨f, hf, hi⟩ := h
  exact List.findIdx_lt_length_of_exists ⟨f, hf, by simpa using hi⟩

/-- **The two faces across a shaded bigon where the move applies**: faces of the record holding `Q_y` and `P_x`, at
different places, with different contents. -/
theorem Record.sb_faces_spec {r : Record} {nm : Naming} {e : Dt ≃ Fin r.graph.count} {st : OState Dt}
    (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st) (hrun : RunInv K r) {d : ℕ}
    (ha : Applies r .shadedBigon d) :
    r.sbF₁ d ∈ r.faces ∧ r.sbF₂ d ∈ r.faces ∧ r.graph.sbQ d ∈ (r.sbF₁ d).1 ∧ r.graph.sbP d ∈ (r.sbF₂ d).1 ∧
      Section14Record.faceOf r (r.graph.sbQ d) ≠ Section14Record.faceOf r (r.graph.sbP d) ∧ (r.sbF₁ d).2.2 ≠ (r.sbF₂ d).2.2 := by
  obtain ⟨y₁, hbig, hcol, -, he₁⟩ := bbAt_of_applies hd hu ha
  have hd' := hd
  obtain ⟨-, ⟨hL, hR, -, hC, -, -, -, -⟩, -⟩ := hd'
  have hF : ∀ z, (e (facePerm st.S z)).val = r.graph.F (e z) := sb_enum_face hL hR
  set y₂ := facePerm st.S y₁
  have he₂ : (e y₂).val = r.graph.sbE₂ d := by rw [hF, he₁]; rfl
  have heQ : (e (st.S.right y₁)).val = r.graph.sbQ d := by rw [hR, he₁]; rfl
  have heP : (e (st.S.right y₂)).val = r.graph.sbP d := by rw [hR, he₂]; rfl
  have hwQ : st.C.faceColour (st.S.right y₁) = false := by rw [st.C.colourAcrossEdge, hcol]; rfl
  have hwP : st.C.faceColour (st.S.right y₂) = false := by
    rw [st.C.colourAcrossEdge, show y₂ = facePerm st.S y₁ from rfl, st.C.colourAtFace, hcol]; rfl
  have mQ := white_mem_face hd hu hwQ
  have mP := white_mem_face hd hu hwP
  rw [heQ] at mQ
  rw [heP] at mP
  obtain ⟨h₁, hQ⟩ := faceOf_mem mQ
  obtain ⟨h₂, hP⟩ := faceOf_mem mP
  have hne : Section14Record.faceOf r (r.graph.sbQ d) ≠ Section14Record.faceOf r (r.graph.sbP d) := by
    intro he
    have hP' : r.graph.sbP d ∈ (r.sbF₁ d).1 := by
      show r.graph.sbP d ∈ (r.faces.getD (Section14Record.faceOf r (r.graph.sbQ d)) ([], [], 0)).1
      rw [he]; exact hP
    obtain ⟨L, hL', hmem⟩ := face_cycle_of_denotes hd hu h₁
    apply hbig.2.2
    exact hL'.sameCycle_of_mem ((hmem _).mpr (by rw [heQ]; exact hQ)) ((hmem _).mpr (by rw [heP]; exact hP'))
  refine ⟨h₁, h₂, hQ, hP, hne, fun hc => hne ?_⟩
  have l₁ := faceOf_lt mQ
  have l₂ := faceOf_lt mP
  have hnd := hrun.contentsFree.1
  have g₁ : (r.sbF₁ d).2.2 = (r.faces.map fun f => f.2.2)[Section14Record.faceOf r (r.graph.sbQ d)]'(by simpa using l₁) := by
    simp [Record.sbF₁, List.getElem?_eq_getElem l₁]
  have g₂ : (r.sbF₂ d).2.2 = (r.faces.map fun f => f.2.2)[Section14Record.faceOf r (r.graph.sbP d)]'(by simpa using l₂) := by
    simp [Record.sbF₂, List.getElem?_eq_getElem l₂]
  rw [g₁, g₂] at hc
  exact (List.Nodup.getElem_inj_iff hnd).mp hc

end SymPlGH.Paper.Section14Record
