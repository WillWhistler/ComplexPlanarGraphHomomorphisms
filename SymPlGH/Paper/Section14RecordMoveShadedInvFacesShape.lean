module

public import SymPlGH.Paper.Section14RecordMoveShadedInvFaces
public import SymPlGH.Paper.Section14RecordMoveShadedDenotesFaces

/-!
# The two faces across a shaded bigon, read on the state (Lemma 14.9(a), proof of Lemma 14.23)

In a record that describes an unmarked open state the faces of the record are unshaded faces of the state
(`face_white_of_denotes`). At a shaded bigon where the move applies, the two darts of the bigon are shaded, so no
face of the record holds them; the face of `Q_y` holds the dart after `Q_y`, which is the dart after the bigon's dart
at `x` and lies on the other shore, so it has two darts at least; and likewise the face of `P_x`
(`sbFaceShape_of_denotes`).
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

/-- **The faces of the record are unshaded faces of the state**: each face of the record has its darts listed, from
some dart, by a face cycle of the state of unshaded darts. -/
theorem face_white_of_denotes {r : Record} {nm : Naming} {e : Dt ≃ Fin r.graph.count} {st : OState Dt}
    (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st) {f : List ℕ × List (List RItem) × ℕ}
    (hf : f ∈ r.faces) : ∃ L : List Dt, IsCycleList (SymPlGH.Decision.Even.Open.facePerm st.S) L ∧ (∀ z, z ∈ L ↔ (e z).val ∈ f.1) ∧
      ∀ z ∈ L, st.C.faceColour z = false := by
  obtain ⟨-, ⟨-, -, -, -, -, -, -, outer, inner, hfaces, ⟨ds₀, hp, hom⟩, ws, hws, hF⟩, -⟩ := hd
  rw [hfaces] at hf
  rcases List.mem_cons.mp hf with rfl | hf
  · obtain ⟨-, j, t, hds, -⟩ := hom
    have hc := hu.records.outerCycle ds₀ (by rw [hp]; exact List.mem_singleton_self _)
    refine ⟨ds₀, hc.1, fun z => ?_, hc.2⟩
    rw [hds, List.mem_rotate, sb_mem_dartsOf]
  · obtain ⟨w, hw, hR⟩ := exists_forall₂_left_of_mem hF.flip f hf |>.imp fun w h => h
    obtain ⟨-, j, t, hds, -⟩ := hR
    have hc := hu.records.whiteCycle w.ds (List.mem_map.mpr ⟨w, hws.mem_iff.mp hw, rfl⟩)
    refine ⟨w.ds, hc.1, fun z => ?_, hc.2⟩
    rw [hds, List.mem_rotate, sb_mem_dartsOf]

theorem two_le_length_of_ne {α : Type} {l : List α} {a b : α} (ha : a ∈ l) (hb : b ∈ l) (hab : a ≠ b) :
    2 ≤ l.length := by
  match l, ha, hb with
  | [], ha, _ => cases ha
  | [c], ha, hb =>
    rw [List.mem_singleton] at ha hb
    exact absurd (ha.trans hb.symm) hab
  | _ :: _ :: _, _, _ => simp

/-- **The two faces across a shaded bigon where the move applies** (`SBFaceShape`). -/
theorem sbFaceShape_of_denotes {r : Record} {nm : Naming} {e : Dt ≃ Fin r.graph.count} {st : OState Dt}
    (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st) (hrun : RunInv K r) {d : ℕ}
    (ha : Applies r .shadedBigon d) : SBFaceShape r d := by
  obtain ⟨hF1, hF2, hQ, hP, hne, -⟩ := Record.sb_faces_spec hd hu hrun ha
  obtain ⟨y₁, hbig, hcol, -, he₁⟩ := bbAt_of_applies hd hu ha
  have hd' := hd
  obtain ⟨-, ⟨hL, hR, -, -, -, -, -, -⟩, -⟩ := hd'
  have hF : ∀ z, (e (SymPlGH.Decision.Even.Open.facePerm st.S z)).val = r.graph.F (e z) := sb_enum_face hL hR
  set y₂ := SymPlGH.Decision.Even.Open.facePerm st.S y₁ with hy₂
  have he₂ : (e y₂).val = r.graph.sbE₂ d := by rw [hy₂, hF, he₁]; rfl
  have hcol₂ : st.C.faceColour y₂ = true := by
    rw [hy₂, show SymPlGH.Decision.Even.Open.facePerm st.S y₁ = (st.S.left * st.S.right) y₁ from rfl, st.C.colourAtFace]; exact hcol
  have hFF : r.graph.F (r.graph.F d) = d := ha.2.1
  have hdd : ∀ x, x = d ∨ x = r.graph.F d → x = (e y₁).val ∨ x = (e y₂).val := by
    rw [he₂, he₁]
    unfold DartCode.sbE₂ DartCode.sbE₁
    intro x hx
    by_cases hs : r.graph.shore.getD d false = true
    · simp only [hs, ↓reduceIte, hFF]; tauto
    · simp only [hs, Bool.false_eq_true, ↓reduceIte]; tauto
  have hinj : ∀ a b : Dt, (e a).val = (e b).val → a = b := fun a b h => e.injective (Fin.ext h)
  have hshore : ∀ y : Dt, st.S.left y ≠ st.S.right y := by
    intro y h
    have h1 := st.C.shoreAtVertex y
    have h2 := st.C.shoreAcrossEdge y
    rw [h] at h1
    rw [h1] at h2
    cases hy : st.C.shore y <;> simp [hy] at h2
  have hlen : ∀ (f : List ℕ × List (List RItem) × ℕ) (y : Dt), f ∈ r.faces →
      (e (st.S.right y)).val ∈ f.1 → 2 ≤ f.1.length := by
    intro f y hf hy
    obtain ⟨L, hcyc, hmem, -⟩ := face_white_of_denotes hd hu hf
    have h1 : st.S.right y ∈ L := (hmem _).mpr hy
    have h2 : st.S.left y ∈ L := by
      have := hcyc.apply_mem h1
      rwa [show SymPlGH.Decision.Even.Open.facePerm st.S (st.S.right y) = st.S.left (st.S.right (st.S.right y)) from rfl,
        st.C.pairInvolutive y] at this
    refine two_le_length_of_ne ((hmem _).mp h1) ((hmem _).mp h2) fun h => hshore y ?_
    exact (hinj _ _ h).symm
  refine ⟨hFF, hQ, hP, faceOf_lt ⟨_, hF1, hQ⟩, faceOf_lt ⟨_, hF2, hP⟩, hne, fun f hf => ?_, ?_, ?_⟩
  · obtain ⟨L, -, hmem, hwhite⟩ := face_white_of_denotes hd hu hf
    have hout : ∀ x, x = d ∨ x = r.graph.F d → x ∉ f.1 := by
      intro x hx hxf
      rcases hdd x hx with h | h
      · have := hwhite y₁ ((hmem y₁).mpr (h ▸ hxf)); rw [hcol] at this; cases this
      · have := hwhite y₂ ((hmem y₂).mpr (h ▸ hxf)); rw [hcol₂] at this; cases this
    exact ⟨hout d (Or.inl rfl), hout _ (Or.inr rfl)⟩
  · refine hlen _ y₁ hF1 ?_
    rw [hR, he₁]; exact hQ
  · refine hlen _ y₂ hF2 ?_
    rw [hR, he₂]; exact hP

end SymPlGH.Paper.Section14Record
