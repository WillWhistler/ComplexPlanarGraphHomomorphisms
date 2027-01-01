module

public import SymPlGH.Paper.Section14RecordMoveWBClearCanonPassAt

/-!
# The place of the pass read off the state (proof of Theorem 14.10, `Clearing`)

For a record describing an unmarked state with the invariant (`DenotesE`, `UInv`) and a black corner `k` with
`R k ≠ L k`, the facts of the place of the pass at `e k` that only read the dart code and the faces: `e k` and
`L (e k)` are darts, `R` is an involution of the darts with `R (e k) ≠ L (e k)` and `R (L (e k)) ≠ e k`, the edges
`R (e k)` and `L (e k)` lie on shaded faces, and every dart of an unshaded face lies in a face of the record.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Paper.Section14OpenUnmarked

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {Dt : Type} [Fintype Dt] [DecidableEq Dt]

/-- The edge before a black corner lies on a shaded face. -/
theorem black_right_colour {st : OState Dt} {k : Dt} (hb : st.black k = true) :
    st.C.faceColour (st.S.right k) = true := by
  have h₁ := st.C.colourAtFace (st.S.right k)
  have h₂ : (st.S.left * st.S.right) (st.S.right k) = st.S.left k := by
    simp only [Equiv.Perm.mul_apply, st.C.pairInvolutive k]
  rw [h₂] at h₁
  rw [← h₁]; exact hb

/-- The dart of a black corner lies in an unshaded face. -/
theorem black_dart_white {st : OState Dt} {k : Dt} (hb : st.black k = true) : st.C.faceColour k = false := by
  have := st.C.colourAcrossEdge k
  rw [black_right_colour hb] at this
  cases h : st.C.faceColour k
  · rfl
  · rw [h] at this; exact absurd this (by decide)

section Spot

variable {r : Record} {nm : Naming} {e : Dt ≃ Fin r.graph.count} {st : OState Dt}
  (hD : DenotesE Kt K r nm e st)
include hD

theorem spot_L (x : Dt) : r.graph.L (e x).val = (e (st.S.left x)).val := (hD.2.1.1 x).symm

theorem spot_R (x : Dt) : r.graph.R (e x).val = (e (st.S.right x)).val := (hD.2.1.2.1 x).symm

theorem spot_shaded (x : Dt) : r.graph.shaded.getD (e x).val false = st.C.faceColour x :=
  (hD.2.1.2.2.2.1 x).symm

/-- `R` is an involution of the darts of the record. -/
theorem spot_R_inv : ∀ i < r.graph.count, r.graph.R i < r.graph.count ∧ r.graph.R (r.graph.R i) = i := by
  intro i hi
  have hxi : (e (e.symm ⟨i, hi⟩)).val = i := by simp
  rw [← hxi, spot_R hD, spot_R hD, st.C.pairInvolutive]
  exact ⟨(e _).isLt, rfl⟩

/-- **The facts of the place of the pass read off the dart code.** -/
theorem spot_code {k : Dt} (hb : st.black k = true) (hne : st.S.right k ≠ st.S.left k) :
    (e k).val < r.graph.count ∧ r.graph.L (e k).val < r.graph.count ∧
      (∀ i < r.graph.count, r.graph.R i < r.graph.count ∧ r.graph.R (r.graph.R i) = i) ∧
      r.graph.R (e k).val ≠ r.graph.L (e k).val ∧
      r.graph.shaded.getD (r.graph.R (e k).val) false = true ∧
      r.graph.shaded.getD (r.graph.L (e k).val) false = true ∧
      r.graph.R (r.graph.L (e k).val) ≠ (e k).val := by
  refine ⟨(e k).isLt, ?_, spot_R_inv hD, ?_, ?_, ?_, ?_⟩
  · rw [spot_L hD]; exact (e _).isLt
  · rw [spot_R hD, spot_L hD]
    intro h
    exact hne (e.injective (Fin.ext h))
  · rw [spot_R hD, spot_shaded hD]; exact black_right_colour hb
  · rw [spot_L hD, spot_shaded hD]; exact hb
  · rw [spot_L hD, spot_R hD]
    intro h
    have h' : st.S.right (st.S.left k) = k := e.injective (Fin.ext h)
    have h'' := congrArg st.S.right h'
    rw [st.C.pairInvolutive] at h''
    exact hne h''.symm

/-- **A dart of an unshaded face lies in a face of the record.** -/
theorem spot_face (hu : UInv Kt letters decs PM st) {x : Dt} (hx : st.C.faceColour x = false) :
    ∃ f ∈ r.faces, (e x).val ∈ f.1 := by
  obtain ⟨-, ⟨-, -, -, -, -, -, -, outer, inner, hfaces, ⟨ds₀, hp₀, hfo⟩, ws, hwp, hwf⟩, -⟩ := hD
  have hcov := hu.records.face_cover x
  rw [List.flatten_append, List.flatten_append, List.mem_append, List.mem_append] at hcov
  rcases hcov with (hb | hw) | ho
  · obtain ⟨L, hL, hxL⟩ := List.mem_flatten.mp hb
    have := (hu.records.blackCycle L hL).2 x hxL
    rw [hx] at this; exact absurd this (by decide)
  · obtain ⟨L, hL, hxL⟩ := List.mem_flatten.mp hw
    obtain ⟨w, hw', rfl⟩ := List.mem_map.mp hL
    have hw'' : w ∈ ws := hwp.symm.subset hw'
    obtain ⟨f, hf, hfw⟩ : ∃ f ∈ inner, FaceMatch K r nm e st.frame.dc.entry st.ltr f w.ds w.R
        (st.frame.dc.reading w.ds) := by
      clear hwp hfo hp₀ hfaces
      induction hwf with
      | nil => exact absurd hw'' List.not_mem_nil
      | @cons f w₀ fs ws₀ h₁ _ ih =>
          rcases List.mem_cons.mp hw'' with rfl | h
          · exact ⟨f, List.mem_cons_self, h₁⟩
          · obtain ⟨g, hg, hgw⟩ := ih h
            exact ⟨g, List.mem_cons_of_mem _ hg, hgw⟩
    obtain ⟨-, j, -, hj, -⟩ := hfw
    refine ⟨f, by rw [hfaces]; exact List.mem_cons_of_mem _ hf, ?_⟩
    rw [hj, List.mem_rotate, mem_dartsOf] at hxL
    exact hxL
  · obtain ⟨L, hL, hxL⟩ := List.mem_flatten.mp ho
    rw [hp₀] at hL
    simp only [facePieces, List.mem_singleton] at hL
    subst hL
    obtain ⟨-, j, -, hj, -⟩ := hfo
    refine ⟨outer, by rw [hfaces]; exact List.mem_cons_self, ?_⟩
    rw [hj, List.mem_rotate, mem_dartsOf] at hxL
    exact hxL

/-- **The string of the moved stretch, read on the state.** -/
theorem spot_word_eq (hS : StageInv K letters r) {k : Dt}
    (hfr : ∀ f ∈ st.fringes (st.S.left k), f.2.WF (Kt.strand f.1) letters ∧
      f.2.word (Kt.strand f.1) = st.legWord f.2.legs) :
    intervalWord Kt (st.fringes (st.S.left k)) = piecesWord r.program (intervalPieces (r.passFz (e k).val)) := by
  rw [piecesWord_flatMap]
  have hmem : ∀ g ∈ r.passFz (e k).val, g.2 ∈ r.rtrees := fun g hg => stretchOf_trees _ g hg
  have hfit : ∀ f ∈ r.passFz (e k).val, f.2.ReadoutsFit r.program := fun f hf =>
    hS.fit _ (stretchOf_trees _ f hf)
  have hro := hD.2.2.2.1
  have h : List.Forall₂ (fun (f : Bool × CTree) (g : Bool × RTree) => f.1 = g.1 ∧
      CTree.Matches Kt f.1 f.2 (g.2.toCTree r.program nm)) (st.fringes (st.S.left k)) (r.passFz (e k).val) := by
    have h := hD.2.1.2.2.2.2.2.2.1 (st.S.left k)
    unfold Record.passFz Record.stretchOf
    rw [spot_L hD]
    exact h
  unfold intervalWord
  revert hmem hfr hfit
  generalize st.fringes (st.S.left k) = fs at h ⊢
  generalize r.passFz (e k).val = gs at h ⊢
  intro hfr hmem hfit
  induction h with
  | nil => rfl
  | @cons f g fs gs hfg _ ih =>
    simp only [List.flatMap_cons]
    rw [ih (fun f' hf' => hfr f' (List.mem_cons_of_mem _ hf')) (fun g' hg' => hmem g' (List.mem_cons_of_mem _ hg'))
      (fun g' hg' => hfit g' (List.mem_cons_of_mem _ hg'))]
    congr 1
    exact tree_word_pieces hfg.2 (hfr f List.mem_cons_self).1 (hfr f List.mem_cons_self).2
      (hfit g List.mem_cons_self) (hro _ (hmem g List.mem_cons_self))

/-- **The moved stretch has a piece** when the interval word of the state is not empty. -/
theorem spot_pieces_ne (hS : StageInv K letters r) {k : Dt}
    (hfr : ∀ f ∈ st.fringes (st.S.left k), f.2.WF (Kt.strand f.1) letters ∧
      f.2.word (Kt.strand f.1) = st.legWord f.2.legs)
    (hw : intervalWord Kt (st.fringes (st.S.left k)) ≠ []) : intervalPieces (r.passFz (e k).val) ≠ [] := by
  intro h
  apply hw
  rw [spot_word_eq hD hS hfr, h]
  rfl

/-- **The corner leaf of a black corner occurs once** among the corner leaves of the vertex trees, when it is a leaf of
a vertex tree of the state. -/
theorem spot_corner_once (hnd : (st.verts.flatMap fun v => v.tree.leaves).Nodup) {k : Dt} (hb : st.black k = true)
    {v : VRec Dt} (hv : v ∈ st.verts) (hl : st.cname k ∈ v.tree.leaves) :
    ((r.vertexTrees.map Prod.snd).flatMap RTree.cornerNames).count (r.passCn (e k).val) = 1 := by
  obtain ⟨vs, hp, hf⟩ := hD.2.1.2.2.2.2.2.1
  have h₁ : (vs.flatMap fun v => v.tree.leaves) = (r.vertexTrees.map Prod.snd).flatMap RTree.cornerNames := by
    rw [List.flatMap_map]
    clear hp
    generalize r.vertexTrees = W at hf ⊢
    induction hf with
    | nil => rfl
    | @cons v w vs ws hvw _ ih =>
      simp only [List.flatMap_cons, ih]
      rw [hvw.2.1.leaves, RTree.leaves_toCTree]
  have hcn : r.passCn (e k).val = st.cname k := (hD.2.1.2.2.2.2.1 k hb).symm
  rw [← h₁, hcn]
  refine List.count_eq_one_of_mem ((hp.flatMap_right _).nodup_iff.mpr hnd) ?_
  exact List.mem_flatMap.mpr ⟨v, hp.symm.subset hv, hl⟩

end Spot

end SymPlGH.Paper.Section14Record
