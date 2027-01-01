module

public import SymPlGH.Paper.Section14RecordMoveM2DenotesFringes

/-!
# The letters, legs and corners of the record after the contraction (Lemma 14.8)

The fringes on the white faces of the state after the contraction, and of its cleaning, have no legs: the only changed
fringe is that of the dart `a` of the black face of the move, and the cleaning keeps the fringes off the black faces
(`M2Run.next_white`, `M2Run.clean_white`). So, once the trees of the record after the move match the root trees of the
cleaned state (the darts clauses), the letters, legs and corners of the record are those of the cleaned state
(`M2Run.clean_letters`, `M2Run.clean_legs`, `M2Run.clean_corners`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Decision.Even.Open
open SymPlGH.Paper.Section14OpenUnmarked

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {Dt : Type} [Fintype Dt] [DecidableEq Dt]
  {r r' : Record} {nm : Naming} {d : ℕ} {st : OState Dt}

/-- **The fringes on the white faces after the contraction have no legs.** -/
theorem M2Run.next_white (hD : Denotes Kt K r nm st) (hu : UInv Kt letters decs PM st) (hI : RunInv K r)
    (R : M2Run Kt K letters decs PM r nm d st) :
    ∀ y, R.next.C.faceColour y = false → R.next.deco.fringeLegs y = [] := by
  have hw := white_fringeLegs hu R.e R.hV R.hFr hI.stretchesKeyed hD.legs
  intro y hy
  have hy' : st.C.faceColour ((R.move₁.cut ((st.liftAt R.c).m2Norm R.x₀).C).flag y) = false := by
    exact ((R.move₁.cut ((st.liftAt R.c).m2Norm R.x₀).C).faceColour y).symm.trans hy
  have hne : (R.move₁.cut ((st.liftAt R.c).m2Norm R.x₀).C).flag y ≠ st.S.right (st.S.left⁻¹ (st.S.right R.x₀)) := by
    intro e; rw [e, R.faceColour_a] at hy'; exact absurd hy' (by decide)
  show (Function.update st.fringes (st.S.right (st.S.left⁻¹ (st.S.right R.x₀)))
      (st.fringes (st.S.right (st.S.left⁻¹ (st.S.right R.x₀))) ++
        m2Renamed (((st.liftAt R.c).m2Norm R.x₀).m2Fz R.x₀) R.yf)
      ((R.move₁.cut ((st.liftAt R.c).m2Norm R.x₀).C).flag y)).flatMap _ = []
  rw [Function.update_of_ne hne]
  exact hw _ hy'

theorem deco_fringeLegs_m2d {D : Type} [Fintype D] [DecidableEq D] (s : OState D) (y : D) :
    s.deco.fringeLegs y = (s.fringes y).flatMap fun f => f.2.legs := rfl

/-- **The fringes on the white faces of the cleaned state after the contraction have no legs.** -/
theorem M2Run.clean_white (hD : Denotes Kt K r nm st) (hu : UInv Kt letters decs PM st) (hI : RunInv K r)
    (laws : KitLaws Kt letters decs) (R : M2Run Kt K letters decs PM r nm d st) :
    ∀ y, (R.next.clean₃ Kt).C.faceColour y = false → (R.next.clean₃ Kt).deco.fringeLegs y = [] := by
  intro y hy
  have hy' : R.next.C.faceColour y = false := by rw [← (clean₃_kept Kt R.next).2.2.2.2.2.2.2 y]; exact hy
  have hnb : y ∉ R.next.blacks.flatten := fun hb => by
    rw [(mem_blacks_iff_m2d (R.next_spec hu laws).1 y).1 hb] at hy'; exact absurd hy' (by decide)
  rw [deco_fringeLegs_m2d, clean₃_fringes_of_not Kt R.next hnb, ← deco_fringeLegs_m2d]
  exact R.next_white hD hu hI y hy'

section Clauses

variable (hc : st.Clean) (hu : UInv Kt letters decs PM st) (hI : RunInv K r) (laws : KitLaws Kt letters decs)
  (R : M2Run Kt K letters decs PM r nm d st) {r₁ : Record} (hA : M2RotAgree r r₁) (hI₁ : RunInvCore K r₁)
  (h : m2Core r₁ d = some r')
  (e' : (R.move₁.cut ((st.liftAt R.c).m2Norm R.x₀).C).Dart ≃ Fin r'.graph.count)
  (he' : ∀ y, (e' y).val = rankBelow (r.graph.m2Keep (r.m2z d))
    (R.e ((R.move₁.cut ((st.liftAt R.c).m2Norm R.x₀).C).flag y)))
  (hu'' : UInv Kt letters decs PM (R.next.clean₃ Kt))
  (hV' : ∃ vs : List (VRec (R.move₁.cut ((st.liftAt R.c).m2Norm R.x₀).C).Dart), vs.Perm (R.next.clean₃ Kt).verts ∧
    List.Forall₂ (fun (v : VRec _) (w : ℕ × RTree) => (e' v.root).val = w.1 ∧
      CTree.Matches Kt ((R.next.clean₃ Kt).C.shore v.root) v.tree
        (w.2.toCTree r'.program (r₁.m2Naming nm d R.yf R.ys))) vs r'.vertexTrees)

include hc hu hI laws hA hI₁ h he' hu'' hV' in
/-- **The letters of the legs of the trees of the record after the contraction** are those of their contour
words. -/
theorem M2Run.clean_letters (hS' : ∀ y, (R.next.clean₃ Kt).C.shore y = r'.graph.shore.getD (e' y) false) :
    ∀ t ∈ r'.strandTrees (r₁.m2Naming nm d R.yf R.ys), ∀ a ∈ t.2.legs.zip (t.2.word (Kt.strand t.1)),
      (R.next.clean₃ Kt).ltr a.1 = a.2 :=
  letters_of_darts hu'' e' hV' (R.clean_fringes hc hu hI laws hA hI₁ h e' he') (m2Core_stretchesKeyed_d h) hS'

include hc hu hI laws hA hI₁ h he' hu'' hV' in
/-- **The corners of the cleaned state after the contraction** are the corner leaves of the trees of the record after
the move and the root corners of the vertices. -/
theorem M2Run.clean_corners :
    (R.next.clean₃ Kt).corners.Perm ((r'.ctrees (r₁.m2Naming nm d R.yf R.ys)).flatMap CTree.leaves ++
      (R.next.clean₃ Kt).verts.map fun v => (R.next.clean₃ Kt).cname v.root) :=
  corners_of_darts hu'' e' hV' (R.clean_fringes hc hu hI laws hA hI₁ h e' he') (m2Core_stretchesKeyed_d h)

include hc hu hI laws hA hI₁ h he' hu'' hV' in
/-- **The legs of the cleaned state after the contraction** are the legs of the trees of the record after the
move. -/
theorem M2Run.clean_legs (hD : Denotes Kt K r nm st) :
    (R.next.clean₃ Kt).legs.Perm ((r'.ctrees (r₁.m2Naming nm d R.yf R.ys)).flatMap CTree.legs) :=
  legs_of_darts hu'' e' hV' (R.clean_fringes hc hu hI laws hA hI₁ h e' he') (m2Core_stretchesKeyed_d h)
    (R.clean_white hD hu hI laws)

end Clauses

end SymPlGH.Paper.Section14Record
