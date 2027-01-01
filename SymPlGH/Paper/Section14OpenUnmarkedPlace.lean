module

public import SymPlGH.Paper.Section14OpenUnmarkedStep

/-!
# A place for the marks

The marks go to a white corner of the outer face at a vertex of the shore `L` (`exists_spot`); for a contraction away
from its centre (`exists_spot_m2`), for a doubled leaf away from its tip (`exists_spot_leaf`), unless the component is
the final digon with the tip on `L`, where the doubled leaf is read from its other end (`LeafAt.digon_other`). With a
place, the value of an unmarked state does not depend on the colours of the marks (`UInv.value_indep`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source
open SymPlGH.Paper.Section14OpenUnmarked
open SymPlGH.Decision.Even (PlaneMaps)

variable {D : Type} [Fintype D] [DecidableEq D]

section Place

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ} {st : OState D}
  (hu : UInv Kt letters decs PM st) {ds : List D} (hp : st.pieces = [.face ds])

/-- The rotation at a vertex has no fixed dart: the corners at a vertex alternate in colour. -/
theorem left_ne_self (st : OState D) (d : D) : st.S.left d ≠ d := by
  intro e
  have := st.C.colour_at_next_vertex d
  rw [e] at this
  cases h : st.C.faceColour d <;> rw [h] at this <;> exact absurd this (by decide)

include hu hp in
/-- **The corner before a dart of the outer face on `L` is a place for the marks.** -/
theorem spot_of_mem {x : D} (hx : x ∈ ds) (hs : st.C.shore x = false) : LiftSpot st ds (st.S.left⁻¹ x) where
  white := by
    unfold OState.black
    rw [show st.S.left (st.S.left⁻¹ x) = x by simp]
    exact uinv_outer_white hu hp hx
  outer := by rw [show st.S.left (st.S.left⁻¹ x) = x by simp]; exact hx
  shoreL := by
    have := st.C.shoreAtVertex (st.S.left⁻¹ x)
    rw [show st.S.left (st.S.left⁻¹ x) = x by simp] at this
    rw [← this]; exact hs

theorem sameCycle_left_inv (st : OState D) (x : D) : st.S.left.SameCycle (st.S.left⁻¹ x) x :=
  ⟨1, by simp⟩

include hu hp in
/-- The outer face has a dart on `L`. -/
theorem exists_outer_L : ∃ x ∈ ds, st.C.shore x = false := by
  have cyc := uinv_outer_cycle hu hp
  obtain ⟨d₀, hd₀⟩ := List.exists_mem_of_ne_nil ds cyc.ne_nil
  cases h : st.C.shore d₀
  · exact ⟨d₀, hd₀, h⟩
  · refine ⟨facePerm st.S d₀, cyc.apply_mem hd₀, ?_⟩
    rw [st.C.shore_at_next_face, h]; rfl

include hu hp in
/-- **A place for the marks exists.** -/
theorem exists_spot : ∃ c, LiftSpot st ds c := by
  obtain ⟨x, hx, hs⟩ := exists_outer_L hu hp
  exact ⟨_, spot_of_mem hu hp hx hs⟩

/-- Two steps of the face walk from a dart on `L` stay on `L`. -/
theorem shore_face_face (st : OState D) (x : D) :
    st.C.shore (facePerm st.S (facePerm st.S x)) = st.C.shore x := by
  rw [st.C.shore_at_next_face, st.C.shore_at_next_face, Bool.not_not]

/-- The vertex two steps along the face walk: if it is the vertex of `x`, then the dart `right (left (right x))`
is at the vertex of `x`. -/
theorem sameCycle_of_face_face (st : OState D) {x d : D}
    (h : st.S.left.SameCycle (facePerm st.S (facePerm st.S x)) d) :
    st.S.left.SameCycle (st.S.right (st.S.left (st.S.right x))) d := by
  have : facePerm st.S (facePerm st.S x) = st.S.left (st.S.right (st.S.left (st.S.right x))) := rfl
  rw [this] at h
  exact (Equiv.Perm.SameCycle.trans ⟨1, by simp⟩ h)

include hu hp in
/-- **A place for the marks away from the centre of a contraction.** -/
theorem exists_spot_m2 {d : D} (move : M2At st.S (fun _ => False) d) :
    ∃ c, LiftSpot st ds c ∧ ¬ st.S.left.SameCycle c d := by
  obtain ⟨x, hx, hs⟩ := exists_outer_L hu hp
  have cyc := uinv_outer_cycle hu hp
  by_cases hxd : st.S.left.SameCycle x d
  · have hy : facePerm st.S (facePerm st.S x) ∈ ds := cyc.apply_mem (cyc.apply_mem hx)
    refine ⟨_, spot_of_mem hu hp hy (by rw [shore_face_face]; exact hs), fun h => ?_⟩
    have hyd := sameCycle_of_face_face st ((sameCycle_left_inv st _).symm.trans h)
    have two := move.1
    have hd2 : st.S.left (st.S.left d) = d := two.second_to_first
    rcases (two.sameCycle_iff.mp hxd.symm) with rfl | rfl
    · rcases (two.sameCycle_iff.mp hyd.symm) with e | e
      · have : st.S.left (st.S.right x) = st.S.right x := by
          have := congrArg st.S.right e
          rwa [st.C.pairInvolutive] at this
        exact left_ne_self st _ this
      · have : st.S.left (st.S.right x) = st.S.right (st.S.left x) := by
          have := congrArg st.S.right e
          rwa [st.C.pairInvolutive] at this
        exact move.2.2 (by rw [← this]; exact ⟨1, by simp⟩)
    · rcases (two.sameCycle_iff.mp hyd.symm) with e | e
      · have : st.S.left (st.S.right (st.S.left d)) = st.S.right d := by
          have := congrArg st.S.right e
          rwa [st.C.pairInvolutive] at this
        exact move.2.2 (by rw [← this]; exact Equiv.Perm.SameCycle.symm ⟨1, by simp⟩)
      · have : st.S.left (st.S.right (st.S.left d)) = st.S.right (st.S.left d) := by
          have := congrArg st.S.right e
          rwa [st.C.pairInvolutive] at this
        exact left_ne_self st _ this
  · exact ⟨_, spot_of_mem hu hp hx hs, fun h => hxd ((sameCycle_left_inv st x).symm.trans h)⟩

include hu hp in
/-- **A place for the marks away from the tip of a doubled leaf**, when the tip is on `R` or the hub has another
edge. -/
theorem exists_spot_leaf {d : D} (move : LeafAt st.S st.OuterP (fun _ => False) d)
    (hhub : st.C.shore d = true ∨ st.S.left (st.S.left (st.S.right d)) ≠ st.S.right d) :
    ∃ c, LiftSpot st ds c ∧ ¬ st.S.left.SameCycle c d := by
  obtain ⟨x, hx, hs⟩ := exists_outer_L hu hp
  have cyc := uinv_outer_cycle hu hp
  by_cases hxd : st.S.left.SameCycle x d
  · have two := move.1
    have hsd : st.C.shore d = false := by
      rw [st.C.sameShore_of_sameVertex hxd]; exact hs
    have hub : st.S.left (st.S.left (st.S.right d)) ≠ st.S.right d := by
      rcases hhub with h | h
      · rw [hsd] at h; exact absurd h (by decide)
      · exact h
    have hxo : st.OuterP x := ⟨ds, mem_facePieces_of_eq hp, hx⟩
    have hxl : x = st.S.left d := by
      rcases two.sameCycle_iff.mp hxd.symm with rfl | h
      · exact absurd hxo move.2.2.2
      · exact h
    subst hxl
    have hy : facePerm st.S (facePerm st.S (st.S.left d)) ∈ ds := cyc.apply_mem (cyc.apply_mem hx)
    refine ⟨_, spot_of_mem hu hp hy (by rw [shore_face_face]; exact hs), fun h => ?_⟩
    have hyd := sameCycle_of_face_face st ((sameCycle_left_inv st _).symm.trans h)
    have hlr : st.S.right (st.S.left d) = st.S.left (st.S.right d) := move.2.2.1.symm
    rw [hlr] at hyd
    rcases two.sameCycle_iff.mp hyd.symm with e | e
    · have : st.S.left (st.S.left (st.S.right d)) = st.S.right d := by
        have := congrArg st.S.right e
        rwa [st.C.pairInvolutive] at this
      exact hub this
    · have : st.S.left (st.S.left (st.S.right d)) = st.S.left (st.S.right d) := by
        have := congrArg st.S.right e
        rw [st.C.pairInvolutive, hlr] at this
        exact this
      exact left_ne_self st _ this
  · exact ⟨_, spot_of_mem hu hp hx hs, fun h => hxd ((sameCycle_left_inv st x).symm.trans h)⟩

include hu in
/-- **The final digon read from the other end**: a doubled leaf whose hub has no other edge is a doubled leaf at the
dart `φ d` of its bigon, with the tip and the hub exchanged. -/
theorem LeafAt.digon_other {d : D} (move : LeafAt st.S st.OuterP (fun _ => False) d)
    (hdig : st.S.left (st.S.left (st.S.right d)) = st.S.right d) :
    LeafAt st.S st.OuterP (fun _ => False) (facePerm st.S d) ∧
      st.C.shore (facePerm st.S d) = !st.C.shore d ∧
      st.C.faceColour (facePerm st.S d) = st.C.faceColour d := by
  have hφ : facePerm st.S d = st.S.left (st.S.right d) := rfl
  have hlr : st.S.left (st.S.right d) = st.S.right (st.S.left d) := move.2.2.1
  refine ⟨⟨⟨?_, rfl, ?_⟩, fun h => h, ?_, ?_⟩, st.C.shore_at_next_face d, st.C.colourAtFace d⟩
  · intro e
    exact left_ne_self st _ e.symm
  · rw [hφ, hdig]
  · rw [hφ, hdig, hlr, st.C.pairInvolutive, st.C.pairInvolutive]
    exact move.1.second_to_first
  · intro h
    exact move.2.2.2 ((hu.sel.outerFace d).mp h)

include hu hp in
/-- **The value of an unmarked state does not depend on the colours of the marks.** -/
theorem _root_.SymPlGH.Paper.Section14OpenUnmarked.UInv.value_indep_face (m₁ m₂ m₁' m₂' : ℕ) :
    st.value Kt m₁ m₂ = st.value Kt m₁' m₂' := by
  obtain ⟨c, spot⟩ := exists_spot hu hp
  rw [OState.value_liftAt hu hp spot m₁ m₂, OState.value_liftAt hu hp spot m₁' m₂']

end Place

/-- **The value of an unmarked state does not depend on the colours of the marks** (with one outer face, or on no
darts). -/
theorem _root_.SymPlGH.Paper.Section14OpenUnmarked.UInv.value_indep {Kt : OpenKit} {letters : List ℕ}
    {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ} {st : OState D} (hu : UInv Kt letters decs PM st)
    (m₁ m₂ m₁' m₂' : ℕ) : st.value Kt m₁ m₂ = st.value Kt m₁' m₂' := by
  rcases hu.pieces_face with ⟨ds, hp⟩ | ⟨-, hE⟩
  · exact UInv.value_indep_face hu hp m₁ m₂ m₁' m₂'
  · rw [hu.value_end m₁ m₂, hu.value_end m₁' m₂']

end SymPlGH.Decision.Even.Open
