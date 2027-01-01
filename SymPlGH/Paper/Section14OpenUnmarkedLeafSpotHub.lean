module

public import SymPlGH.Paper.Section14OpenUnmarkedPlace

/-!
# A place for the marks away from the hub of a white doubled leaf (proof of Lemma 14.11)

At a doubled leaf at `d` whose bigon is white, a place for the marks in the outer face (`LiftSpot`) is away from the
tip, and its angle is not the corner `P_x = right (left d)` of the hub, which lies in the bigon. It can also be chosen
with its angle other than the corner `P_z = left⁻¹ (right d)` of the hub, except when the outer face is a bigon through
`P_z` with `P_z` on `L` (`exists_spot_wlp`): the darts of the outer face on `L` are every other dart of the face, so a
second one exists unless the face has length two.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source
open SymPlGH.Paper.Section14OpenUnmarked
open SymPlGH.Decision.Even (PlaneMaps)

variable {D : Type} [Fintype D] [DecidableEq D]

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ} {st : OState D}
  (hu : UInv Kt letters decs PM st) {ds : List D} (hp : st.pieces = [.face ds])

include hu hp in
/-- A dart of the outer face of the corner `x` gives a place away from the tip of a white doubled leaf at `d` and from
its corner `P_x`. -/
theorem spot_wlp_of_mem {d : D} (move : LeafAt st.S st.OuterP (fun _ => False) d)
    (hwhite : st.C.faceColour d = false) {x : D} (hx : x ∈ ds) (hs : st.C.shore x = false) :
    LiftSpot st ds (st.S.left⁻¹ x) ∧ ¬ st.S.left.SameCycle (st.S.left⁻¹ x) d ∧
      st.S.left (st.S.left⁻¹ x) ≠ st.S.right (st.S.left d) := by
  have hxo : st.OuterP x := ⟨ds, mem_facePieces_of_eq hp, hx⟩
  have hl : st.S.left (st.S.left⁻¹ x) = x := by simp
  refine ⟨spot_of_mem hu hp hx hs, fun h => ?_, ?_⟩
  · have hxd := (sameCycle_left_inv st x).symm.trans h
    rcases move.1.sameCycle_iff.mp hxd.symm with e | e
    · subst e; exact move.2.2.2 hxo
    · have h₁ := uinv_outer_white hu hp hx
      have h₂ := st.C.colour_at_next_vertex d
      rw [← e, h₁, hwhite] at h₂
      exact absurd h₂ (by decide)
  · rw [hl]
    intro e
    have hφ : facePerm st.S d = x := by rw [e, ← move.2.2.1]; rfl
    exact move.2.2.2 ((hu.sel.outerFace d).mp (by rw [hφ]; exact hxo))

include hu hp in
/-- **A place for the marks away from the tip and the corners `P_x`, `P_z` of the hub of a white doubled leaf**, or
the outer face is a bigon through `P_z` with `P_z` on `L`. -/
theorem exists_spot_wlp {d : D} (move : LeafAt st.S st.OuterP (fun _ => False) d)
    (hwhite : st.C.faceColour d = false) :
    (∃ c, LiftSpot st ds c ∧ ¬ st.S.left.SameCycle c d ∧ st.S.left c ≠ st.S.left⁻¹ (st.S.right d) ∧
      st.S.left c ≠ st.S.right (st.S.left d)) ∨
    (st.S.left⁻¹ (st.S.right d) ∈ ds ∧ st.C.shore (st.S.left⁻¹ (st.S.right d)) = false ∧
      facePerm st.S (facePerm st.S (st.S.left⁻¹ (st.S.right d))) = st.S.left⁻¹ (st.S.right d)) := by
  have key : ∀ x ∈ ds, st.C.shore x = false → x ≠ st.S.left⁻¹ (st.S.right d) →
      ∃ c, LiftSpot st ds c ∧ ¬ st.S.left.SameCycle c d ∧ st.S.left c ≠ st.S.left⁻¹ (st.S.right d) ∧
        st.S.left c ≠ st.S.right (st.S.left d) := by
    intro x hx hs hne
    obtain ⟨h₁, h₂, h₃⟩ := spot_wlp_of_mem hu hp move hwhite hx hs
    exact ⟨_, h₁, h₂, by rw [show st.S.left (st.S.left⁻¹ x) = x by simp]; exact hne, h₃⟩
  obtain ⟨x, hx, hs⟩ := exists_outer_L hu hp
  have cyc := uinv_outer_cycle hu hp
  by_cases hxk : x = st.S.left⁻¹ (st.S.right d)
  · have hy : facePerm st.S (facePerm st.S x) ∈ ds := cyc.apply_mem (cyc.apply_mem hx)
    have hys : st.C.shore (facePerm st.S (facePerm st.S x)) = false := by rw [shore_face_face]; exact hs
    by_cases hyk : facePerm st.S (facePerm st.S x) = st.S.left⁻¹ (st.S.right d)
    · subst hxk
      exact Or.inr ⟨hx, hs, hyk⟩
    · exact Or.inl (key _ hy hys hyk)
  · exact Or.inl (key x hx hs hxk)

end SymPlGH.Decision.Even.Open
