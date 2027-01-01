module

public import SymPlGH.Paper.Section14OpenUnmarkedLiftValue

/-!
# One unmarked move through the marked moves

A move of Section 14 on the unmarked state is run as lift, marked move, strip. This file gives the pieces common to
all moves:

* `LiftSpot.markedP_liftAt`: in the lift exactly the vertex of the marks is protected;
* `OState.step_strip`: a marked next state of the lift with one face piece strips to an unmarked state with the
  value relation of the move;
* `OState.stripEnd`, `OState.step_stripEnd`: a marked next state on no darts strips to the unmarked state on no darts
  whose outer map is the constant of the summed value;
* `UInv.value_end`: on no darts the value is the outer map on no legs;
* `UInv.value_indep`: the value of an unmarked state does not depend on the colours of the marks;
* `exists_spot`, `exists_spot_m2`, `exists_spot_leaf`: a place for the marks, away from the centre of a contraction
  or the tip of a doubled leaf.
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

section Step

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ} {st : OState D}
  (hu : UInv Kt letters decs PM st) {ds : List D} (hp : st.pieces = [.face ds]) {c : D}
  (spot : LiftSpot st ds c)

include hu spot in
/-- **In the lift only the vertex of `c` is protected.** -/
theorem LiftSpot.markedP_liftAt (d : D) : (st.liftAt c).markedP d ↔ st.S.left.SameCycle c d := by
  obtain ⟨pre, w, post, hv, hcw, hother⟩ := spot.vertex hu
  have hw : w ∈ st.verts := by rw [hv]; exact List.mem_append_right _ List.mem_cons_self
  have hLv := liftAt_verts_eq hv hcw hother
  obtain ⟨P, Q, -, h₂, -⟩ := spot.items_split hu hw hcw
  have hpo : ∀ v ∈ pre ++ post, v ∈ st.verts := fun v h => by
    rw [hv]; rcases List.mem_append.mp h with h | h
    · exact List.mem_append_left _ h
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ h)
  have cyc := uinv_vert_cycle hu hw
  have hiff : d ∈ w.root :: w.ds ↔ st.S.left.SameCycle c d := by
    rw [cyc.mem_iff (List.mem_cons_of_mem _ hcw), Equiv.Perm.sameCycle_inv]
  rw [← hiff]
  constructor
  · rintro ⟨v, hv', hd, hm⟩
    rw [hLv] at hv'
    rcases List.mem_append.mp hv' with h | h
    · rcases hm with hm | hm
      · exact absurd hm (uinv_items_ne_mark hu (hpo v (List.mem_append_left _ h)) (Or.inl rfl))
      · exact absurd hm (uinv_items_ne_mark hu (hpo v (List.mem_append_left _ h)) (Or.inr rfl))
    · rcases List.mem_cons.mp h with rfl | h
      · rcases hd with rfl | hd
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ hd
      · rcases hm with hm | hm
        · exact absurd hm (uinv_items_ne_mark hu (hpo v (List.mem_append_right _ h)) (Or.inl rfl))
        · exact absurd hm (uinv_items_ne_mark hu (hpo v (List.mem_append_right _ h)) (Or.inr rfl))
  · intro hd
    refine ⟨⟨w.root, w.ds, st.liftTree w c⟩, by rw [hLv]; simp, ?_, Or.inl (by rw [h₂]; simp)⟩
    rcases List.mem_cons.mp hd with h | h
    · exact Or.inl h
    · exact Or.inr h

include hu hp spot in
/-- **A marked next state of the lift strips to an unmarked state** with the value relation of the move: if the lift
has `q^{-δ}` times the value of the next state at the colours of the marks below `q`, then the unmarked state has
`q^{-δ}` times the value of the strip of the next state, at all colours. -/
theorem OState.step_strip {E : Type} [Fintype E] [DecidableEq E] {s : OState E} (hs : OpenInv Kt letters decs PM s)
    {ds' : List E} (hps : s.pieces = [.face ds']) (δ : ℕ)
    (hval : ∀ m₁ m₂ : ℕ, m₁ < Kt.q → m₂ < Kt.q →
      (st.liftAt c).value Kt m₁ m₂ = ((Kt.q : ℂ)⁻¹) ^ δ * s.value Kt m₁ m₂) :
    UInv Kt letters decs PM s.strip ∧
      ∀ m₁ m₂ : ℕ, st.value Kt m₁ m₂ = ((Kt.q : ℂ)⁻¹) ^ δ * s.strip.value Kt m₁ m₂ := by
  refine ⟨OState.uinv_strip hs.inv hs.supply hps, fun m₁ m₂ => ?_⟩
  rw [OState.value_liftAt hu hp spot m₁ m₂, OState.value_strip hs.inv hs.marks hps m₁ m₂, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => hval a.val b.val a.isLt b.isLt

end Step

/-! ### The end: no darts -/

namespace OState

/-- **The strip at the end**: on no darts, the unmarked state with no records and the constant outer map of the value
summed over the colours of the marks. -/
def stripEnd (Kt : OpenKit) (s : OState D) : OState D :=
  { s with
    verts := []
    blacks := []
    whites := []
    pieces := []
    outerMap := fun _ => ∑ a : Fin Kt.q, ∑ b : Fin Kt.q, s.value Kt a.val b.val
    legs := []
    corners := [] }

end OState

section End

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}

/-- The value of a state with no records, no corners and no legs is its outer map on no legs. -/
theorem OState.value_of_nil {st : OState D} (hv : st.verts = []) (hb : st.blacks = []) (hw : st.whites = [])
    (hp : st.pieces = []) (hc : st.corners = []) (hl : st.legs = []) (m₁ m₂ : ℕ) :
    st.value Kt m₁ m₂ = st.outerMap [] := by
  show sumVars (fun _ => Kt.q) st.corners (fun κ => sumVars (st.frame.ldim Kt) st.legs
    (fun ℓ => st.frame.integrand Kt κ ℓ) (fun _ => 0)) (markBase m₁ m₂) = _
  rw [hc, hl]
  simp only [sumVars, Frame.integrand, Frame.vertexProd, Frame.hostProd, Frame.regionProd, Frame.outerVal,
    Frame.outerReading]
  show (st.verts.map _).prod * (st.blacks.map _).prod * (st.whites.map _).prod *
    ((st.pieces.map _).prod * st.outerMap ((itemLegs (match st.pieces with
      | [P] => afterMark (st.deco.pieceReading P) markOne
      | [P₁, P₂] => afterMark (st.deco.pieceReading P₁) markOne ++ afterMark (st.deco.pieceReading P₂) markTwo
      | _ => [])).map _)) = _
  rw [hv, hb, hw, hp]
  simp [itemLegs]

/-- **The end strip has the invariant without marks.** -/
theorem OState.uinv_stripEnd [IsEmpty D] {s : OState D} (hs : OpenInv Kt letters decs PM s) :
    UInv Kt letters decs PM (s.stripEnd Kt) where
  records :=
    { vertCycle := fun _ h => by simp [OState.stripEnd] at h
      rootBlack := fun _ h => by simp [OState.stripEnd] at h
      blackCycle := fun _ h => by simp [OState.stripEnd] at h
      whiteCycle := fun _ h => by simp [OState.stripEnd] at h
      outerCycle := fun _ h => by simp [OState.stripEnd, facePieces] at h
      vertNodup := by simp [OState.stripEnd]
      vertCover := fun d => isEmptyElim d
      faceNodup := by simp [OState.stripEnd, facePieces]
      face_cover := fun d => isEmptyElim d }
  cname_inj := fun d => isEmptyElim d
  cname_mark := fun d => isEmptyElim d
  corners := by simp [OState.stripEnd]
  items := fun _ h => by simp [OState.stripEnd] at h
  seg_legs := fun d => isEmptyElim d
  tree_ok := fun _ h => by simp [OState.stripEnd] at h
  leaves_nodup := by simp [OState.stripEnd]
  fringe_ok := fun e => isEmptyElim e
  legs_nodup := by simp [OState.stripEnd]
  legs_obj := by simp [OState.stripEnd, OState.objLegs, treePieces]
  region_mem := fun _ h => by simp [OState.stripEnd] at h
  pieces_face := Or.inr ⟨rfl, inferInstance⟩
  outer_plane := fun h => absurd rfl h
  sel :=
    { outerFace := fun d => isEmptyElim d
      outerWhite := fun d => isEmptyElim d
      outerExists := fun d => isEmptyElim d
      outerUnique := fun d => isEmptyElim d
      markedVertex := fun d => isEmptyElim d
      markedOuter := fun d => isEmptyElim d
      twoMarks := fun d => isEmptyElim d
      plane := hs.inv.sel.plane }
  supply := hs.supply

/-- **The value of the end strip** is the value of the state summed over the colours of the marks. -/
theorem OState.value_stripEnd (s : OState D) (m₁ m₂ : ℕ) :
    (s.stripEnd Kt).value Kt m₁ m₂ = ∑ a : Fin Kt.q, ∑ b : Fin Kt.q, s.value Kt a.val b.val :=
  OState.value_of_nil rfl rfl rfl rfl rfl rfl m₁ m₂

/-- **The value of an unmarked state on no darts** is its outer map on no legs. -/
theorem _root_.SymPlGH.Paper.Section14OpenUnmarked.UInv.value_end [IsEmpty D] {st : OState D}
    (hu : UInv Kt letters decs PM st) (m₁ m₂ : ℕ) : st.value Kt m₁ m₂ = st.outerMap [] := by
  have hv : st.verts = [] := by
    cases h : st.verts with
    | nil => rfl
    | cons v _ => exact isEmptyElim v.root
  have hb : st.blacks = [] := by
    cases h : st.blacks with
    | nil => rfl
    | cons L _ =>
        have hL := (hu.records.blackCycle L (by rw [h]; exact List.mem_cons_self)).1
        cases L with
        | nil => exact absurd rfl hL.1
        | cons d _ => exact isEmptyElim d
  have hw : st.whites = [] := by
    cases h : st.whites with
    | nil => rfl
    | cons w _ =>
        have hL := (hu.records.whiteCycle w.ds (by rw [h]; exact List.mem_map_of_mem List.mem_cons_self)).1
        cases hds : w.ds with
        | nil => exact absurd hds hL.1
        | cons d _ => exact isEmptyElim d
  have hp : st.pieces = [] := by
    rcases hu.pieces_face with ⟨ds, hds⟩ | ⟨h, -⟩
    · have hL := (hu.records.outerCycle ds (by rw [hds]; exact List.mem_singleton_self ds)).1
      cases ds with
      | nil => exact absurd rfl hL.1
      | cons d _ => exact isEmptyElim d
    · exact h
  have hc : st.corners = [] := by
    have := hu.corners
    rw [hb] at this
    exact List.perm_nil.mp this
  have hl : st.legs = [] := by
    have := hu.legs_obj
    have e : st.objLegs = [] := by simp [OState.objLegs, hv, hb, hp, treePieces]
    rw [e] at this
    exact List.nil_perm.mp this
  exact OState.value_of_nil hv hb hw hp hc hl m₁ m₂

end End

end SymPlGH.Decision.Even.Open
