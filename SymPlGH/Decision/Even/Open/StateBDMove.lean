module

public import SymPlGH.Decision.Even.Open.StateBDNorm

/-!
# The outer black bigon as a transition

Lemmas 14.5 and 14.9 (the separating bigon) and Theorem 42.1, on the open state. An outer black bigon is listed
from its dart `e` on the shore `L`. When the vertex `x` of `e` has degree two, the normal form for BO
(`OState.boNorm`) lists the record of `x` rooted at its corner `P_x` (`StateInv.bd_recX`) and the outer face with no
run on the side of `x`, so it is in the form of `BDData` (`StateInv.bd_data`), and the state after the move with `x`
detached is a transition at mark colours below `q` (`bo_transition_detach`). With the move whose ends keep edges
(`bo_transition_keep`) this gives every outer black bigon as transitions (`bo_moveTransitions`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Source.Permutation
open SymPlGH.Decision.Even (PlaneMaps)

variable {D : Type} [Fintype D] [DecidableEq D]

/-! ### The normal form -/

section Norm

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {st : OState D} (inv : StateInv Kt letters decs PM st) {e : D}
  (move : OuterBigonAt st.S st.C st.OuterP st.markedP e) (hb : st.C.faceColour e = true)

include inv hb in
/-- **The record of `x` in the normal form** when `x` has degree two: rooted at the corner `P_x`, holding `e`
besides. -/
theorem StateInv.bd_recX (hB : TwoDartCycle (facePerm st.S) e) (deg_x : st.S.left e = st.S.right (facePerm st.S e)) :
    st.bbVX e = ⟨st.S.right (facePerm st.S e), [e], (st.bbVX e).tree⟩ := by
  have inv₁ := inv.bbRerooted hb
  obtain ⟨hv₁, -⟩ := inv.bb_vpicks hb
  have mem : st.bbVX e ∈ (st.bbRerooted e).verts.filter (recordHas e) := by rw [hv₁]; exact List.mem_cons_self
  obtain ⟨memX, hasX⟩ := List.mem_filter.mp mem
  obtain ⟨v, hv, hve⟩ := List.mem_map.mp memX
  have he : e ∈ v.root :: v.ds := by
    rw [← hve, VRec.reroot_has] at hasX
    simpa [recordHas] using hasX
  have two : st.S.left (st.S.right (facePerm st.S e)) = e := hB.second_to_first
  have le : st.S.left⁻¹ e = st.S.right (facePerm st.S e) := Equiv.Perm.inv_eq_iff_eq.mpr two.symm
  have le₂ : st.S.left⁻¹ (st.S.right (facePerm st.S e)) = e := Equiv.Perm.inv_eq_iff_eq.mpr deg_x.symm
  have cycV := inv.records.vertCycle (v.root, v.ds) (List.mem_map.mpr ⟨v, hv, rfl⟩)
  have hre : st.S.right (facePerm st.S e) ∈ v.root :: v.ds := by
    have h₁ := cycV.apply_mem he
    rw [le] at h₁
    exact h₁
  have hroots : bbRoots st.S e v = st.S.right (facePerm st.S e) := by
    unfold bbRoots
    rw [ite_eq_left he, le₂, le]
  have hroot : (st.bbVX e).root = st.S.right (facePerm st.S e) := by
    rw [← hve, hroots]
    exact VRec.reroot_root st.cname hre
  have cyc := inv₁.records.vertCycle ((st.bbVX e).root, (st.bbVX e).ds) (List.mem_map.mpr ⟨_, memX, rfl⟩)
  change IsCycleList st.S.left⁻¹ ((st.bbVX e).root :: (st.bbVX e).ds) at cyc
  rw [hroot] at cyc
  have ne : st.S.left⁻¹ (st.S.right (facePerm st.S e)) ≠ st.S.right (facePerm st.S e) := by
    rw [le₂]
    intro h
    have c := (bb_mates_white hb).2
    rw [← h, hb] at c
    exact absurd c (by decide)
  have hds := cyc.eq_pair (by rw [le₂, le]) ne
  rw [le₂] at hds
  have eta : st.bbVX e = ⟨(st.bbVX e).root, (st.bbVX e).ds, (st.bbVX e).tree⟩ := rfl
  rw [hroot, hds] at eta
  exact eta

include inv move hb in
/-- **The normal form is in the form of `BDData`** for the dart `e` of the bigon on the shore `L`, when the vertex of
`e` has degree two. -/
theorem StateInv.bd_data (hs : st.C.shore e = false) (deg_x : st.S.left e = st.S.right (facePerm st.S e)) :
    ∃ pl : BBPlan D, pl.e₁ = e ∧ BDData (st.boNorm e) pl := by
  have hX := inv.bd_recX hb move.1 deg_x
  obtain ⟨dsY, hY⟩ := inv.bb_recY hb (inv.bo_degY move hs)
  -- the outer face listed from `right e`
  obtain ⟨L₀, hL₀, hx₀⟩ := move.2.2.1
  have cyc₀ := (inv.records.outerCycle L₀ hL₀).1
  have hk : boTurn st.S e L₀ = L₀.idxOf (st.S.right e) := by unfold boTurn; rw [ite_eq_left hx₀]
  have rot : L₀.drop (boTurn st.S e L₀) ++ L₀.take (boTurn st.S e L₀) = st.S.right e :: cutAt (st.S.right e) L₀ := by
    rw [hk, ← List.rotate_eq_drop_append_take (List.idxOf_lt_length_of_mem hx₀).le, rotate_idxOf_eq hx₀]
  have mem₂ : st.S.right (facePerm st.S e) ∈ cutAt (st.S.right e) L₀ :=
    move.second_mem_cutAt st.C cyc₀ hx₀ (move.parallel st.C inv.sel)
  have split := OuterBigonAt.cutAt_eq_sides mem₂
  have cycStart := cyc₀.cutAt_start hx₀
  rw [split] at cycStart
  have hA : OuterBigonAt.sideFirst st.S e L₀ = [] := by
    cases h : OuterBigonAt.sideFirst st.S e L₀ with
    | nil => rfl
    | cons a L =>
        exfalso
        rw [h] at cycStart
        have step := (show IsCycleList (facePerm st.S) ([] ++ st.S.right e :: a :: (L ++
          st.S.right (facePerm st.S e) :: OuterBigonAt.sideSecond st.S e L₀)) by simpa using cycStart).step_of_append
        have ha : a = st.S.right (facePerm st.S e) := by
          rw [← step]
          show st.S.left (st.S.right (st.S.right e)) = _
          rw [st.C.pairInvolutive]
          exact deg_x
        have nd := cycStart.nodup
        rw [ha] at nd
        simp at nd
  obtain ⟨w₂, L₂, hB⟩ : ∃ w₂ L₂, OuterBigonAt.sideSecond st.S e L₀ = w₂ :: L₂ := by
    cases h : OuterBigonAt.sideSecond st.S e L₀ with
    | nil =>
        exfalso
        rw [h] at cycStart
        have last := cycStart.apply_getLast
        have hl : (st.S.right e :: (OuterBigonAt.sideFirst st.S e L₀ ++ [st.S.right (facePerm st.S e)])).getLast
            (List.cons_ne_nil _ _) = st.S.right (facePerm st.S e) := by simp
        rw [hl] at last
        apply inv.bo_degY move hs
        rw [← last]
        show st.S.left (facePerm st.S e) = st.S.left (st.S.right (st.S.right (facePerm st.S e)))
        rw [st.C.pairInvolutive]
    | cons w₂ L₂ => exact ⟨w₂, L₂, rfl⟩
  have hP : Piece.face (st.S.right e :: [] ++ st.S.right (facePerm st.S e) :: w₂ :: L₂) ∈ (st.boNorm e).pieces := by
    show _ ∈ (st.boMid e).pieces.map (Piece.rotateBy (boTurn st.S e))
    refine List.mem_map.mpr ⟨Piece.face L₀, face_mem_of_mem_facePieces hL₀, ?_⟩
    show Piece.face (L₀.drop (boTurn st.S e L₀) ++ L₀.take (boTurn st.S e L₀)) = _
    rw [rot, split, hA, hB]
    rfl
  refine ⟨⟨e, [], dsY, (st.bbVX e).tree, (st.bbVY e).tree, st.bbVRest₂ e,
    (st.bbRerooted e).blacks.filter fun L => !listHas e L, e, [], w₂, L₂, fun _ => 0, fun _ => 0,
    [], [], [], [], []⟩, rfl, ⟨⟨⟨?_, hs⟩, ?_, rfl⟩, hP⟩⟩
  · exact congrArg₂ List.cons (inv.bb_face hb move.1) rfl
  · exact congrArg₂ List.cons hX (congrArg₂ List.cons hY rfl)

end Norm

/-! ### The transition -/

section Move

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}

/-- **An outer black bigon with a detached end as a transition** (for Theorem 42.1), at its dart on the
shore `L` when its vertex has degree two: `x` becomes a tree piece, on four darts fewer, with one black face fewer and
`q⁻¹` times the value at mark colours below `q`. -/
theorem bo_transition_detach (laws : KitLaws Kt letters decs) {st : OState D} (hst : OpenInv Kt letters decs PM st)
    {e : D} (move : OuterBigonAt st.S st.C st.OuterP st.markedP e) (hb : st.C.faceColour e = true)
    (hs : st.C.shore e = false) (deg_x : st.S.left e = st.S.right (facePerm st.S e)) :
    ∃ (E : Type) (_ : Fintype E) (_ : DecidableEq E) (sts : List (OState E)) (δ : ℕ),
      Fintype.card E < Fintype.card D ∧ (∀ s ∈ sts, OpenInv Kt letters decs PM s) ∧
        (∀ s ∈ sts, s.blacks.length + δ = st.blacks.length) ∧
        ∀ m₁ m₂ : ℕ, m₁ < Kt.q → m₂ < Kt.q →
          st.value Kt m₁ m₂ = ((Kt.q : ℂ)⁻¹) ^ δ * (sts.map fun s => s.value Kt m₁ m₂).sum := by
  have inv₁ := hst.inv.boNorm hb
  have marks₁ := OState.MarksOnce.boNorm hst.inv hb hst.marks
  obtain ⟨pl₀, hpl₀, dat₀⟩ := hst.inv.bd_data move hb hs deg_x
  obtain ⟨pl, hple, dat, fresh⟩ : ∃ pl : BBPlan D, pl.e₁ = e ∧ BDData (st.boNorm e) pl ∧
      BBFresh Kt (st.boNorm e) pl := by
    obtain ⟨zpx, zpy, zLx, zLy, fresh⟩ := dat₀.exists_names inv₁ hst.supply
    exact ⟨{ pl₀ with zpx := zpx, zpy := zpy, zLx := zLx, zLy := zLy }, hpl₀,
      ⟨⟨⟨dat₀.blacks, dat₀.shoreX⟩, dat₀.verts, dat₀.dsX⟩, dat₀.piece⟩, fresh⟩
  have move₁ : OuterBigonAt (st.boNorm e).S (st.boNorm e).C (st.boNorm e).OuterP (st.boNorm e).markedP pl.e₁ := by
    rw [OState.outerP_boNorm, OState.markedP_boNorm hst.inv hb, hple]
    exact move
  obtain ⟨U₁, U₂, V₁, V₂, ho, ho'⟩ := dat.outer_split inv₁ move₁ marks₁ fresh
  refine ⟨(move₁.cut (st.boNorm e).C).Dart, inferInstance, inferInstance,
    [(st.boNorm e).bbNextG pl Kt (move₁.cut (st.boNorm e).C) (st.boNorm e).whites ((st.boNorm e).bdPieces pl Kt)
      ((st.boNorm e).bdMap pl (itemLegs U₂).length (itemLegs U₁).length (itemLegs V₂).length)], 1, ?_,
    fun s hs' => ?_, fun s hs' => ?_, fun m₁ m₂ hm₁ hm₂ => ?_⟩
  · have := (move₁.cut (st.boNorm e).C).card
    omega
  · rw [List.mem_singleton] at hs'
    subst hs'
    exact ⟨inv₁.bdNext dat move₁ laws marks₁ fresh ho (ho' _ _),
      OState.MarksOnce.bdNext move₁ marks₁ ho (ho' _ _),
      OState.RootsFirst.bdNext inv₁ dat move₁ marks₁, hst.supply⟩
  · rw [List.mem_singleton] at hs'
    subst hs'
    rw [dat.bb_blacks_length, hst.inv.boNorm_blacks_length hb]
  · rw [pow_one, List.map_singleton, List.sum_singleton, ← OState.value_boNorm hst.inv hb laws,
      OState.value_bdNext inv₁ dat move₁ laws marks₁ fresh ho (ho' _ _) hm₁ hm₂]

/-- **Every outer black bigon as transitions** at mark colours below `q` (Lemmas 14.5 and 14.9): listed from its
dart on the shore `L`, with the ends keeping edges or the end `x` detached. -/
theorem bo_moveTransitions (laws : KitLaws Kt letters decs) :
    MoveTransitionsQ Kt (OpenInv Kt letters decs PM)
      fun st d => OuterBigonAt st.S st.C st.OuterP st.markedP d := by
  intro D _ _ st hst d move
  obtain ⟨e, move', hs⟩ : ∃ e, OuterBigonAt st.S st.C st.OuterP st.markedP e ∧ st.C.shore e = false := by
    cases hsd : st.C.shore d
    · exact ⟨d, move, hsd⟩
    · refine ⟨facePerm st.S d, move.next, ?_⟩
      show st.C.shore (st.S.left (st.S.right d)) = false
      rw [st.C.shoreAtVertex, st.C.shoreAcrossEdge, hsd, Bool.not_true]
  by_cases deg_x : st.S.left e = st.S.right (facePerm st.S e)
  · exact bo_transition_detach laws hst move' move'.2.1 hs deg_x
  · obtain ⟨E, hE, hE', sts, δ, hc, hi, hbl, hv⟩ := bo_transition_keep laws hst move' move'.2.1 hs deg_x
    exact ⟨E, hE, hE', sts, δ, hc, hi, hbl, fun m₁ m₂ _ _ => hv m₁ m₂⟩

end Move

end SymPlGH.Decision.Even.Open
