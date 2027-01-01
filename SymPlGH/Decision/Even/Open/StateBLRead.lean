module

public import SymPlGH.Decision.Even.Open.StateBLRegion

/-!
# The face of the retired tree of a black leaf petal

Lemma 14.9 and Theorem 42.1: the white face `W` on the other side of `u`, listed from the
mate of the dart `blU` of `u` in the bigon, then the corner `blR` of `u`, then its run `w :: L`. Before the move it
reads the entries of the run, the fringes of the hub's dart of the bigon, the block `blK` (the white corner of `u` and
the fringes of its edge) and the white corner `blH` of the hub; after the move the run reads the same entries, the
fringes of the hub's dart of the bigon, the new legs of the graft at the hub and `blH`
(`BLBase.bl_readings`, `BLBase.bl_reading_legs`). The new map of `W` is plane (`BLBase.blMap_mem`, by
`retire_closed_mem`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Source.Permutation
open SymPlGH.Decision.Even (PlaneMaps)

/-- The pairs of a run are pairs of the run extended. -/
theorem mem_pairsOf_append {D : Type} : ∀ {p : D} {L₁ : List D} (L₂ : List D) {pr : D × D},
    pr ∈ pairsOf p L₁ → pr ∈ pairsOf p (L₁ ++ L₂)
  | _, [], _, _, h => absurd h List.not_mem_nil
  | _, _ :: _, L₂, _, h => by
      simp only [pairsOf, List.cons_append, List.mem_cons] at h ⊢
      rcases h with h | h
      · exact .inl h
      · exact .inr (mem_pairsOf_append L₂ h)

variable {D : Type} [Fintype D] [DecidableEq D]

/-- **The legs of `W` before the block**: the entries of its run from the corner of `u`, and the fringe legs of the
hub's dart of the bigon. -/
def OState.blP (st : OState D) (pl : BBPlan D) (s : Bool) (w : D) (L : List D) : List ℕ :=
  itemLegs (st.deco.chain (st.blR pl s) (w :: L)) ++ intervalLegs (st.fringes (st.S.right (st.blR pl s)))

section Faces

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {st : OState D} (inv : StateInv Kt letters decs PM st)

include inv in
/-- **A face reading a fringe leg of a dart holds its mate.** -/
theorem StateInv.fringe_leg_face {e : D} (he : e ∈ st.blacks.flatten) {n : ℕ} (hn : n ∈ st.deco.fringeLegs e)
    {L : List D} (hL : L ∈ st.whites.map (·.ds) ++ facePieces st.pieces) (hr : Sum.inl n ∈ st.deco.reading L) :
    st.S.right e ∈ L := by
  obtain ⟨cyc, col⟩ := inv.white_face hL
  obtain ⟨w, hw, w', hw', hx⟩ := Deco.mem_reading hr
  unfold Deco.entry at hx
  rcases List.mem_append.mp hx with h | h
  · obtain ⟨m, hm, e'⟩ := List.mem_map.mp h
    rw [Sum.inl.inj e'] at hm
    have := inv.fringe_legs_ok.2 _ (inv.right_mem_blacks hL hw) e he n hm hn
    rw [← this, st.C.pairInvolutive]
    exact hw
  · exact (inv.seg_leg_not_fringe (inv.right_white cyc col hw').1 h he hn).elim

end Faces

/-! ### The readings of `W` -/

section Read

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {st : OState D} (inv : StateInv Kt letters decs PM st) {pl : BBPlan D} {s : Bool} (dat : BLBase st pl s)

/-- The mate of the dart of `u` and the corner of `u` are the corners of the bigon at its far ends. -/
theorem OState.bl_re_iff (st : OState D) (pl : BBPlan D) (s : Bool) (z : D) :
    (z = st.bbRe₁ pl ∨ z = st.bbRe₂ pl) ↔ (z = st.S.right (st.blU pl s) ∨ z = st.blR pl s) := by
  rw [st.right_blU]
  cases s
  · simp only [OState.blR, Bool.false_eq_true, ↓reduceIte]
  · simp only [OState.blR, ↓reduceIte]
    exact or_comm

include inv dat in
/-- **The readings of `W` before and after the move**, item by item. -/
theorem BLBase.bl_readings {w : D} {L : List D}
    (cyc : IsCycleList (facePerm st.S) (st.S.right (st.blU pl s) :: st.blR pl s :: w :: L)) :
    st.deco.reading (st.S.right (st.blU pl s) :: st.blR pl s :: w :: L) =
      st.deco.chain (st.blR pl s) (w :: L) ++ (st.deco.fringeLegs (st.S.right (st.blR pl s))).map Sum.inl ++
        (st.seg (st.blU pl s) ++ (st.deco.fringeLegs (st.blU pl s)).map Sum.inl) ++ st.seg (st.blH pl s) ∧
    (st.bbDeco pl Kt).reading (w :: L) =
      st.deco.chain (st.blR pl s) (w :: L) ++ (st.blGh pl Kt s).items ++ st.seg (st.blH pl s) := by
  -- the last dart of the run turns into the white corner `blH`
  have cyc₁ : IsCycleList (facePerm st.S) (st.blR pl s :: (w :: L) ++ [st.S.right (st.blU pl s)]) := by
    have := cyc.rotate 1
    simpa using this
  have hlast : st.S.right ((w :: L).getLast (List.cons_ne_nil _ _)) = st.blH pl s := by
    have h := cyc₁.run_last
    rw [List.getLast_cons (List.cons_ne_nil _ _)] at h
    show _ = st.S.left⁻¹ (st.S.right (st.blU pl s))
    rw [← h]
    simp [facePerm]
  -- the pairs of the run are steps of the face walk, away from the far ends of the bigon
  have cyc₂ : IsCycleList (facePerm st.S) (w :: (L ++ [st.S.right (st.blU pl s)]) ++ [st.blR pl s]) := by
    have := cyc.rotate 2
    simpa using this
  have nd := cyc.nodup
  simp only [List.nodup_cons, List.mem_cons, not_or] at nd
  have off : ∀ z ∈ L, z ≠ st.bbRe₁ pl ∧ z ≠ st.bbRe₂ pl := fun z hz => by
    have h₁ : z ≠ st.S.right (st.blU pl s) := fun e => nd.1.2.2 (e ▸ hz)
    have h₂ : z ≠ st.blR pl s := fun e => nd.2.1.2 (e ▸ hz)
    exact ⟨fun e => ((st.bl_re_iff pl s z).mp (.inl e)).elim h₁ h₂,
      fun e => ((st.bl_re_iff pl s z).mp (.inr e)).elim h₁ h₂⟩
  refine ⟨?_, ?_⟩
  · rw [lp_reading_old st.deco (e₁ := st.blU pl s) (e₂ := st.S.right (st.blR pl s)) L
      (st.C.pairInvolutive (st.blU pl s)) rfl hlast]
    simp only [List.append_assoc]
    rfl
  · rw [Deco.reading_cons]
    have hch : (st.bbDeco pl Kt).chain w L = st.deco.chain w L := by
      refine Deco.chain_congr_pairs st.deco (st.bbDeco pl Kt) w L fun pr hpr => ?_
      have hm := mem_pairsOf_fst hpr
      show (st.deco.fringeLegs (st.S.right pr.1)).map Sum.inl ++ st.bbSeg pl Kt (st.S.right pr.2) =
        (st.deco.fringeLegs (st.S.right pr.1)).map Sum.inl ++ st.seg (st.S.right pr.2)
      rw [OState.bbSeg_off st pl Kt (cyc₂.run_pairs pr (mem_pairsOf_append _ hpr)) (off _ hm).1 (off _ hm).2]
    have hg : L.getLast?.getD w = (w :: L).getLast (List.cons_ne_nil _ _) := by
      cases L with
      | nil => rfl
      | cons a L' => simp [List.getLast?_eq_some_getLast (List.cons_ne_nil a L')]
    have hent : (st.bbDeco pl Kt).entry w (L.getLast?.getD w) =
        (st.deco.fringeLegs (st.S.right w)).map Sum.inl ++ st.bbSeg pl Kt (st.blH pl s) := by
      show (st.deco.fringeLegs (st.S.right w)).map Sum.inl ++ st.bbSeg pl Kt (st.S.right (L.getLast?.getD w)) = _
      rw [hg, hlast]
    rw [hch, hent, dat.bbSeg_blH inv, Deco.chain_cons]
    simp only [Deco.entry, List.append_assoc]
    rfl

include inv dat in
/-- **The legs read by `W` before and after the move**: those before the block, the block or the new legs of the graft
at the hub, and those of `blH`. -/
theorem BLBase.bl_reading_legs (fresh : BBFresh Kt st pl) {w : D} {L : List D}
    (cyc : IsCycleList (facePerm st.S) (st.S.right (st.blU pl s) :: st.blR pl s :: w :: L)) :
    itemLegs (st.deco.reading (st.S.right (st.blU pl s) :: st.blR pl s :: w :: L)) =
      st.blP pl s w L ++ st.blK pl s ++ itemLegs (st.seg (st.blH pl s)) ∧
    itemLegs ((st.bbDeco pl Kt).reading (w :: L)) =
      st.blP pl s w L ++ pl.blC₁ s ++ (pl.blC₂ s).reverse ++ itemLegs (st.seg (st.blH pl s)) := by
  obtain ⟨r₁, r₂⟩ := dat.bl_readings inv (Kt := Kt) cyc
  refine ⟨?_, ?_⟩
  · rw [r₁]
    simp only [itemLegs_append, itemLegs_map_inl, OState.blP, OState.blK, Deco.fringeLegs, List.append_assoc]
    rfl
  · have il : itemLegs (st.blGh pl Kt s).items = (st.blGh pl Kt s).legs := (CTree.legs_eq_items _).symm
    rw [r₂, itemLegs_append, itemLegs_append, il, dat.legs_gh inv fresh]
    simp only [OState.blP, List.append_assoc]

include inv dat in
/-- **The new map of `W` is plane** (`retire_closed_mem`): the closed tree of `u` retired into a plane map of the
reading of `W`. -/
theorem BLBase.blMap_mem (laws : KitLaws Kt letters decs) (hcl : ClosedPlane Kt letters decs PM)
    (fresh : BBFresh Kt st pl) (hm : ¬ st.markedP (st.blU pl s)) {P S : List ℕ} {R : List ℕ → ℂ}
    (hR : PM.mem (st.legWord (P ++ st.blK pl s ++ S)) R) :
    PM.mem (st.legWord (P ++ pl.blC₁ s ++ (pl.blC₂ s).reverse ++ S)) (st.blMap pl Kt s R P.length) :=
  retire_closed_mem hcl s st.ltr P (st.blK pl s) S (pl.blC₁ s) (pl.blC₂ s) (pl.blD₁ s) (pl.blD₂ s) hR (dat.ok_u inv)
    (dat.okG inv laws fresh) (dat.leavesU inv hm) (BLBase.leaves_g inv) (dat.legs_closed inv fresh)
    (dat.blKc_nodup inv fresh) (fresh.letters_c₁ s) (fresh.letters_c₂ s)

end Read

end SymPlGH.Decision.Even.Open
