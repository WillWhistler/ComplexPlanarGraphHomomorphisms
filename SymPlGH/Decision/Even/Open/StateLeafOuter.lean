module

public import SymPlGH.Decision.Even.Open.StateLeafRegions

/-!
# The outer region and the selector data after the move of a folded white petal

Lemmas 14.5 and 14.11 and Theorem 42.1, on the open state: after the move (`OState.lpNext`)
the outer pieces read the marks as before (`LeafData.lp_pieces_shape`), and the outer darts and the marked vertices
are those of the cut of the leaf (`LeafData.lp_outer_iff`, `LeafData.lp_marked_iff`), so the selector data pass to the
state after the move (`LeafData.lp_sel`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Source.Permutation
open SymPlGH.Decision.Even (PlaneMaps)

variable {D : Type} [Fintype D] [DecidableEq D]

section Outer

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {st : OState D} (inv : StateInv Kt letters decs PM st) {pl : LeafPlan D} (dat : LeafData Kt decs st pl)
  (move : LeafAt st.S st.OuterP st.markedP pl.d)

include inv dat move in
/-- **The outer reading after the move**, at the original addresses. -/
theorem LeafData.lp_outerReading : (st.lpNext Kt move).frame.outerReading = st.lpOuterReading pl := by
  rw [← dat.frameD_outerReading inv move]
  exact (Frame.outerReading_withDarts _ _ _ (OState.onCut_deco _ _ _) (OState.onCut_mate _ _ _ rfl)).symm

include inv dat move in
/-- The reading of an outer piece after the move, at the original addresses. -/
theorem LeafData.lp_pieceReading {P : Piece D} (hP : P ∈ st.pieces) :
    (st.lpNext Kt move).deco.pieceReading (P.pullTo (move.cut st.C).flag) = (st.lpDeco pl).pieceReading P := by
  rw [OState.lpNext, OState.onCut_pieceReading _ _ _ rfl]
  cases P with
  | face L =>
      simp only [Piece.pullTo, Piece.map]
      rw [pullList_map_of_surv _ fun x hx => dat.surv_restFaces inv move
        (List.mem_append_right _ (mem_facePieces hP)) hx]
      rfl
  | tree m t => rfl

include inv dat in
/-- **The pieces read the marks as before the move.** -/
theorem LeafData.lp_pieceReading_marks {P : Piece D} (hP : P ∈ st.pieces) (m : ℕ) :
    Sum.inr m ∈ (st.lpDeco pl).pieceReading P ↔ Sum.inr m ∈ st.deco.pieceReading P := by
  cases P with
  | face L =>
      show Sum.inr m ∈ (st.lpDeco pl).reading L ↔ Sum.inr m ∈ st.deco.reading L
      have hL : L ∈ st.whites.map (·.ds) ++ facePieces st.pieces := List.mem_append_right _ (mem_facePieces hP)
      by_cases hk : st.lpKi pl ∈ L
      · obtain ⟨A, B, h₁, h₂⟩ := dat.reading_beyond inv hL hk
        rw [h₁, h₂]
        constructor
        · intro h
          by_contra h'
          exact inr_not_mem_replace h' (inr_not_mem_map_inl _ _) h
        · intro h
          by_contra h'
          exact inr_not_mem_replace h' (inr_not_mem_map_inl _ _) h
      · rw [inv.lpReading_same hL hk]
  | tree m' t => rfl

include inv dat move in
/-- **The outer pieces after the move read the two marks as before.** -/
theorem LeafData.lp_pieces_shape :
    (∃ P, (st.lpNext Kt move).pieces = [P] ∧ Sum.inr markOne ∈ (st.lpNext Kt move).deco.pieceReading P ∧
      Sum.inr markTwo ∈ (st.lpNext Kt move).deco.pieceReading P) ∨
    ∃ P₁ P₂, (st.lpNext Kt move).pieces = [P₁, P₂] ∧ Sum.inr markOne ∈ (st.lpNext Kt move).deco.pieceReading P₁ ∧
      Sum.inr markTwo ∈ (st.lpNext Kt move).deco.pieceReading P₂ := by
  have hp : (st.lpNext Kt move).pieces = st.pieces.map (Piece.pullTo (move.cut st.C).flag) := rfl
  rcases inv.pieces_shape with ⟨P, h, h₁, h₂⟩ | ⟨P₁, P₂, h, h₁, h₂⟩
  · have hP : P ∈ st.pieces := by rw [h]; exact List.mem_cons_self
    refine .inl ⟨P.pullTo (move.cut st.C).flag, by rw [hp, h]; rfl, ?_, ?_⟩ <;>
      rw [dat.lp_pieceReading inv move hP, dat.lp_pieceReading_marks inv hP]
    · exact h₁
    · exact h₂
  · have hP₁ : P₁ ∈ st.pieces := by rw [h]; exact List.mem_cons_self
    have hP₂ : P₂ ∈ st.pieces := by rw [h]; exact List.mem_cons_of_mem _ List.mem_cons_self
    refine .inr ⟨P₁.pullTo (move.cut st.C).flag, P₂.pullTo (move.cut st.C).flag, by rw [hp, h]; rfl, ?_, ?_⟩
    · rw [dat.lp_pieceReading inv move hP₁, dat.lp_pieceReading_marks inv hP₁]
      exact h₁
    · rw [dat.lp_pieceReading inv move hP₂, dat.lp_pieceReading_marks inv hP₂]
      exact h₂

/-! ### The selector data -/

include inv dat move in
/-- **The outer darts after the move** are those of the cut. -/
theorem LeafData.lp_outer_iff (e : (move.cut st.C).Dart) :
    (st.lpNext Kt move).OuterP e ↔ (move.cut st.C).outerOf st.OuterP e := by
  rw [LeafAt.outerOf_iff st.C move inv.records (fun _ => Iff.rfl) e]
  change OuterListed (facePieces (st.lpData Kt move).pieces) e ↔ _
  rw [dat.lp_outers_eq inv move]

include inv dat in
/-- The tree of the hub carries the marks it carried, the stack gone and the decoder in. -/
theorem LeafData.marks_h (m : ℕ) (hm : m = markOne ∨ m = markTwo) :
    Sum.inr m ∈ (CTree.copy (CForest.ofList (pl.Tdec ++ pl.Th))).items ↔ Sum.inr m ∈ (st.lpH pl).tree.items := by
  have hk : m ≠ st.cname (st.lpKi pl) := by
    rcases hm with rfl | rfl
    · exact fun h => (inv.cname_mark _ (dat.black_ki inv)).1 h.symm
    · exact fun h => (inv.cname_mark _ (dat.black_ki inv)).2 h.symm
  have e₁ : (CTree.copy (CForest.ofList (pl.Tdec ++ pl.Th))).items =
      pl.n.map Sum.inl ++ (CForest.ofList pl.Th).items := by
    simp only [CTree.items, CForest.items_ofList, List.flatMap_append, (dat.tdec_facts (letters := letters)).1]
  have e₂ : (st.lpH pl).tree.items = (stackFirst pl.ps).map Sum.inl ++ (Sum.inr (st.cname (st.lpKi pl)) ::
      ((stackSecond pl.ps).map Sum.inl ++ (CForest.ofList pl.Th).items)) := by
    simp only [OState.lpH, CTree.items, CForest.ofList, CForest.items, items_stackOn, stackA_eq, stackB_eq,
      List.append_assoc, List.cons_append, List.nil_append]
  rw [e₁, e₂]
  simp only [List.mem_append, List.mem_cons, Sum.inr.injEq, hk, false_or]
  constructor
  · rintro (h | h)
    · exact absurd h (inr_not_mem_map_inl _ _)
    · exact .inr (.inr h)
  · rintro (h | h | h)
    · exact absurd h (inr_not_mem_map_inl _ _)
    · exact absurd h (inr_not_mem_map_inl _ _)
    · exact .inr h

include inv dat move in
/-- **A record after the move carries a mark** exactly when one of its darts is an old marked dart. -/
theorem LeafData.lp_marked_rec {v : VRec (move.cut st.C).Dart} (hv : v ∈ (st.lpNext Kt move).verts) :
    (Sum.inr markOne ∈ v.tree.items ∨ Sum.inr markTwo ∈ v.tree.items) ↔
      ∃ f ∈ v.root :: v.ds, st.markedP ((move.cut st.C).flag f) := by
  have key : ∃ u ∈ st.verts, (∀ f ∈ v.root :: v.ds, (move.cut st.C).flag f ∈ u.root :: u.ds) ∧
      ((Sum.inr markOne ∈ v.tree.items ∨ Sum.inr markTwo ∈ v.tree.items) ↔
        (Sum.inr markOne ∈ u.tree.items ∨ Sum.inr markTwo ∈ u.tree.items)) := by
    rcases dat.lp_vert_cases inv move hv with ⟨hr, hds, htr⟩ | ⟨u, hu, hr, hds, htr⟩
    · refine ⟨st.lpH pl, dat.mem_h, fun f hf => ?_, ?_⟩
      · rcases List.mem_cons.mp hf with h | h
        · rw [h, hr]
          exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
        · have : (move.cut st.C).flag f ∈ pl.dsH := hds ▸ List.mem_map_of_mem h
          exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ this))
      · rw [htr, dat.marks_h inv _ (.inl rfl), dat.marks_h inv _ (.inr rfl)]
    · refine ⟨u, dat.memRest hu, fun f hf => ?_, by rw [htr]⟩
      rcases List.mem_cons.mp hf with h | h
      · rw [h, hr]
        exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (hds ▸ List.mem_map_of_mem h)
  obtain ⟨u, hu, hd, hm⟩ := key
  rw [hm]
  constructor
  · intro h
    exact ⟨v.root, List.mem_cons_self, u, hu, List.mem_cons.mp (hd v.root List.mem_cons_self), h⟩
  · rintro ⟨f, hf, u', hu', hfu', hm'⟩
    have := inv.record_unique _ hu' _ hu (decide_eq_true (List.mem_cons.mpr hfu')) (decide_eq_true (hd f hf))
    rw [this] at hm'
    exact hm'

include inv dat move in
/-- **The marked vertices after the move** are those of the cut. -/
theorem LeafData.lp_marked_iff (e : (move.cut st.C).Dart) :
    (st.lpNext Kt move).markedP e ↔ (move.cut st.C).MarkedOf st.markedP e := by
  rw [LeafAt.markedOf_iff st.C move inv.records e, ← dat.lp_verts_eq inv move]
  constructor
  · rintro ⟨v, hv, he, hm⟩
    exact ⟨(v.root, v.ds), List.mem_map.mpr ⟨v, hv, rfl⟩, List.mem_cons.mpr he, (dat.lp_marked_rec inv move hv).mp hm⟩
  · rintro ⟨p, hp, he, hf⟩
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hp
    exact ⟨v, hv, List.mem_cons.mp he, (dat.lp_marked_rec inv move hv).mpr hf⟩

include inv dat move in
/-- **The selector data after the move.** -/
theorem LeafData.lp_sel : OpenSelectorData (st.lpNext Kt move).S (st.lpNext Kt move).C (st.lpNext Kt move).OuterP
    (st.lpNext Kt move).markedP := by
  have ho : (st.lpNext Kt move).OuterP = (move.cut st.C).outerOf st.OuterP :=
    funext fun e => propext (dat.lp_outer_iff inv move e)
  have hm : (st.lpNext Kt move).markedP = (move.cut st.C).MarkedOf st.markedP :=
    funext fun e => propext (dat.lp_marked_iff inv move e)
  rw [ho, hm]
  exact LeafAt.cut_data st.C move inv.sel

end Outer

end SymPlGH.Decision.Even.Open
