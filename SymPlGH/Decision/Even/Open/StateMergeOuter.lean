module

public import SymPlGH.Decision.Even.Open.StateMergeRegions

/-!
# The outer region and the selector data after the merge of a white bigon

Lemma 14.5, Theorem 42.1 and Theorem 14.10, on the open state: after the merge (`OState.mgNext`)
the outer pieces read the marks as before (`MergeData.mg_pieces_shape`), and the outer darts and the marked vertices
are those of the cut (`MergeData.mg_outer_iff`, `MergeData.mg_marked_iff`), so the selector data pass to the state
after the merge (`MergeData.mg_sel`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Source.Permutation
open SymPlGH.Decision.Even (PlaneMaps)

/-- **The outer reading of a frame read through an embedding** is the outer reading in the larger type. -/
theorem Frame.outerReading_withDarts {D E : Type} (fr : Frame E) (dc : Deco D) (flag : E ↪ D) {right' : E → E}
    {shore' : E → Bool} (hdc : fr.dc = dc.comap flag right' shore') (hr : ∀ e, flag (right' e) = dc.right (flag e)) :
    (fr.withDarts dc flag).outerReading = fr.outerReading := by
  unfold Frame.outerReading Frame.withDarts
  rw [hdc]
  rcases fr.pieces with _ | ⟨P, _ | ⟨P₂, _ | ⟨P₃, rest⟩⟩⟩ <;> simp [Deco.comap_pieceReading dc flag hr]

variable {D : Type} [Fintype D] [DecidableEq D]

section Outer

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {st : OState D} (inv : StateInv Kt letters decs PM st) {pl : MergePlan D} (dat : MergeData st pl)
  (move : BigonAt st.S st.OuterP pl.d)

include inv dat move in
/-- **The outer reading after the merge**, at the original addresses. -/
theorem MergeData.mg_outerReading : (st.mgNext Kt move).frame.outerReading = st.mgOuterReading pl := by
  rw [← dat.frameD_outerReading inv move]
  exact (Frame.outerReading_withDarts _ _ _ (OState.onCut_deco _ _ _) (OState.onCut_mate _ _ _ rfl)).symm

include inv dat move in
/-- The reading of an outer piece after the merge, at the original addresses. -/
theorem MergeData.mg_pieceReading {P : Piece D} (hP : P ∈ st.pieces) :
    (st.mgNext Kt move).deco.pieceReading (P.pullTo (move.cut st.C).flag) = (st.mgDeco pl).pieceReading P := by
  rw [OState.mgNext, OState.onCut_pieceReading _ _ _ rfl]
  cases P with
  | face L =>
      simp only [Piece.pullTo, Piece.map]
      rw [pullList_map_of_surv _ fun x hx => dat.surv_rest_faces inv move
        (.inr (List.mem_append_right _ (mem_facePieces hP))) hx]
      rfl
  | tree m t => rfl

include inv dat in
/-- **The pieces read the marks as before the merge.** -/
theorem MergeData.mg_pieceReading_marks {P : Piece D} (hP : P ∈ st.pieces) (m : ℕ) :
    Sum.inr m ∈ (st.mgDeco pl).pieceReading P ↔ Sum.inr m ∈ st.deco.pieceReading P := by
  cases P with
  | face L =>
      show Sum.inr m ∈ (st.mgDeco pl).reading L ↔ Sum.inr m ∈ st.deco.reading L
      have hL : L ∈ st.whites.map (·.ds) ++ facePieces st.pieces := List.mem_append_right _ (mem_facePieces hP)
      by_cases hz : st.mgKz pl ∈ L
      · obtain ⟨A, B, h₁, h₂⟩ := dat.reading_beyond inv hL hz
        rw [h₁, h₂]
        constructor
        · intro h
          by_contra h'
          exact inr_not_mem_replace h' (inr_not_mem_map_inl _ _) h
        · intro h
          by_contra h'
          exact inr_not_mem_replace h' (inr_not_mem_map_inl _ _) h
      · rw [inv.mgReading_same hL hz]
  | tree m' t => rfl

include inv dat move in
/-- **The outer pieces after the merge read the two marks as before.** -/
theorem MergeData.mg_pieces_shape :
    (∃ P, (st.mgNext Kt move).pieces = [P] ∧ Sum.inr markOne ∈ (st.mgNext Kt move).deco.pieceReading P ∧
      Sum.inr markTwo ∈ (st.mgNext Kt move).deco.pieceReading P) ∨
    ∃ P₁ P₂, (st.mgNext Kt move).pieces = [P₁, P₂] ∧ Sum.inr markOne ∈ (st.mgNext Kt move).deco.pieceReading P₁ ∧
      Sum.inr markTwo ∈ (st.mgNext Kt move).deco.pieceReading P₂ := by
  have hp : (st.mgNext Kt move).pieces = st.pieces.map (Piece.pullTo (move.cut st.C).flag) := rfl
  rcases inv.pieces_shape with ⟨P, h, h₁, h₂⟩ | ⟨P₁, P₂, h, h₁, h₂⟩
  · have hP : P ∈ st.pieces := by rw [h]; exact List.mem_cons_self
    refine .inl ⟨P.pullTo (move.cut st.C).flag, by rw [hp, h]; rfl, ?_, ?_⟩ <;>
      rw [dat.mg_pieceReading inv move hP, dat.mg_pieceReading_marks inv hP]
    · exact h₁
    · exact h₂
  · have hP₁ : P₁ ∈ st.pieces := by rw [h]; exact List.mem_cons_self
    have hP₂ : P₂ ∈ st.pieces := by rw [h]; exact List.mem_cons_of_mem _ List.mem_cons_self
    refine .inr ⟨P₁.pullTo (move.cut st.C).flag, P₂.pullTo (move.cut st.C).flag, by rw [hp, h]; rfl, ?_, ?_⟩
    · rw [dat.mg_pieceReading inv move hP₁, dat.mg_pieceReading_marks inv hP₁]
      exact h₁
    · rw [dat.mg_pieceReading inv move hP₂, dat.mg_pieceReading_marks inv hP₂]
      exact h₂

/-! ### The selector data -/

include inv dat move in
/-- **The outer darts after the merge** are those of the cut. -/
theorem MergeData.mg_outer_iff (e : (move.cut st.C).Dart) :
    (st.mgNext Kt move).OuterP e ↔ (move.cut st.C).outerOf st.OuterP e := by
  rw [BigonAt.outerOf_iff st.C move inv.records (List.mem_append_left _ (List.mem_append_left _ dat.mem_f₁))
    List.mem_cons_self (List.mem_append_left _ (List.mem_append_left _ dat.mem_f₂)) List.mem_cons_self
    (fun _ => Iff.rfl) e]
  change OuterListed (facePieces (st.mgData Kt move).pieces) e ↔ _
  rw [dat.mg_outers_eq inv move]

include inv dat in
/-- The tree of `x` carries the marks it carried, the stack gone. -/
theorem MergeData.marksX (m : ℕ) (hm : m = markOne ∨ m = markTwo) :
    Sum.inr m ∈ (CTree.strip pl.W pl.a pl.b (.copy pl.Tr)).items ↔ Sum.inr m ∈ (st.mgX pl).tree.items := by
  have hk : m ≠ st.cname (st.mgKz pl) := by
    rcases hm with rfl | rfl
    · exact fun h => (inv.cname_mark _ (dat.black_kz inv)).1 h.symm
    · exact fun h => (inv.cname_mark _ (dat.black_kz inv)).2 h.symm
  simp [OState.mgX, CTree.items, CForest.items, items_stackOn, stackA_eq, stackB_eq, hk]

include inv dat in
/-- The tree of `y` carries the marks it carried, the deleted `Q` gone. -/
theorem MergeData.marksY (m : ℕ) (hm : m = markOne ∨ m = markTwo) :
    Sum.inr m ∈ (CTree.copy pl.Ty).items ↔ Sum.inr m ∈ (st.mgY pl).tree.items := by
  have hk : m ≠ st.cname (st.mgKb pl) := by
    rcases hm with rfl | rfl
    · exact fun h => (inv.cname_mark _ (dat.black_kb inv)).1 h.symm
    · exact fun h => (inv.cname_mark _ (dat.black_kb inv)).2 h.symm
  simp [OState.mgY, CTree.items, CForest.items, hk]

include inv dat move in
/-- **A record after the merge carries a mark** exactly when one of its darts is an old marked dart. -/
theorem MergeData.mg_marked_rec {v : VRec (move.cut st.C).Dart} (hv : v ∈ (st.mgNext Kt move).verts) :
    (Sum.inr markOne ∈ v.tree.items ∨ Sum.inr markTwo ∈ v.tree.items) ↔
      ∃ f ∈ v.root :: v.ds, st.markedP ((move.cut st.C).flag f) := by
  have key : ∃ u ∈ st.verts, (∀ f ∈ v.root :: v.ds, (move.cut st.C).flag f ∈ u.root :: u.ds) ∧
      ((Sum.inr markOne ∈ v.tree.items ∨ Sum.inr markTwo ∈ v.tree.items) ↔
        (Sum.inr markOne ∈ u.tree.items ∨ Sum.inr markTwo ∈ u.tree.items)) := by
    rcases dat.mg_vert_cases inv move hv with ⟨hr, hds, htr⟩ | ⟨hr, hds, htr⟩ | ⟨u, hu, hr, hds, htr⟩
    · refine ⟨st.mgX pl, dat.memX, fun f hf => ?_, ?_⟩
      · rcases List.mem_cons.mp hf with h | h
        · rw [h, hr]
          exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
        · have : (move.cut st.C).flag f ∈ pl.dsX := hds ▸ List.mem_map_of_mem h
          exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ this))
      · rw [htr, dat.marksX inv _ (.inl rfl), dat.marksX inv _ (.inr rfl)]
    · refine ⟨st.mgY pl, dat.memY, fun f hf => ?_, ?_⟩
      · rcases List.mem_cons.mp hf with h | h
        · rw [h, hr]
          exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
        · have : (move.cut st.C).flag f ∈ pl.dsY := hds ▸ List.mem_map_of_mem h
          exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ this))
      · rw [htr, dat.marksY inv _ (.inl rfl), dat.marksY inv _ (.inr rfl)]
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
/-- **The marked vertices after the merge** are those of the cut. -/
theorem MergeData.mg_marked_iff (e : (move.cut st.C).Dart) :
    (st.mgNext Kt move).markedP e ↔ (move.cut st.C).MarkedOf st.markedP e := by
  rw [BigonAt.markedOf_iff st.C move inv.records (List.mem_append_left _ (List.mem_append_left _ dat.mem_f₁))
    List.mem_cons_self (List.mem_append_left _ (List.mem_append_left _ dat.mem_f₂)) List.mem_cons_self st.markedP e,
    ← dat.mg_verts_eq inv move]
  constructor
  · rintro ⟨v, hv, he, hm⟩
    exact ⟨(v.root, v.ds), List.mem_map.mpr ⟨v, hv, rfl⟩, List.mem_cons.mpr he, (dat.mg_marked_rec inv move hv).mp hm⟩
  · rintro ⟨p, hp, he, hf⟩
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hp
    exact ⟨v, hv, List.mem_cons.mp he, (dat.mg_marked_rec inv move hv).mpr hf⟩

include inv dat move in
/-- **The selector data after the merge.** -/
theorem MergeData.mg_sel : OpenSelectorData (st.mgNext Kt move).S (st.mgNext Kt move).C (st.mgNext Kt move).OuterP
    (st.mgNext Kt move).markedP := by
  have ho : (st.mgNext Kt move).OuterP = (move.cut st.C).outerOf st.OuterP :=
    funext fun e => propext (dat.mg_outer_iff inv move e)
  have hm : (st.mgNext Kt move).markedP = (move.cut st.C).MarkedOf st.markedP :=
    funext fun e => propext (dat.mg_marked_iff inv move e)
  rw [ho, hm]
  exact BigonAt.cut_data st.C move inv.sel

end Outer

end SymPlGH.Decision.Even.Open
