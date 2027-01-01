module

public import SymPlGH.Paper.Section14RecordMoveShadedLeafHubValue

/-!
# The state after the final digon, summed over the colours of the marks (Lemma 14.9(b), proof of Lemma 14.23)

After the final digon the library's state has no darts: no vertices, no black or inner white faces and no corner
names, and its one outer piece is the tree of the hub re-rooted at its mark with the graft at `P_x`. So its value is
the sum over the legs of that tree of the tree at the colour of its mark times the outer map at the outer reading
(`SlAt.lyd_next_value`). Summed over the colours of the two marks, the detached tree is the tree of `x` with its marks
made trivial, closed with the graft at `x` (`sum_marks_val`, `SlAt.lyd_next_sum`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Source
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Paper.Section14OpenUnmarked

/-! ## Sums -/

theorem sumVars_finset_sum_sl (range : ℕ → ℕ) (ns : List ℕ) (base : ℕ → ℕ) {ι : Type} (s : Finset ι)
    (F : ι → (ℕ → ℕ) → ℂ) :
    sumVars range ns (fun ℓ => ∑ i ∈ s, F i ℓ) base = ∑ i ∈ s, sumVars range ns (F i) base := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using sumVars_zero_sl range ns base
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [sumVars_add, ih]

/-- **A tree whose leaves are the two marks, summed over their colours**, is the tree with its marks made trivial. -/
theorem sum_marks_val (K₀ : StrandKit) (T : CTree) (h₁ : markOne ∈ T.leaves) (h₂ : markTwo ∈ T.leaves)
    (hnd : T.leaves.Nodup) (hall : ∀ k ∈ T.leaves, k = markOne ∨ k = markTwo) (c : ℕ) (hc : c < K₀.q)
    (κ ℓ : ℕ → ℕ) :
    ∑ a : Fin K₀.q, ∑ b : Fin K₀.q, T.val K₀ c (markBase a.val b.val) ℓ = T.stripMarks.val K₀ c κ ℓ := by
  have h12 : markOne ≠ markTwo := by decide
  have hl₁ := leaves_substAt_nil markOne T
  have hm₂ : markTwo ∈ (T.substAt markOne (.copy .nil)).leaves := by
    rw [hl₁]; exact List.mem_flatMap.mpr ⟨markTwo, h₂, by simp [h12.symm]⟩
  have hnd₁ : (T.substAt markOne (.copy .nil)).leaves.Nodup := by
    rw [hl₁]; exact (flatMap_ite_sublist markOne T.leaves).nodup hnd
  have hnil : ∀ (p : ℕ) (κ' : ℕ → ℕ), (CTree.copy .nil).val K₀ p κ' ℓ = 1 := fun _ _ => rfl
  symm
  unfold CTree.stripMarks
  rw [CTree.val_substAt markTwo (.copy .nil) (by simp [CTree.leaves, CForest.leaves]) _ hm₂ hnd₁ c hc κ ℓ]
  simp only [hnil, mul_one]
  have e : ∀ b : Fin K₀.q, (T.substAt markOne (.copy .nil)).val K₀ c (Function.update κ markTwo b.val) ℓ =
      ∑ a : Fin K₀.q, T.val K₀ c (markBase a.val b.val) ℓ := by
    intro b
    rw [CTree.val_substAt markOne (.copy .nil) (by simp [CTree.leaves, CForest.leaves]) T h₁ hnd c hc _ ℓ]
    simp only [hnil, mul_one]
    refine Finset.sum_congr rfl fun a _ => CTree.val_congr_colours T c ℓ fun k hk => ?_
    rcases hall k hk with rfl | rfl
    · simp [markBase]
    · rw [Function.update_of_ne h12.symm, Function.update_self]
      simp [markBase, h12.symm]
  rw [Finset.sum_congr rfl fun b _ => e b, Finset.sum_comm]


/-- **The legs of the detached tree** are those of the tree of `x` and of the graft at `x`. -/
theorem lyd_bdTree_legs {D : Type} [Fintype D] [DecidableEq D] {Kt : OpenKit} {letters : List ℕ}
    {decs : Bool → List ℕ} {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {S₀ : OState D}
    (inv : StateInv Kt letters decs PM S₀) {pl : BBPlan D} (dat : LYDCore S₀ pl)
    (hm : ¬ S₀.markedP (S₀.blU pl true)) :
    (S₀.bdTree pl Kt).legs.Perm (pl.Tx.legs ++ (S₀.bbXg pl Kt).legs) := by
  obtain ⟨P, Q, hPQ, -, -⟩ := dat.seg_x_split inv hm
  obtain ⟨-, hnd, hnx, -⟩ := dat.leaves_x inv hm
  rw [← OState.itemLegs_items, ← OState.itemLegs_items pl.Tx, ← OState.itemLegs_items (S₀.bbXg pl Kt), OState.bdTree,
    CTree.items_detach (by rw [dat.itemsX inv, hPQ]) hnd hnx, dat.itemsX inv, hPQ]
  simp only [SymPlGH.Decision.Even.Open.itemLegs_append]
  have e : itemLegs (Sum.inr (S₀.bdMark pl) :: Q) = itemLegs Q := rfl
  rw [e]
  exact (List.perm_append_comm.trans (by rw [List.append_assoc])).trans (List.Perm.refl _)

/-! ## The state after the final digon -/

section Lyd

variable {D : Type} [Fintype D] [DecidableEq D] {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {st : OState D}
  (hu : UInv Kt letters decs PM st) {ds : List D} (hp : st.pieces = [.face ds]) {c : D}
  (spot : LiftSpot st ds c)

/-- **The value of a state without darts whose one outer piece is a tree**: the sum over the legs of the tree of the
tree at the colour of its mark times the outer map at the outer reading. -/
theorem value_tree_end {E : Type} [Fintype E] [DecidableEq E] [IsEmpty E] {s : OState E}
    (inv : StateInv Kt letters decs PM s) {m : ℕ} {t : CTree} (hP : s.pieces = [.tree m t]) (m₁ m₂ : ℕ) :
    s.value Kt m₁ m₂ = sumVars (fun n => Kt.dim (s.ltr n).1) t.legs (fun ℓ =>
      t.val (Kt.strand false) (markBase m₁ m₂ m) (markBase m₁ m₂) ℓ *
        s.outerMap ((itemLegs s.frame.outerReading).map ℓ)) (fun _ => 0) := by
  have hv : s.verts = [] := by
    cases h : s.verts with
    | nil => rfl
    | cons v _ => exact (IsEmpty.false v.root).elim
  have hb : s.blacks = [] := s.blacks_nil inv
  have hw : s.whites = [] := by
    cases h : s.whites with
    | nil => rfl
    | cons w _ =>
      have hL := (inv.records.whiteCycle w.ds (by rw [h]; exact List.mem_map_of_mem List.mem_cons_self)).1
      cases hds : w.ds with
      | nil => exact absurd hds hL.1
      | cons x _ => exact (IsEmpty.false x).elim
  have hc : s.corners = [] := by
    have := inv.corners
    rw [hb] at this
    exact List.perm_nil.mp this
  have hval : s.value Kt m₁ m₂ = sumVars (fun n => Kt.dim (s.ltr n).1) s.legs (fun ℓ =>
      (s.pieces.map fun P => pieceVal Kt P (markBase m₁ m₂) ℓ).prod *
        s.outerMap ((itemLegs s.frame.outerReading).map ℓ)) (fun _ => 0) := by
    simp only [OState.value, Frame.value, Frame.integrand, Frame.vertexProd, Frame.hostProd, Frame.regionProd,
      Frame.outerVal]
    simp only [OState.frame, hc, hv, hb, hw, sumVars, List.map_nil, List.prod_nil, one_mul]
    rfl
  have hlegs : ((treePieces s.pieces).flatMap CTree.legs).Perm s.legs := by
    have := inv.legs_obj
    simp only [OState.objLegs, hv, hb, List.flatMap_nil, List.flatten_nil, List.nil_append] at this
    exact this
  rw [hP] at hlegs
  simp only [treePieces, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hlegs
  rw [hval, sumVars_perm _ hlegs.symm inv.legs_nodup]
  simp only [hP, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, pieceVal]

include hu hp spot in
/-- **The value of the state after the final digon**: the sum over the legs of the detached tree of the tree at the
colour of its mark times the outer map at the outer reading. -/
theorem lyd_next_value (laws : KitLaws Kt letters decs) (hcl : ClosedPlane Kt letters decs PM) {d : D}
    (hb : st.C.faceColour d = true) (move : LeafAt st.S st.OuterP (fun _ => False) d)
    (hcd : ¬ st.S.left.SameCycle c d) {pl : BBPlan D} (dat : LYDCore ((st.liftAt c).blNorm d true) pl)
    (fresh : BBFresh Kt ((st.liftAt c).blNorm d true) pl)
    (move₁ : LeafAt ((st.liftAt c).blNorm d true).S ((st.liftAt c).blNorm d true).OuterP
      ((st.liftAt c).blNorm d true).markedP (((st.liftAt c).blNorm d true).blU pl true)) (m₁ m₂ : ℕ) :
    (((st.liftAt c).blNorm d true).lydNext Kt move₁).value Kt m₁ m₂ =
      sumVars (fun n => Kt.dim ((((st.liftAt c).blNorm d true).lydNext Kt move₁).ltr n).1)
        (((st.liftAt c).blNorm d true).bdTree pl Kt).legs (fun ℓ =>
          (((st.liftAt c).blNorm d true).bdTree pl Kt).val (Kt.strand false)
            (markBase m₁ m₂ (((st.liftAt c).blNorm d true).bdMark pl)) (markBase m₁ m₂) ℓ *
          (((st.liftAt c).blNorm d true).lydNext Kt move₁).outerMap
            ((itemLegs (((st.liftAt c).blNorm d true).lydNext Kt move₁).frame.outerReading).map ℓ))
        (fun _ => 0) := by
  obtain ⟨hst', -, -⟩ := spot.blNorm_inv hu hp laws true hb move hcd
  have hs := hst'.lydNext dat move₁ laws hcl fresh
  obtain ⟨hE, -⟩ := lyd_unmarked hu hp spot laws hcl hb move hcd dat fresh move₁
  have hone : ∃ ds₀, ((st.liftAt c).blNorm d true).pieces = [.face ds₀] := by
    rw [blNorm_pieces_lift, hp, pieces_rotateBy_face]
    exact ⟨_, rfl⟩
  have hP : (((st.liftAt c).blNorm d true).lydNext Kt move₁).pieces =
      [Piece.tree (((st.liftAt c).blNorm d true).bdMark pl) (((st.liftAt c).blNorm d true).bdTree pl Kt)] := by
    rcases dat.pieces_cases hst'.inv with ⟨h, -, -⟩ | ⟨P₂, h, -⟩ | ⟨P₁, h, -⟩
    · show (((st.liftAt c).blNorm d true).lydPieces pl Kt).map (Piece.pullTo _) = _
      unfold OState.lydPieces
      rw [h, List.flatMap_cons, Piece.splitFace_self]
      rfl
    · obtain ⟨ds₀, hd₀⟩ := hone; rw [hd₀] at h; simp at h
    · obtain ⟨ds₀, hd₀⟩ := hone; rw [hd₀] at h; simp at h
  haveI := hE
  exact value_tree_end hs.inv hP m₁ m₂

include hu hp spot in
/-- **The state after the final digon summed over the colours of the marks**: the sum over the legs of the detached
tree of the tree of `x` with its marks made trivial, closed with the graft at `x`, times the outer map at the outer
reading. -/
theorem lyd_next_sum (laws : KitLaws Kt letters decs) (hcl : ClosedPlane Kt letters decs PM) {d : D}
    (hb : st.C.faceColour d = true) (move : LeafAt st.S st.OuterP (fun _ => False) d)
    (hcd : ¬ st.S.left.SameCycle c d) {pl : BBPlan D} (dat : LYDCore ((st.liftAt c).blNorm d true) pl)
    (fresh : BBFresh Kt ((st.liftAt c).blNorm d true) pl)
    (move₁ : LeafAt ((st.liftAt c).blNorm d true).S ((st.liftAt c).blNorm d true).OuterP
      ((st.liftAt c).blNorm d true).markedP (((st.liftAt c).blNorm d true).blU pl true)) :
    ∑ a : Fin Kt.q, ∑ b : Fin Kt.q, (((st.liftAt c).blNorm d true).lydNext Kt move₁).value Kt a.val b.val =
      sumVars (fun n => Kt.dim ((((st.liftAt c).blNorm d true).lydNext Kt move₁).ltr n).1)
        (((st.liftAt c).blNorm d true).bdTree pl Kt).legs (fun ℓ =>
          (∑ q : Fin Kt.q, pl.Tx.stripMarks.val (Kt.strand false) q.val (fun _ => 0) ℓ *
            (((st.liftAt c).blNorm d true).bbXg pl Kt).val (Kt.strand false) q.val (fun _ => 0) ℓ) *
          (((st.liftAt c).blNorm d true).lydNext Kt move₁).outerMap
            ((itemLegs (((st.liftAt c).blNorm d true).lydNext Kt move₁).frame.outerReading).map ℓ))
        (fun _ => 0) := by
  obtain ⟨hst', -, -⟩ := spot.blNorm_inv hu hp laws true hb move hcd
  have inv₀ := hst'.inv
  have hm : ¬ ((st.liftAt c).blNorm d true).markedP (((st.liftAt c).blNorm d true).blU pl true) := move₁.2.1
  -- the tree of `x`: its leaves are the two marks
  have hTl : pl.Tx.leaves = itemRights (((st.liftAt c).blNorm d true).seg pl.e₁) := by
    rw [CTree.leaves_eq_items, dat.itemsX inv₀]; rfl
  have hone : ∃ ds₀, ((st.liftAt c).blNorm d true).pieces = [.face ds₀] := by
    rw [blNorm_pieces_lift, hp, pieces_rotateBy_face]
    exact ⟨_, rfl⟩
  obtain ⟨h₁, h₂⟩ : markOne ∈ pl.Tx.leaves ∧ markTwo ∈ pl.Tx.leaves := by
    rcases dat.pieces_cases inv₀ with ⟨-, hm₁, hm₂⟩ | ⟨P₂, h, -⟩ | ⟨P₁, h, -⟩
    · rw [hTl]
      exact ⟨mem_itemRights.mpr (dat.marks_W inv₀ hm hm₁), mem_itemRights.mpr (dat.marks_W inv₀ hm hm₂)⟩
    · obtain ⟨ds₀, hd₀⟩ := hone; rw [hd₀] at h; simp at h
    · obtain ⟨ds₀, hd₀⟩ := hone; rw [hd₀] at h; simp at h
  obtain ⟨hmx, hnd, hnx, -⟩ := dat.leaves_x inv₀ hm
  have hall : ∀ k ∈ pl.Tx.leaves, k = markOne ∨ k = markTwo := fun k hk => by
    rw [hTl] at hk; exact dat.rights_x_marks inv₀ (mem_itemRights.mp hk)
  have hTok := inv₀.tree_ok _ dat.memX
  rw [show ((st.liftAt c).blNorm d true).C.shore (((st.liftAt c).blNorm d true).bbRe₂ pl) = false from dat.toBBBase.shore_re₂ inv₀] at hTok
  have hXl : (((st.liftAt c).blNorm d true).bbXg pl Kt).leaves = [] := (inv₀.bb_graft_leaves (pl := pl) (Kt := Kt)).1
  -- the detached tree summed over the colours of the marks
  have key : ∀ ℓ : ℕ → ℕ, ∑ a : Fin Kt.q, ∑ b : Fin Kt.q,
      (((st.liftAt c).blNorm d true).bdTree pl Kt).val (Kt.strand false) (markBase a.val b.val (((st.liftAt c).blNorm d true).bdMark pl)) (markBase a.val b.val) ℓ =
      ∑ q : Fin Kt.q, pl.Tx.stripMarks.val (Kt.strand false) q.val (fun _ => 0) ℓ *
        (((st.liftAt c).blNorm d true).bbXg pl Kt).val (Kt.strand false) q.val (fun _ => 0) ℓ := by
    intro ℓ
    have hd : ∀ a b : Fin Kt.q, (((st.liftAt c).blNorm d true).bdTree pl Kt).val (Kt.strand false) (markBase a.val b.val (((st.liftAt c).blNorm d true).bdMark pl))
        (markBase a.val b.val) ℓ = ∑ q : Fin Kt.q, pl.Tx.val (Kt.strand false) q.val (markBase a.val b.val) ℓ *
          (((st.liftAt c).blNorm d true).bbXg pl Kt).val (Kt.strand false) q.val (fun _ => 0) ℓ := by
      intro a b
      have hκ : markBase a.val b.val (((st.liftAt c).blNorm d true).bdMark pl) < (Kt.strand false).q := by
        rcases ((st.liftAt c).blNorm d true).bdMark_is pl with e | e
        · rw [e]; simp only [markBase]; exact a.isLt
        · rw [e]; simp only [markBase, if_neg (show markTwo ≠ markOne by decide)]; exact b.isLt
      unfold OState.bdTree
      rw [detach_val (laws.mate false) pl.Tx (((st.liftAt c).blNorm d true).bbXg pl Kt) (((st.liftAt c).blNorm d true).bdMark pl) (((st.liftAt c).blNorm d true).cname (((st.liftAt c).blNorm d true).bbRe₂ pl)) hTok.1
        hmx hnd hnx (by rw [hXl]; simp) _ ℓ hκ]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [CTree.val_colours_of_leaves_nil _ hXl q.val (markBase a.val b.val) (fun _ => 0) ℓ]
    simp only [hd]
    calc ∑ a : Fin Kt.q, ∑ b : Fin Kt.q, ∑ q : Fin Kt.q,
          pl.Tx.val (Kt.strand false) q.val (markBase a.val b.val) ℓ *
            (((st.liftAt c).blNorm d true).bbXg pl Kt).val (Kt.strand false) q.val (fun _ => 0) ℓ
        = ∑ a : Fin Kt.q, ∑ q : Fin Kt.q, ∑ b : Fin Kt.q,
          pl.Tx.val (Kt.strand false) q.val (markBase a.val b.val) ℓ *
            (((st.liftAt c).blNorm d true).bbXg pl Kt).val (Kt.strand false) q.val (fun _ => 0) ℓ :=
          Finset.sum_congr rfl fun a _ => Finset.sum_comm
      _ = ∑ q : Fin Kt.q, ∑ a : Fin Kt.q, ∑ b : Fin Kt.q,
          pl.Tx.val (Kt.strand false) q.val (markBase a.val b.val) ℓ *
            (((st.liftAt c).blNorm d true).bbXg pl Kt).val (Kt.strand false) q.val (fun _ => 0) ℓ := Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [← sum_marks_val (Kt.strand false) pl.Tx h₁ h₂ hnd hall q.val q.isLt (fun _ => 0) ℓ,
            Finset.sum_mul]
          simp only [Finset.sum_mul]
          rfl
  have e₁ : ∀ F : Fin Kt.q → Fin Kt.q → (ℕ → ℕ) → ℂ,
      ∑ a : Fin Kt.q, ∑ b : Fin Kt.q, sumVars (fun n => Kt.dim ((((st.liftAt c).blNorm d true).lydNext Kt move₁).ltr n).1)
        (((st.liftAt c).blNorm d true).bdTree pl Kt).legs (F a b) (fun _ => 0) =
      sumVars (fun n => Kt.dim ((((st.liftAt c).blNorm d true).lydNext Kt move₁).ltr n).1) (((st.liftAt c).blNorm d true).bdTree pl Kt).legs
        (fun ℓ => ∑ a : Fin Kt.q, ∑ b : Fin Kt.q, F a b ℓ) (fun _ => 0) := by
    intro F
    rw [sumVars_finset_sum_sl]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [sumVars_finset_sum_sl]
  simp only [lyd_next_value hu hp spot laws hcl hb move hcd dat fresh move₁]
  rw [e₁]
  refine sumVars_congr_lt _ _ _ _ _ fun ℓ _ => ?_
  rw [← key ℓ]
  simp only [Finset.sum_mul]

end Lyd

namespace SlAt

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {r : Record} {d : ℕ} {nm : Naming} {D : Type} [Fintype D]
  [DecidableEq D] {e : D ≃ Fin r.graph.count} {st : OState D} {ds : List D} {c y : D} {k : SLCase D}

/-- **The state of the final digon vanishes when the closed tree of the hub fails the box test.** -/
theorem value_zero_hub (laws : KitLaws Kt letters decs) (hcp : ClosedPlane Kt letters decs PM)
    {test : Bool × RTree × WordProgram → Option ℕ} {scale : ℕ → ℕ}
    (hT : DetachedTestSpec K Kt letters decs test scale)
    (h : SlAt Kt K letters decs PM r d nm e st ds c y k) (hfin : r.graph.slFinal d = true)
    (hside : r.graph.slSide d = true)
    (hdep : ∀ o ∈ (r.slHubTree d).readoutLeaves, o.2.2.2 ≤ (r.slProgram d).length)
    (hN : test (!r.graph.slSide d, r.slHubTree d, r.slProgram d) = none) (m₁ m₂ : ℕ) :
    st.value Kt m₁ m₂ = 0 := by
  have hp := h.pieces
  have spot := h.spot
  have hu := h.uinv
  have hb := h.black
  have hmv := h.move
  have hcd := h.away
  have hstr := h.hub_string laws hcp hfin hside
  obtain ⟨he1, -⟩ := SLCase.Valid.e₁_enum h.valid h.den h.uinv (h.dart ▸ h.applies)
  have hsh := SLCase.Valid.shoreX h.valid
  obtain ⟨pl, move₁, dat, fresh, rfl⟩ := h.lyd_case hfin hside
  have inv : StateInv Kt letters decs PM ((st.liftAt c).blNorm y true) :=
    SLCase.Valid.stateInv hu hp spot hb hmv hcd h.valid
  have hm : ¬ ((st.liftAt c).blNorm y true).markedP (((st.liftAt c).blNorm y true).blU pl true) := move₁.2.1
  have hnd := hub_legs_nodup inv dat fresh
  have hd0 := h.dart
  subst hd0
  have hv' : ((st.liftAt c).blNorm y true).verts = (st.liftAt c).bbVX (blE (st.liftAt c).S y true) ::
      (st.liftAt c).bbVY (blE (st.liftAt c).S y true) :: (st.liftAt c).bbVRest₂ (blE (st.liftAt c).S y true) := rfl
  have hw := (List.cons.inj (hv'.symm.trans dat.verts)).1
  rw [hside] at hN
  -- the hub legs and their letters
  have hH : ((st.liftAt c).blNorm y true).blH pl true = pl.e₁ := by
    show ((st.liftAt c).blNorm y true).S.left⁻¹ (((st.liftAt c).blNorm y true).S.right
      (((st.liftAt c).blNorm y true).bbE₂ pl)) = _
    exact dat.h₂_eq inv
  have hR₁ : ((st.liftAt c).blNorm y true).S.right (((st.liftAt c).blNorm y true).blR pl true) = pl.e₁ :=
    ((st.liftAt c).blNorm y true).C.pairInvolutive _
  have hTL : pl.Tx.legs = itemLegs (((st.liftAt c).blNorm y true).seg pl.e₁) := by
    rw [← OState.itemLegs_items, dat.itemsX inv]
  rw [hH, hR₁] at hstr
  have hstr' : itemsString (r.slProgram (e y).val) (r.slTh₀ (e y).val).contour =
      (pl.Tx.stripMarks.legs ++ (((st.liftAt c).blNorm y true).bbXg pl Kt).legs).map
        ((st.liftAt c).blNorm y true).ltr := by
    rw [hstr, CTree.legs_stripMarks, fresh.xg_legs, hTL]
    simp only [List.append_assoc]
    rfl
  have hZ : ∀ ℓ : ℕ → ℕ, (∀ n ∈ pl.Tx.stripMarks.legs ++ (((st.liftAt c).blNorm y true).bbXg pl Kt).legs,
      ℓ n < Kt.dim (((st.liftAt c).blNorm y true).ltr n).1) →
      ∑ q : Fin Kt.q, pl.Tx.stripMarks.val (Kt.strand false) q.val (fun _ => 0) ℓ *
        (((st.liftAt c).blNorm y true).bbXg pl Kt).val (Kt.strand false) q.val (fun _ => 0) ℓ = 0 := by
    intro ℓ hℓ
    have hval : Valid Kt.dim (itemsString (r.slProgram (e y).val) (r.slTh₀ (e y).val).contour)
        ((pl.Tx.stripMarks.legs ++ (((st.liftAt c).blNorm y true).bbXg pl Kt).legs).map ℓ) := by
      rw [hstr']; exact valid_map_sb hℓ
    exact (sl_hub_zero_lyd laws hT h.den hu h.run h.on hp spot h.applies hside hfin ((st.liftAt c).blNorm y true) pl _
      rfl rfl rfl he1 hsh hw
      inv dat fresh hnd hdep hN ℓ hval).2
  obtain ⟨-, -, -, -, hV⟩ := lyd_unmarked hu hp spot laws hcp hb hmv hcd dat fresh move₁
  rw [hV m₁ m₂, OState.value_stripEnd, lyd_next_sum hu hp spot laws hcp hb hmv hcd dat fresh move₁]
  have hperm := lyd_bdTree_legs inv dat hm
  rw [sumVars_congr_lt _ _ _ (fun _ => 0) _ fun ℓ hℓ => by
    rw [hZ ℓ fun n hn => hℓ n (hperm.symm.subset (by rw [CTree.legs_stripMarks] at hn; exact hn)), zero_mul],
    sumVars_zero_sl, mul_zero]

end SlAt

end SymPlGH.Paper.Section14Record
