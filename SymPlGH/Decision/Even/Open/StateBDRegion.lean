module

public import SymPlGH.Decision.Even.Open.StateBDMarks

/-!
# The outer region after an outer black bigon with a detached end

Lemmas 14.5 and 14.9 (the separating bigon) and Theorem 42.1 (the outer region read from the marks; a
detached marked tree is retained), on the open state with the data `BDData`. Read from its mark, the
detached tree reads the old
legs of `I`, the cups of the graft at `P_x` and the white corner of `x` from the mark (`BDData.tree_reading`): this is
the side of `x` of `bo_split` with no run on that side. So, read from the marks, the old outer reading is
`U₂ V₁ m₂ V₂ U₁ m₁` and the two pieces read `U₂ c₁ c₂ᵣ U₁ m₁` and `V₂ d₁ d₂ᵣ V₁ m₂` (`BDData.outer_split`), with the
cups of BO by the piece reading `markOne`. The outer map after the move is `boMerge` of the old one (`OState.bdMap`):
the regions read the old ones, the tensor of the detached tree and the two cups (`BDData.region`, from
`bb_region_outer_mul`), and the outer region stays plane (`BDData.outer_ok`, from `StateInv.bo_merge_plane`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Source.Permutation
open SymPlGH.Decision.Even (PlaneMaps)

variable {D : Type} [Fintype D] [DecidableEq D]

section Region

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {st : OState D} (inv : StateInv Kt letters decs PM st) {pl : BBPlan D} (dat : BDData st pl)
  (move : OuterBigonAt st.S st.C st.OuterP st.markedP pl.e₁)

include inv dat move in
/-- **The detached tree read from its mark** is the side of `x` of `bo_split`: the old legs of `I` and the cups of the
graft at `P_x`, then the white corner of `x`, read from the mark. -/
theorem BDData.tree_reading (hmo : st.MarksOnce) (fresh : BBFresh Kt st pl) :
    afterMark ((st.bdTree pl Kt).items ++ [Sum.inr (st.bdMark pl)]) (st.bdMark pl) =
      afterMark ((intervalLegs (st.bbI pl) ++ (pl.zLx ++ pl.zpx.reverse)).map Sum.inl ++ st.seg (st.bbH₂ pl))
        (st.bdMark pl) := by
  obtain ⟨-, only, -⟩ := dat.side_marks inv move (Kt := Kt) hmo
  obtain ⟨-, hnd, hnx, -⟩ := dat.leaves_x inv move (Kt := Kt) hmo
  obtain ⟨P, Q, hPQ⟩ := List.append_of_mem (dat.mark_mem inv move)
  have hT : pl.Tx.items = P ++ Sum.inr (st.bdMark pl) :: Q := by rw [dat.itemsX inv, hPQ]
  obtain ⟨lx, -⟩ := inv.bb_graft_leaves (pl := pl) (Kt := Kt)
  have nP : Sum.inr (st.bdMark pl) ∉ (intervalLegs (st.bbI pl) ++ (pl.zLx ++ pl.zpx.reverse)).map Sum.inl ++ P := by
    rw [List.mem_append]
    rintro (h | h)
    · exact inr_not_mem_map_inl _ _ h
    · have rights : pl.Tx.leaves = itemRights P ++ st.bdMark pl :: itemRights Q := by
        rw [CTree.leaves_eq_items, hT]
        show itemRights (P ++ Sum.inr (st.bdMark pl) :: Q) = _
        rw [itemRights_append]
        rfl
      have nd := hnd
      rw [rights] at nd
      exact (List.nodup_append.mp nd).2.2 _ (mem_itemRights.mpr h) _ List.mem_cons_self rfl
  rw [OState.afterMark_tree (by rw [dat.bdTree_leaves inv move hmo]; exact List.not_mem_nil), OState.bdTree,
    CTree.items_detach hT hnd hnx, CTree.items_eq_of_leaves lx, fresh.xg_legs, dat.h₂_eq inv, hPQ,
    show (intervalLegs (st.bbI pl) ++ (pl.zLx ++ pl.zpx.reverse)).map Sum.inl ++ (P ++ Sum.inr (st.bdMark pl) :: Q) =
      ((intervalLegs (st.bbI pl) ++ (pl.zLx ++ pl.zpx.reverse)).map Sum.inl ++ P) ++ Sum.inr (st.bdMark pl) :: Q by
        simp only [List.append_assoc], afterMark_split nP]
  simp only [List.append_assoc]

include inv dat move in
/-- **The outer readings before and after the move, read from the marks**, with the cups of BO by the piece reading
`markOne`. -/
theorem BDData.outer_split (hmo : st.MarksOnce) (fresh : BBFresh Kt st pl) :
    ∃ U₁ U₂ V₁ V₂ : List Item,
      st.frame.outerReading = U₂ ++ V₁ ++ [Sum.inr markTwo] ++ V₂ ++ U₁ ++ [Sum.inr markOne] ∧
      ∀ (ws : List (WRec D)) (om : List ℕ → ℂ),
        (st.frameD (move.cut st.C) (st.bbDataG pl Kt (move.cut st.C) ws (st.bdPieces pl Kt) om)).outerReading =
          (U₂ ++ (pl.cupC₁ (st.bdFirst pl) ++ (pl.cupC₂ (st.bdFirst pl)).reverse).map Sum.inl ++ U₁ ++
              [Sum.inr markOne]) ++
            (V₂ ++ (pl.cupD₁ (st.bdFirst pl) ++ (pl.cupD₂ (st.bdFirst pl)).reverse).map Sum.inl ++ V₁ ++
              [Sum.inr markTwo]) := by
  have hp := dat.pieces_eq inv move hmo
  have ro := dat.toFace.reading_O inv
  have rb := dat.toFace.reading_B inv (Kt := Kt)
  obtain ⟨-, ly⟩ := inv.bb_graft_leaves (pl := pl) (Kt := Kt)
  rw [CTree.items_eq_of_leaves ly, dat.yg_legs inv fresh] at rb
  rw [show st.deco.chain (st.bbRe₁ pl) [] = [] from rfl, List.append_nil] at ro
  obtain ⟨-, -, other⟩ := dat.side_marks inv move (Kt := Kt) hmo
  have hA := dat.mark_mem inv move
  have tr := dat.tree_reading inv move hmo fresh
  -- the old outer reading
  have old : st.frame.outerReading = afterMark (st.deco.reading (st.boOuter pl [])) markOne := by
    rw [Frame.outerReading_one (fr := st.frame) hp]
    rfl
  have once : (itemRights (st.deco.reading (st.boOuter pl []))).Nodup := by
    have h := hmo
    unfold OState.MarksOnce at h
    rw [old] at h
    exact ((itemRights_afterMark _ _).symm.trans h).nodup_iff.mpr (by decide)
  -- the new outer reading
  have new : ∀ (ws : List (WRec D)) (om : List ℕ → ℂ),
      (st.frameD (move.cut st.C) (st.bbDataG pl Kt (move.cut st.C) ws (st.bdPieces pl Kt) om)).outerReading =
        if st.bdFirst pl then
          afterMark ((st.bdTree pl Kt).items ++ [Sum.inr markOne]) markOne ++
            afterMark ((st.bbDeco pl Kt).reading (pl.w₂ :: pl.L₂)) markTwo
        else
          afterMark ((st.bbDeco pl Kt).reading (pl.w₂ :: pl.L₂)) markOne ++
            afterMark ((st.bdTree pl Kt).items ++ [Sum.inr markTwo]) markTwo := by
    intro ws om
    have hps : (st.frameD (move.cut st.C) (st.bbDataG pl Kt (move.cut st.C) ws (st.bdPieces pl Kt) om)).pieces =
        st.bdSides pl Kt := by
      rw [dat.frameD_pieces inv move.bbCut, OState.bdPieces, hp, List.flatMap_cons, List.flatMap_nil,
        List.append_nil]
      simp only [Piece.splitFace, ite_true]
    unfold OState.bdSides at hps
    split_ifs at hps ⊢ <;> rw [Frame.outerReading_two hps] <;> rfl
  by_cases first : st.bdFirst pl = true
  · have hm : st.bdMark pl = markOne := by unfold OState.bdMark; rw [ite_eq_left first]
    have ho : st.bdOther pl = markTwo := by unfold OState.bdOther; rw [ite_eq_left first]
    rw [hm] at hA tr
    rw [ho, rb] at other
    have h₁ : Sum.inr markOne ∈ st.seg (st.bbH₂ pl) ++ [] := by
      rw [List.append_nil, dat.h₂_eq inv]
      exact hA
    have h₂ : Sum.inr markTwo ∈ st.seg (st.bbH₁ pl) ++ st.deco.chain (st.bbRe₂ pl) (pl.w₂ :: pl.L₂) := by
      simp only [List.mem_append] at other ⊢
      rcases other with (h | h) | h
      · exact .inr h
      · exact absurd h (inr_not_mem_map_inl _ _)
      · exact .inl h
    rw [ro] at once
    obtain ⟨U₁, U₂, V₁, V₂, e₀, eA, eB⟩ := bo_split (Xc := []) (Yc := st.deco.chain (st.bbRe₂ pl) (pl.w₂ :: pl.L₂))
      (zI := intervalLegs (st.bbI pl)) (zJ := intervalLegs (st.bbJ pl)) (c := pl.zLx ++ pl.zpx.reverse)
      (d := pl.zpy ++ pl.zLy.reverse) h₁ h₂ (by simpa only [List.append_nil] using once)
    refine ⟨U₁, U₂, V₁, V₂, ?_, fun ws om => ?_⟩
    · rw [old, ro, ← e₀]
      simp only [List.append_nil]
    · rw [new, ite_eq_left first, tr, rb]
      simp only [BBPlan.cupC₁, BBPlan.cupC₂, BBPlan.cupD₁, BBPlan.cupD₂, ite_eq_left first]
      rw [show (intervalLegs (st.bbI pl) ++ (pl.zLx ++ pl.zpx.reverse)).map Sum.inl ++ st.seg (st.bbH₂ pl) =
          [] ++ (intervalLegs (st.bbI pl) ++ (pl.zLx ++ pl.zpx.reverse)).map Sum.inl ++ st.seg (st.bbH₂ pl) by
            rw [List.nil_append], eA,
        show st.deco.chain (st.bbRe₂ pl) (pl.w₂ :: pl.L₂) ++ (intervalLegs (st.bbJ pl) ++ pl.zpy ++
          pl.zLy.reverse).map Sum.inl ++ st.seg (st.bbH₁ pl) = st.deco.chain (st.bbRe₂ pl) (pl.w₂ :: pl.L₂) ++
          (intervalLegs (st.bbJ pl) ++ (pl.zpy ++ pl.zLy.reverse)).map Sum.inl ++ st.seg (st.bbH₁ pl) by
            simp only [List.append_assoc], eB]
  · have hm : st.bdMark pl = markTwo := by unfold OState.bdMark; rw [ite_eq_right first]
    have ho : st.bdOther pl = markOne := by unfold OState.bdOther; rw [ite_eq_right first]
    rw [hm] at hA tr
    rw [ho, rb] at other
    have h₁ : Sum.inr markOne ∈ st.seg (st.bbH₁ pl) ++ st.deco.chain (st.bbRe₂ pl) (pl.w₂ :: pl.L₂) := by
      simp only [List.mem_append] at other ⊢
      rcases other with (h | h) | h
      · exact .inr h
      · exact absurd h (inr_not_mem_map_inl _ _)
      · exact .inl h
    have h₂ : Sum.inr markTwo ∈ st.seg (st.bbH₂ pl) ++ [] := by
      rw [List.append_nil, dat.h₂_eq inv]
      exact hA
    have hro : st.deco.reading (st.boOuter pl []) =
        (st.deco.chain (st.bbRe₂ pl) (pl.w₂ :: pl.L₂) ++
          ((intervalLegs (st.bbJ pl)).map Sum.inl ++ st.seg (st.bbH₂ pl))) ++
        ((intervalLegs (st.bbI pl)).map Sum.inl ++ st.seg (st.bbH₁ pl)) := by
      rw [ro]
    have onceHT := once
    rw [hro] at onceHT
    have onceTH : (itemRights ([] ++ ((intervalLegs (st.bbI pl)).map Sum.inl ++ st.seg (st.bbH₁ pl)) ++
        st.deco.chain (st.bbRe₂ pl) (pl.w₂ :: pl.L₂) ++
        ((intervalLegs (st.bbJ pl)).map Sum.inl ++ st.seg (st.bbH₂ pl)))).Nodup := by
      refine (List.Perm.nodup_iff ?_).mp onceHT
      simp only [itemRights_append, itemRights_map_inl, List.nil_append]
      refine List.perm_iff_count.mpr fun a => ?_
      simp only [List.count_append]
      omega
    obtain ⟨U₁, U₂, V₁, V₂, e₀, eA, eB⟩ := bo_split (Xc := st.deco.chain (st.bbRe₂ pl) (pl.w₂ :: pl.L₂))
      (Yc := []) (sh₁ := st.seg (st.bbH₂ pl)) (sh₂ := st.seg (st.bbH₁ pl)) (zI := intervalLegs (st.bbJ pl))
      (zJ := intervalLegs (st.bbI pl)) (c := pl.zpy ++ pl.zLy.reverse) (d := pl.zLx ++ pl.zpx.reverse) h₁ h₂ onceTH
    refine ⟨U₁, U₂, V₁, V₂, ?_, fun ws om => ?_⟩
    · have mem : Sum.inr markOne ∈ (st.deco.chain (st.bbRe₂ pl) (pl.w₂ :: pl.L₂) ++
          ((intervalLegs (st.bbJ pl)).map Sum.inl ++ st.seg (st.bbH₂ pl))) ++
          ((intervalLegs (st.bbI pl)).map Sum.inl ++ st.seg (st.bbH₁ pl)) := by
        simp only [List.mem_append] at h₁ ⊢
        (first | (clear * -; tauto) | tauto)
      rw [old, hro, ← afterMark_swap mem onceHT, ← e₀]
      simp only [List.append_assoc, List.nil_append]
    · rw [new, ite_eq_right first, tr, rb]
      simp only [BBPlan.cupC₁, BBPlan.cupC₂, BBPlan.cupD₁, BBPlan.cupD₂, ite_eq_right first]
      rw [show st.deco.chain (st.bbRe₂ pl) (pl.w₂ :: pl.L₂) ++ (intervalLegs (st.bbJ pl) ++ pl.zpy ++
          pl.zLy.reverse).map Sum.inl ++ st.seg (st.bbH₁ pl) = st.deco.chain (st.bbRe₂ pl) (pl.w₂ :: pl.L₂) ++
          (intervalLegs (st.bbJ pl) ++ (pl.zpy ++ pl.zLy.reverse)).map Sum.inl ++ st.seg (st.bbH₁ pl) by
            simp only [List.append_assoc], eA,
        show (intervalLegs (st.bbI pl) ++ (pl.zLx ++ pl.zpx.reverse)).map Sum.inl ++ st.seg (st.bbH₂ pl) =
          [] ++ (intervalLegs (st.bbI pl) ++ (pl.zLx ++ pl.zpx.reverse)).map Sum.inl ++ st.seg (st.bbH₂ pl) by
            rw [List.nil_append], eB]

include inv dat move in
/-- **The regions after the move** read the old regions, the tensor of the detached tree at its mark and the two cups
joining the new legs (`bb_region_outer_mul`). -/
theorem BDData.region (hmo : st.MarksOnce) (fresh : BBFresh Kt st pl) {U₁ U₂ V₁ V₂ : List Item}
    (ho : st.frame.outerReading = U₂ ++ V₁ ++ [Sum.inr markTwo] ++ V₂ ++ U₁ ++ [Sum.inr markOne])
    (ho' : (st.frameD (move.cut st.C) (st.bbDataG pl Kt (move.cut st.C) st.whites (st.bdPieces pl Kt)
      (st.bdMap pl (itemLegs U₂).length (itemLegs U₁).length (itemLegs V₂).length))).outerReading =
        (U₂ ++ (pl.cupC₁ (st.bdFirst pl) ++ (pl.cupC₂ (st.bdFirst pl)).reverse).map Sum.inl ++ U₁ ++
            [Sum.inr markOne]) ++
          (V₂ ++ (pl.cupD₁ (st.bdFirst pl) ++ (pl.cupD₂ (st.bdFirst pl)).reverse).map Sum.inl ++ V₁ ++
            [Sum.inr markTwo]))
    (κ ℓ ℓ' : ℕ → ℕ) (hℓ : ∀ n, n ∉ pl.fresh → ℓ' n = ℓ n) :
    (st.frameD (move.cut st.C) (st.bbDataG pl Kt (move.cut st.C) st.whites (st.bdPieces pl Kt)
        (st.bdMap pl (itemLegs U₂).length (itemLegs U₁).length (itemLegs V₂).length))).regionProd ℓ' *
      (st.frameD (move.cut st.C) (st.bbDataG pl Kt (move.cut st.C) st.whites (st.bdPieces pl Kt)
        (st.bdMap pl (itemLegs U₂).length (itemLegs U₁).length (itemLegs V₂).length))).outerVal Kt κ ℓ' =
      (st.bdTree pl Kt).val (Kt.strand false) (κ (st.bdMark pl)) κ ℓ' *
        (st.frame.regionProd ℓ * st.frame.outerVal Kt κ ℓ * (joinVal pl.zpx pl.zpy ℓ' * joinVal pl.zLx pl.zLy ℓ')) := by
  have notfresh : ∀ n ∈ st.legs, ℓ' n = ℓ n := fun n hn => hℓ n (fresh.fresh n hn)
  have hp := dat.pieces_eq inv move hmo
  have hwr : ∀ w ∈ st.whites, (st.bbDeco pl Kt).reading w.ds = st.deco.reading w.ds := fun w hw => by
    have hwds : w.ds ∈ st.whites.map (·.ds) := List.mem_map.mpr ⟨w, hw, rfl⟩
    exact inv.bbReading_same (List.mem_append_left _ hwds)
      (dat.toFace.re₁_off inv (List.mem_append_left _ hwds) (dat.toFace.white_ne inv hw))
      (fun h => inv.face_parts.2.2.2 _ (List.mem_flatten.mpr ⟨_, hwds, h⟩) (List.mem_flatten.mpr
        ⟨_, mem_facePieces dat.piece, List.mem_append_right _ List.mem_cons_self⟩))
  have lens := fresh.cup_lens (st.bdFirst pl)
  refine (bb_region_outer_mul (Kt := Kt) (fr := st.frame) (fr' := st.frameD (move.cut st.C)
    (st.bbDataG pl Kt (move.cut st.C) st.whites (st.bdPieces pl Kt)
      (st.bdMap pl (itemLegs U₂).length (itemLegs U₁).length (itemLegs V₂).length))) U₁ U₂ V₁ V₂
    (pl.cupC₁ (st.bdFirst pl)) (pl.cupC₂ (st.bdFirst pl)) (pl.cupD₁ (st.bdFirst pl)) (pl.cupD₂ (st.bdFirst pl))
    markOne markTwo κ ℓ ℓ' ((st.bdTree pl Kt).val (Kt.strand false) (κ (st.bdMark pl)) κ ℓ')
    (dat.toFace.frameD_whites inv move.bbCut) hwr
    (fun w hw n hn => notfresh n (inv.reading_legs (List.mem_append_left _ (List.mem_map.mpr ⟨w, hw, rfl⟩)) n hn))
    ho ho' rfl ?_ (fun n hn => notfresh n (inv.outer_legs n (ho ▸ hn))) lens.1 lens.2).trans ?_
  · rw [dat.frameD_pieces inv move.bbCut]
    show ((st.bdPieces pl Kt).map fun Q => pieceVal Kt Q κ ℓ').prod =
      _ * (st.pieces.map fun Q => pieceVal Kt Q κ ℓ).prod
    rw [OState.bdPieces, hp]
    unfold OState.bdSides OState.bdMark
    split_ifs <;> simp [Piece.splitFace, pieceVal]
  · rw [pl.cup_joins]

include inv dat move in
/-- **The outer region after the move is plane**: `boMerge` of the two factors of the old outer map
(`StateInv.bo_merge_plane`). -/
theorem BDData.outer_ok (hmo : st.MarksOnce) (fresh : BBFresh Kt st pl) {U₁ U₂ V₁ V₂ : List Item}
    (ho : st.frame.outerReading = U₂ ++ V₁ ++ [Sum.inr markTwo] ++ V₂ ++ U₁ ++ [Sum.inr markOne])
    (ho' : (st.frameD (move.cut st.C) (st.bbDataG pl Kt (move.cut st.C) st.whites (st.bdPieces pl Kt)
      (st.bdMap pl (itemLegs U₂).length (itemLegs U₁).length (itemLegs V₂).length))).outerReading =
        (U₂ ++ (pl.cupC₁ (st.bdFirst pl) ++ (pl.cupC₂ (st.bdFirst pl)).reverse).map Sum.inl ++ U₁ ++
            [Sum.inr markOne]) ++
          (V₂ ++ (pl.cupD₁ (st.bdFirst pl) ++ (pl.cupD₂ (st.bdFirst pl)).reverse).map Sum.inl ++ V₁ ++
            [Sum.inr markTwo])) :
    (st.bbNextG pl Kt (move.cut st.C) st.whites (st.bdPieces pl Kt)
      (st.bdMap pl (itemLegs U₂).length (itemLegs U₁).length (itemLegs V₂).length)).OuterPlane Kt PM := by
  have hp := dat.pieces_eq inv move hmo
  have mem := inv.bo_merge_plane hmo hp ho (fresh.cup_duals (st.bdFirst pl)).1 (fresh.cup_duals (st.bdFirst pl)).2
  have hnew : (st.bbNextG pl Kt (move.cut st.C) st.whites (st.bdPieces pl Kt)
      (st.bdMap pl (itemLegs U₂).length (itemLegs U₁).length (itemLegs V₂).length)).pieces =
      (st.bdSides pl Kt).map (Piece.pullTo (move.cut st.C).flag) := by
    show (st.bdPieces pl Kt).map (Piece.pullTo (move.cut st.C).flag) = _
    rw [OState.bdPieces, hp, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    simp only [Piece.splitFace, ite_true]
  unfold OState.OuterPlane
  rw [hnew]
  unfold OState.bdSides
  split_ifs <;>
  · change PM.mem (st.legWord (itemLegs (st.bbNextG pl Kt (move.cut st.C) st.whites (st.bdPieces pl Kt)
      (st.bdMap pl (itemLegs U₂).length (itemLegs U₁).length (itemLegs V₂).length)).frame.outerReading))
      (st.bdMap pl (itemLegs U₂).length (itemLegs U₁).length (itemLegs V₂).length)
    rw [OState.bbNext_outerReading, ho']
    exact mem

end Region

end SymPlGH.Decision.Even.Open
