module

public import SymPlGH.Decision.Even.Open.StateBOMarks

/-!
# The outer region after an outer black bigon, and the invariant

Lemmas 14.5 and 14.9 (the separating bigon) and Theorem 42.1 (the outer region read from the marks), on the
open state with the data `BOData`. Read from the marks, the old outer reading is `U₂ V₁ m₂ V₂ U₁ m₁`
and the two sides read
`U₂ c₁ c₂ᵣ U₁ m₁` and `V₂ d₁ d₂ᵣ V₁ m₂` (`BOData.outer_split`, from `bo_split`): with `markOne` on the side of `x` the
cup legs are `(c₁, c₂, d₁, d₂) = (zLx, zpx, zpy, zLy)`, on the side of `y` they are `(zpy, zLy, zLx, zpx)`. The outer
map after the move is `boMerge` of the old one (`OState.boMap`): the regions read the old ones and the two cups
(`BOData.region`, from `bb_region_outer`), the outer region stays plane (`BOData.outer_ok`, from `boMerge_mem`), and the
state after the move has the invariant (`StateInv.boNext`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Source.Permutation
open SymPlGH.Decision.Even (PlaneMaps)

variable {D : Type} [Fintype D] [DecidableEq D]

/-! ### The cups of BO, by the side reading `markOne` -/

namespace BBPlan

variable {E : Type} (pl : BBPlan E) (b : Bool)

/-- The first cup legs on the side reading `markOne` (`b`: the side of `x` reads it). -/
def cupC₁ : List ℕ := if b then pl.zLx else pl.zpy

/-- The second cup legs on the side reading `markOne`. -/
def cupC₂ : List ℕ := if b then pl.zpx else pl.zLy

/-- The first cup legs on the side reading `markTwo`. -/
def cupD₁ : List ℕ := if b then pl.zpy else pl.zLx

/-- The second cup legs on the side reading `markTwo`. -/
def cupD₂ : List ℕ := if b then pl.zLy else pl.zpx

/-- **The two cups of BO are the cups of the bigon**, `zpx` with `zpy` and `zLx` with `zLy`. -/
theorem cup_joins (ℓ : ℕ → ℕ) : joinVal (pl.cupC₂ b) (pl.cupD₁ b) ℓ * joinVal (pl.cupC₁ b) (pl.cupD₂ b) ℓ =
    joinVal pl.zpx pl.zpy ℓ * joinVal pl.zLx pl.zLy ℓ := by
  cases b <;> simp only [cupC₁, cupC₂, cupD₁, cupD₂, Bool.false_eq_true, ↓reduceIte]
  rw [joinVal_comm pl.zLy, joinVal_comm pl.zpy, mul_comm (joinVal pl.zLx pl.zLy ℓ)]

end BBPlan

/-- The cup legs of BO have matching lengths. -/
theorem BBFresh.cup_lens {Kt : OpenKit} {st : OState D} {pl : BBPlan D} (fresh : BBFresh Kt st pl) (b : Bool) :
    (pl.cupD₁ b).length = (pl.cupC₂ b).length ∧ (pl.cupD₂ b).length = (pl.cupC₁ b).length := by
  cases b <;> simp only [BBPlan.cupC₁, BBPlan.cupC₂, BBPlan.cupD₁, BBPlan.cupD₂, Bool.false_eq_true, ↓reduceIte]
  · exact ⟨fresh.len_Lx.trans fresh.len_Ly.symm, fresh.len_px.trans fresh.len_py.symm⟩
  · exact ⟨fresh.len_py.trans fresh.len_px.symm, fresh.len_Ly.trans fresh.len_Lx.symm⟩

/-- **The cup legs of BO carry dual letters.** -/
theorem BBFresh.cup_duals {Kt : OpenKit} {st : OState D} {pl : BBPlan D} (fresh : BBFresh Kt st pl) (b : Bool) :
    WordNode.dualWord ((pl.cupC₂ b).reverse.map st.ltr) = (pl.cupD₁ b).map st.ltr ∧
      WordNode.dualWord ((pl.cupC₁ b).map st.ltr) = (pl.cupD₂ b).reverse.map st.ltr := by
  cases b <;> simp only [BBPlan.cupC₁, BBPlan.cupC₂, BBPlan.cupD₁, BBPlan.cupD₂, Bool.false_eq_true, ↓reduceIte]
  · refine ⟨?_, ?_⟩
    · rw [List.map_reverse, fresh.letters_Ly, fresh.letters_Lx, dualWord_eq_map_flip, List.map_reverse,
        List.reverse_reverse, List.map_map]
      simp [Function.comp_def, flipLetter, SymPlGH.Record.Direct.dualLetter]
    · rw [fresh.letters_py, List.map_reverse, fresh.letters_px, dualWord_eq_map_flip]
  · refine ⟨?_, ?_⟩
    · rw [List.map_reverse, fresh.letters_px, fresh.letters_py, dualWord_eq_map_flip, List.map_reverse,
        List.reverse_reverse, List.map_map]
      simp [Function.comp_def, flipLetter, SymPlGH.Record.Direct.dualLetter]
    · rw [List.map_reverse, fresh.letters_Lx, fresh.letters_Ly, dualWord_eq_map_flip]

namespace OState

variable (st : OState D) (pl : BBPlan D) (Kt : OpenKit)

/-- The first cup legs on the side reading `markOne`. -/
def boC₁ : List ℕ := pl.cupC₁ (st.boFirst pl Kt)

/-- The second cup legs on the side reading `markOne`. -/
def boC₂ : List ℕ := pl.cupC₂ (st.boFirst pl Kt)

/-- The first cup legs on the side reading `markTwo`. -/
def boD₁ : List ℕ := pl.cupD₁ (st.boFirst pl Kt)

/-- The second cup legs on the side reading `markTwo`. -/
def boD₂ : List ℕ := pl.cupD₂ (st.boFirst pl Kt)

/-- **The outer map after BO**, with the numbers of legs of the parts `U₂`, `U₁`, `V₂` read from the marks. -/
def boMap (nU₂ nU₁ nV₂ : ℕ) : List ℕ → ℂ :=
  boMerge st.outerMap nU₂ (st.boC₁ pl Kt).length (st.boC₂ pl Kt).length nU₁ nV₂

end OState

/-- **The rights read from the marks are kept by the split of BO**: the readings `U₂ c₁ c₂ᵣ U₁ m₁` and `V₂ d₁ d₂ᵣ V₁ m₂`
of the two pieces read the rights of the old reading `U₂ V₁ m₂ V₂ U₁ m₁` (the cup legs are legs). -/
theorem itemRights_bo_split (U₁ U₂ V₁ V₂ : List Item) (c₁ c₂ d₁ d₂ : List ℕ) (m₁ m₂ : ℕ) :
    (itemRights ((U₂ ++ (c₁ ++ c₂.reverse).map Sum.inl ++ U₁ ++ [Sum.inr m₁]) ++
      (V₂ ++ (d₁ ++ d₂.reverse).map Sum.inl ++ V₁ ++ [Sum.inr m₂]))).Perm
      (itemRights (U₂ ++ V₁ ++ [Sum.inr m₂] ++ V₂ ++ U₁ ++ [Sum.inr m₁])) := by
  simp only [itemRights_append, itemRights_map_inl, List.append_nil]
  refine List.perm_iff_count.mpr fun a => ?_
  simp only [List.count_append]
  omega

/-- **The outer reading after a black bigon** is that of the frame after the move, at the original addresses. -/
theorem OState.bbNext_outerReading {st : OState D} {pl : BBPlan D} {Kt : OpenKit} {K : OpenCut st.S st.C}
    {ws : List (WRec D)} {ps : List (Piece D)} {om : List ℕ → ℂ} :
    (st.bbNextG pl Kt K ws ps om).frame.outerReading = (st.frameD K (st.bbDataG pl Kt K ws ps om)).outerReading :=
  (Frame.outerReading_withDarts _ _ _ (OState.onCut_deco _ _ _) (OState.onCut_mate _ _ _ rfl)).symm

section Region

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {st : OState D} (inv : StateInv Kt letters decs PM st) {pl : BBPlan D} (dat : BOData st pl)
  (move : OuterBigonAt st.S st.C st.OuterP st.markedP pl.e₁)

include inv dat move in
/-- **The outer readings before and after BO, read from the marks.** -/
theorem BOData.outer_split (hmo : st.MarksOnce) (fresh : BBFresh Kt st pl) :
    ∃ U₁ U₂ V₁ V₂ : List Item,
      st.frame.outerReading = U₂ ++ V₁ ++ [Sum.inr markTwo] ++ V₂ ++ U₁ ++ [Sum.inr markOne] ∧
      ∀ (ws : List (WRec D)) (om : List ℕ → ℂ),
        (st.frameD (move.cut st.C) (st.bbDataG pl Kt (move.cut st.C) ws (st.boPieces pl Kt) om)).outerReading =
          (U₂ ++ (st.boC₁ pl Kt ++ (st.boC₂ pl Kt).reverse).map Sum.inl ++ U₁ ++ [Sum.inr markOne]) ++
            (V₂ ++ (st.boD₁ pl Kt ++ (st.boD₂ pl Kt).reverse).map Sum.inl ++ V₁ ++ [Sum.inr markTwo]) := by
  have hp := dat.pieces_eq inv move hmo
  obtain ⟨ro, ra, rb⟩ := dat.readings inv (Kt := Kt)
  obtain ⟨lx, ly⟩ := inv.bb_graft_leaves (pl := pl) (Kt := Kt)
  rw [CTree.items_eq_of_leaves lx, fresh.xg_legs] at ra
  rw [CTree.items_eq_of_leaves ly, fresh.yg_legs inv dat.toBBCore] at rb
  obtain ⟨one, two⟩ := dat.side_marks inv move hmo
  -- the old outer reading
  have old : st.frame.outerReading = afterMark (st.deco.reading (st.boO pl)) markOne := by
    rw [Frame.outerReading_one (fr := st.frame) hp]
    rfl
  have once : (itemRights (st.deco.reading (st.boO pl))).Nodup := by
    have h := hmo
    unfold OState.MarksOnce at h
    rw [old] at h
    exact ((itemRights_afterMark _ _).symm.trans h).nodup_iff.mpr (by decide)
  -- the new outer reading
  have new : ∀ (ws : List (WRec D)) (om : List ℕ → ℂ),
      (st.frameD (move.cut st.C) (st.bbDataG pl Kt (move.cut st.C) ws (st.boPieces pl Kt) om)).outerReading =
        afterMark ((st.bbDeco pl Kt).reading (if st.boFirst pl Kt then pl.w₁ :: pl.L₁ else pl.w₂ :: pl.L₂))
          markOne ++
        afterMark ((st.bbDeco pl Kt).reading (if st.boFirst pl Kt then pl.w₂ :: pl.L₂ else pl.w₁ :: pl.L₁))
          markTwo := by
    intro ws om
    have hps : (st.frameD (move.cut st.C) (st.bbDataG pl Kt (move.cut st.C) ws (st.boPieces pl Kt) om)).pieces =
        st.boSides pl Kt := by
      rw [dat.frameD_pieces inv move.bbCut, OState.boPieces, hp, List.flatMap_cons, List.flatMap_nil,
        List.append_nil]
      simp only [Piece.splitFace, ite_true]
    unfold OState.boSides at hps
    split_ifs at hps ⊢ <;> rw [Frame.outerReading_two hps] <;> rfl
  by_cases first : st.boFirst pl Kt = true
  · rw [ite_eq_left first] at one
    rw [ite_eq_left first] at two
    rw [ra] at one
    rw [rb] at two
    have h₁ : Sum.inr markOne ∈ st.seg (st.bbH₂ pl) ++ st.deco.chain (st.bbRe₁ pl) (pl.w₁ :: pl.L₁) := by
      simp only [List.mem_append] at one ⊢
      rcases one with (h | h) | h
      · exact .inr h
      · exact absurd h (inr_not_mem_map_inl _ _)
      · exact .inl h
    have h₂ : Sum.inr markTwo ∈ st.seg (st.bbH₁ pl) ++ st.deco.chain (st.bbRe₂ pl) (pl.w₂ :: pl.L₂) := by
      simp only [List.mem_append] at two ⊢
      rcases two with (h | h) | h
      · exact .inr h
      · exact absurd h (inr_not_mem_map_inl _ _)
      · exact .inl h
    rw [ro] at once
    obtain ⟨U₁, U₂, V₁, V₂, e₀, eA, eB⟩ := bo_split (Xc := st.deco.chain (st.bbRe₁ pl) (pl.w₁ :: pl.L₁))
      (Yc := st.deco.chain (st.bbRe₂ pl) (pl.w₂ :: pl.L₂)) (zI := intervalLegs (st.bbI pl))
      (zJ := intervalLegs (st.bbJ pl)) (c := pl.zLx ++ pl.zpx.reverse) (d := pl.zpy ++ pl.zLy.reverse) h₁ h₂ once
    refine ⟨U₁, U₂, V₁, V₂, by rw [old, ro, e₀], fun ws om => ?_⟩
    rw [new, ite_eq_left first, ite_eq_left first, ra, rb]
    simp only [OState.boC₁, OState.boC₂, OState.boD₁, OState.boD₂, BBPlan.cupC₁, BBPlan.cupC₂, BBPlan.cupD₁,
      BBPlan.cupD₂, ite_eq_left first]
    rw [eA, show intervalLegs (st.bbJ pl) ++ pl.zpy ++ pl.zLy.reverse = intervalLegs (st.bbJ pl) ++
      (pl.zpy ++ pl.zLy.reverse) by simp only [List.append_assoc], eB]
  · rw [ite_eq_right first] at one
    rw [ite_eq_right first] at two
    rw [rb] at one
    rw [ra] at two
    have h₁ : Sum.inr markOne ∈ st.seg (st.bbH₁ pl) ++ st.deco.chain (st.bbRe₂ pl) (pl.w₂ :: pl.L₂) := by
      simp only [List.mem_append] at one ⊢
      rcases one with (h | h) | h
      · exact .inr h
      · exact absurd h (inr_not_mem_map_inl _ _)
      · exact .inl h
    have h₂ : Sum.inr markTwo ∈ st.seg (st.bbH₂ pl) ++ st.deco.chain (st.bbRe₁ pl) (pl.w₁ :: pl.L₁) := by
      simp only [List.mem_append] at two ⊢
      rcases two with (h | h) | h
      · exact .inr h
      · exact absurd h (inr_not_mem_map_inl _ _)
      · exact .inl h
    have hro : st.deco.reading (st.boO pl) =
        (st.deco.chain (st.bbRe₂ pl) (pl.w₂ :: pl.L₂) ++
          ((intervalLegs (st.bbJ pl)).map Sum.inl ++ st.seg (st.bbH₂ pl))) ++
        (st.deco.chain (st.bbRe₁ pl) (pl.w₁ :: pl.L₁) ++
          ((intervalLegs (st.bbI pl)).map Sum.inl ++ st.seg (st.bbH₁ pl))) := by
      rw [ro]
      simp only [List.append_assoc]
    have onceHT := once
    rw [hro] at onceHT
    have onceTH : (itemRights (st.deco.chain (st.bbRe₁ pl) (pl.w₁ :: pl.L₁) ++
        ((intervalLegs (st.bbI pl)).map Sum.inl ++ st.seg (st.bbH₁ pl)) ++
        st.deco.chain (st.bbRe₂ pl) (pl.w₂ :: pl.L₂) ++
        ((intervalLegs (st.bbJ pl)).map Sum.inl ++ st.seg (st.bbH₂ pl)))).Nodup := by
      refine (List.Perm.nodup_iff ?_).mp onceHT
      simp only [itemRights_append, itemRights_map_inl, List.nil_append]
      refine List.perm_iff_count.mpr fun a => ?_
      simp only [List.count_append]
      omega
    obtain ⟨U₁, U₂, V₁, V₂, e₀, eA, eB⟩ := bo_split (Xc := st.deco.chain (st.bbRe₂ pl) (pl.w₂ :: pl.L₂))
      (Yc := st.deco.chain (st.bbRe₁ pl) (pl.w₁ :: pl.L₁)) (sh₁ := st.seg (st.bbH₂ pl))
      (sh₂ := st.seg (st.bbH₁ pl)) (zI := intervalLegs (st.bbJ pl)) (zJ := intervalLegs (st.bbI pl))
      (c := pl.zpy ++ pl.zLy.reverse) (d := pl.zLx ++ pl.zpx.reverse) h₁ h₂ onceTH
    refine ⟨U₁, U₂, V₁, V₂, ?_, fun ws om => ?_⟩
    · have mem : Sum.inr markOne ∈ (st.deco.chain (st.bbRe₂ pl) (pl.w₂ :: pl.L₂) ++
          ((intervalLegs (st.bbJ pl)).map Sum.inl ++ st.seg (st.bbH₂ pl))) ++
          (st.deco.chain (st.bbRe₁ pl) (pl.w₁ :: pl.L₁) ++
            ((intervalLegs (st.bbI pl)).map Sum.inl ++ st.seg (st.bbH₁ pl))) := by
        simp only [List.mem_append] at h₁ ⊢
        (first | (clear * -; tauto) | tauto)
      rw [old, hro, ← afterMark_swap mem onceHT, ← e₀]
      simp only [List.append_assoc]
    · rw [new, ite_eq_right first, ite_eq_right first, ra, rb]
      simp only [OState.boC₁, OState.boC₂, OState.boD₁, OState.boD₂, BBPlan.cupC₁, BBPlan.cupC₂, BBPlan.cupD₁,
        BBPlan.cupD₂, ite_eq_right first]
      rw [show intervalLegs (st.bbJ pl) ++ pl.zpy ++ pl.zLy.reverse = intervalLegs (st.bbJ pl) ++
        (pl.zpy ++ pl.zLy.reverse) by simp only [List.append_assoc], eA, eB]

include inv dat move in
/-- **The regions after BO** read the old regions and the two cups joining the new legs (`bb_region_outer`). -/
theorem BOData.region (hmo : st.MarksOnce) (fresh : BBFresh Kt st pl) {U₁ U₂ V₁ V₂ : List Item}
    (ho : st.frame.outerReading = U₂ ++ V₁ ++ [Sum.inr markTwo] ++ V₂ ++ U₁ ++ [Sum.inr markOne])
    (ho' : (st.frameD (move.cut st.C) (st.bbDataG pl Kt (move.cut st.C) st.whites (st.boPieces pl Kt)
      (st.boMap pl Kt (itemLegs U₂).length (itemLegs U₁).length (itemLegs V₂).length))).outerReading =
        (U₂ ++ (st.boC₁ pl Kt ++ (st.boC₂ pl Kt).reverse).map Sum.inl ++ U₁ ++ [Sum.inr markOne]) ++
          (V₂ ++ (st.boD₁ pl Kt ++ (st.boD₂ pl Kt).reverse).map Sum.inl ++ V₁ ++ [Sum.inr markTwo])) :
    st.BBRegionCond pl Kt (move.cut st.C) st.whites (st.boPieces pl Kt)
      (st.boMap pl Kt (itemLegs U₂).length (itemLegs U₁).length (itemLegs V₂).length) := by
  intro κ ℓ ℓ' hℓ
  have notfresh : ∀ n ∈ st.legs, ℓ' n = ℓ n := fun n hn => hℓ n (fresh.fresh n hn)
  have hp := dat.pieces_eq inv move hmo
  have hwr : ∀ w ∈ st.whites, (st.bbDeco pl Kt).reading w.ds = st.deco.reading w.ds := fun w hw => by
    have hwds : w.ds ∈ st.whites.map (·.ds) := List.mem_map.mpr ⟨w, hw, rfl⟩
    exact inv.bbReading_same (List.mem_append_left _ hwds)
      (dat.re₁_off inv (List.mem_append_left _ hwds) (dat.white_ne inv hw))
      (fun h => inv.face_parts.2.2.2 _ (List.mem_flatten.mpr ⟨_, hwds, h⟩) (List.mem_flatten.mpr
        ⟨_, mem_facePieces dat.piece, List.mem_append_right _ List.mem_cons_self⟩))
  have lens : (st.boD₁ pl Kt).length = (st.boC₂ pl Kt).length ∧ (st.boD₂ pl Kt).length = (st.boC₁ pl Kt).length :=
    fresh.cup_lens (st.boFirst pl Kt)
  refine (bb_region_outer (Kt := Kt) (fr := st.frame) (fr' := st.frameD (move.cut st.C)
    (st.bbDataG pl Kt (move.cut st.C) st.whites (st.boPieces pl Kt)
      (st.boMap pl Kt (itemLegs U₂).length (itemLegs U₁).length (itemLegs V₂).length))) U₁ U₂ V₁ V₂
    (st.boC₁ pl Kt) (st.boC₂ pl Kt) (st.boD₁ pl Kt) (st.boD₂ pl Kt) markOne markTwo κ ℓ ℓ'
    (dat.frameD_whites inv move.bbCut) hwr
    (fun w hw n hn => notfresh n (inv.reading_legs (List.mem_append_left _ (List.mem_map.mpr ⟨w, hw, rfl⟩)) n hn))
    ho ho' rfl ?_ (fun n hn => notfresh n (inv.outer_legs n (ho ▸ hn))) lens.1 lens.2).trans ?_
  · rw [dat.frameD_pieces inv move.bbCut]
    show ((st.boPieces pl Kt).map fun Q => pieceVal Kt Q κ ℓ').prod = (st.pieces.map fun Q => pieceVal Kt Q κ ℓ).prod
    rw [OState.boPieces, hp]
    unfold OState.boSides
    split_ifs <;> simp [Piece.splitFace, pieceVal]
  · exact congrArg (st.frame.regionProd ℓ * st.frame.outerVal Kt κ ℓ * ·) (pl.cup_joins (st.boFirst pl Kt) ℓ')

include move in
/-- **The outer reading after BO** is that of the frame after the move. -/
theorem BOData.outerReading_next {ws : List (WRec D)} {om : List ℕ → ℂ} :
    (st.bbNextG pl Kt (move.cut st.C) ws (st.boPieces pl Kt) om).frame.outerReading =
      (st.frameD (move.cut st.C) (st.bbDataG pl Kt (move.cut st.C) ws (st.boPieces pl Kt) om)).outerReading :=
  OState.bbNext_outerReading

include inv in
/-- **The outer map after BO is plane** on the readings of the two sides from the marks: `boMerge` of the two factors
of the old outer map of one piece (`boMerge_mem`), for cup legs with dual letters. -/
theorem StateInv.bo_merge_plane (hmo : st.MarksOnce) {P : Piece D} (hp : st.pieces = [P]) {U₁ U₂ V₁ V₂ : List Item}
    (ho : st.frame.outerReading = U₂ ++ V₁ ++ [Sum.inr markTwo] ++ V₂ ++ U₁ ++ [Sum.inr markOne])
    {c₁ c₂ d₁ d₂ : List ℕ} (du₁ : WordNode.dualWord (c₂.reverse.map st.ltr) = d₁.map st.ltr)
    (du₂ : WordNode.dualWord (c₁.map st.ltr) = d₂.reverse.map st.ltr) :
    PM.mem (st.legWord (itemLegs ((U₂ ++ (c₁ ++ c₂.reverse).map Sum.inl ++ U₁ ++ [Sum.inr markOne]) ++
        (V₂ ++ (d₁ ++ d₂.reverse).map Sum.inl ++ V₁ ++ [Sum.inr markTwo]))))
      (boMerge st.outerMap (itemLegs U₂).length c₁.length c₂.length (itemLegs U₁).length (itemLegs V₂).length) := by
  -- the old outer map splits at the second mark
  have old := inv.outer_ok
  unfold OState.OuterPlane at old
  rw [hp] at old
  obtain ⟨k, g₁, g₂, hk, h₁, h₂, hR⟩ := old
  have nm₂ : Sum.inr markTwo ∉ U₂ ++ V₁ := by
    intro h
    have h' := hmo
    unfold OState.MarksOnce at h'
    rw [ho] at h'
    have nd := h'.nodup_iff.mpr (by decide)
    simp only [itemRights_append, List.append_assoc] at nd
    have mem := mem_itemRights.mpr h
    rw [itemRights_append] at mem
    simp only [itemRights, List.filterMap_cons, Sum.getRight?_inr, List.filterMap_nil] at nd
    rcases List.mem_append.mp mem with m | m
    · exact (List.nodup_append.mp nd).2.2 _ m _ (by simp) rfl
    · exact (List.nodup_append.mp (List.nodup_append.mp nd).2.1).2.2 _ m _ (by simp) rfl
  have tw : (U₂ ++ V₁ ++ [Sum.inr markTwo] ++ V₂ ++ U₁ ++ [Sum.inr markOne]).takeWhile
      (fun x => decide (x ≠ Sum.inr markTwo)) = U₂ ++ V₁ := by
    rw [show U₂ ++ V₁ ++ [Sum.inr markTwo] ++ V₂ ++ U₁ ++ [Sum.inr markOne] =
      (U₂ ++ V₁) ++ (Sum.inr markTwo :: (V₂ ++ U₁ ++ [Sum.inr markOne])) by
        simp only [List.append_assoc, List.cons_append, List.nil_append],
      List.takeWhile_append_of_pos (fun x hx => by simp only [ne_eq, decide_eq_true_eq]; rintro rfl; exact nm₂ hx)]
    simp
  have hk' : k = (itemLegs U₂ ++ itemLegs V₁).length := by
    rw [hk, ho, tw, itemLegs_append]
  have legsOld : itemLegs st.frame.outerReading = (itemLegs U₂ ++ itemLegs V₁) ++ (itemLegs V₂ ++ itemLegs U₁) := by
    rw [ho]
    simp only [itemLegs_append, show ∀ m : ℕ, itemLegs [Sum.inr m] = [] from fun _ => rfl, List.append_nil,
      List.nil_append, List.append_assoc]
  rw [legsOld, hk', List.take_left' rfl] at h₁
  rw [legsOld, hk', List.drop_left' rfl] at h₂
  have hg₁ : PM.mem ((itemLegs U₂).map st.ltr ++ (itemLegs V₁).map st.ltr) g₁ := by
    simpa only [OState.legWord, List.map_append] using h₁
  have hg₂ : PM.mem ((itemLegs V₂).map st.ltr ++ (itemLegs U₁).map st.ltr) g₂ := by
    simpa only [OState.legWord, List.map_append] using h₂
  have hR' : ∀ l, st.outerMap l = g₁ (l.take ((itemLegs U₂).map st.ltr ++ (itemLegs V₁).map st.ltr).length) *
      g₂ (l.drop ((itemLegs U₂).map st.ltr ++ (itemLegs V₁).map st.ltr).length) := by
    intro l
    rw [hR l, hk']
    simp only [List.length_append, List.length_map]
  have mem := boMerge_mem PM (A₁ := c₁.map st.ltr) (A₂ := c₂.reverse.map st.ltr) hg₁ hg₂ hR'
  rw [du₁, du₂] at mem
  simp only [itemLegs_append, itemLegs_map_inl, show ∀ m : ℕ, itemLegs [Sum.inr m] = [] from fun _ => rfl,
    List.append_nil, OState.legWord, List.map_append, List.length_map] at mem ⊢
  simpa only [List.append_assoc, List.length_reverse] using mem

include inv dat move in
/-- **The outer region after BO is plane**: `boMerge` of the two factors of the old outer map (`boMerge_mem`). -/
theorem BOData.outer_ok (hmo : st.MarksOnce) (fresh : BBFresh Kt st pl) {U₁ U₂ V₁ V₂ : List Item}
    (ho : st.frame.outerReading = U₂ ++ V₁ ++ [Sum.inr markTwo] ++ V₂ ++ U₁ ++ [Sum.inr markOne])
    (ho' : (st.frameD (move.cut st.C) (st.bbDataG pl Kt (move.cut st.C) st.whites (st.boPieces pl Kt)
      (st.boMap pl Kt (itemLegs U₂).length (itemLegs U₁).length (itemLegs V₂).length))).outerReading =
        (U₂ ++ (st.boC₁ pl Kt ++ (st.boC₂ pl Kt).reverse).map Sum.inl ++ U₁ ++ [Sum.inr markOne]) ++
          (V₂ ++ (st.boD₁ pl Kt ++ (st.boD₂ pl Kt).reverse).map Sum.inl ++ V₁ ++ [Sum.inr markTwo])) :
    (st.bbNextG pl Kt (move.cut st.C) st.whites (st.boPieces pl Kt)
      (st.boMap pl Kt (itemLegs U₂).length (itemLegs U₁).length (itemLegs V₂).length)).OuterPlane Kt PM := by
  have hp := dat.pieces_eq inv move hmo
  have mem := inv.bo_merge_plane hmo hp ho (c₁ := st.boC₁ pl Kt) (c₂ := st.boC₂ pl Kt) (d₁ := st.boD₁ pl Kt)
    (d₂ := st.boD₂ pl Kt) (fresh.cup_duals (st.boFirst pl Kt)).1 (fresh.cup_duals (st.boFirst pl Kt)).2
  -- the new outer region has two pieces
  have hnew : (st.bbNextG pl Kt (move.cut st.C) st.whites (st.boPieces pl Kt)
      (st.boMap pl Kt (itemLegs U₂).length (itemLegs U₁).length (itemLegs V₂).length)).pieces =
      (st.boSides pl Kt).map (Piece.pullTo (move.cut st.C).flag) := by
    show (st.boPieces pl Kt).map (Piece.pullTo (move.cut st.C).flag) = _
    rw [OState.boPieces, hp, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    simp only [Piece.splitFace, ite_true]
  unfold OState.OuterPlane
  rw [hnew]
  unfold OState.boSides
  split_ifs <;>
  · change PM.mem (st.legWord (itemLegs (st.bbNextG pl Kt (move.cut st.C) st.whites (st.boPieces pl Kt)
      (st.boMap pl Kt (itemLegs U₂).length (itemLegs U₁).length (itemLegs V₂).length)).frame.outerReading))
      (st.boMap pl Kt (itemLegs U₂).length (itemLegs U₁).length (itemLegs V₂).length)
    rw [BOData.outerReading_next move, ho']
    exact mem

end Region

end SymPlGH.Decision.Even.Open
