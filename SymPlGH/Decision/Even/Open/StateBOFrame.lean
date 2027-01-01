module

public import SymPlGH.Decision.Even.Open.StateBO

/-!
# The frame after an outer black bigon

Lemmas 14.5 and 14.9 (the separating bigon), on the open state with the outer face of the bigon
(`BOFace`, the run `A` on the side of `x` possibly empty) or the data `BOData`: the outer face `O = re₁ :: A ++ re₂ ::
B` holds both far ends of the bigon. On the surviving darts of the cut of `OuterBigonAt`:

* the darts of the two sides `A`, `B`, of the inner white faces and of the other outer faces survive;
* the inner white faces are kept and read as before, and the outer pieces are `O` replaced by pieces whose faces are
  its sides (`BOFace.frameD_whites`, `BOFace.frameD_split`, `BOData.frameD_pieces`);
* `O` reads the entries of `B`, the fringes of `e₂` with the corner `h₂`, the entries of `A`, the fringes of `e₁` with
  the corner `h₁`; the side `A` reads its entries, the graft at `P_x` and the corner `h₂`, the side `B` its entries,
  the graft at `Q_y` and the corner `h₁` (`BOFace.reading_O`, `BOFace.reading_B`, `BOData.readings`, from
  `bo_reading_old` and `bo_reading_side`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Source.Permutation
open SymPlGH.Decision.Even (PlaneMaps)

/-- **Consecutive darts of a run inside a cycle list** follow the permutation. -/
theorem IsCycleList.pairs_of_infix {α : Type} {p : Equiv.Perm α} :
    ∀ {P M : List α} {a : α} {R : List α}, IsCycleList p (P ++ a :: R ++ M) → ∀ pr ∈ pairsOf a R, p pr.2 = pr.1
  | _, _, _, [], _, pr, h => absurd h List.not_mem_nil
  | P, M, a, r :: R, hc, pr, h => by
      simp only [pairsOf, List.mem_cons] at h
      rcases h with rfl | h
      · exact (show IsCycleList p (P ++ a :: r :: (R ++ M)) by simpa using hc).step_of_append
      · exact IsCycleList.pairs_of_infix (P := P ++ [a]) (M := M) (by simpa using hc) pr h

/-- In a cycle list `x :: L ++ y :: M`, the permutation moves the last dart of `x :: L` to `y`. -/
theorem IsCycleList.run_next {α : Type} {p : Equiv.Perm α} {x y : α} {L M : List α}
    (h : IsCycleList p (x :: L ++ y :: M)) : p ((x :: L).getLast (List.cons_ne_nil _ _)) = y := by
  have e : x :: L ++ y :: M = (x :: L).dropLast ++ (x :: L).getLast (List.cons_ne_nil _ _) :: y :: M := by
    conv_lhs => rw [← List.dropLast_append_getLast (List.cons_ne_nil x L)]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  rw [e] at h
  exact h.step_of_append

variable {D : Type} [Fintype D] [DecidableEq D]

section Face

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {st : OState D} (inv : StateInv Kt letters decs PM st) {pl : BBPlan D} {A : List D} (dat : BOFace st pl A)

include inv dat in
/-- The outer face of the bigon is a white cycle of the face walk. -/
theorem BOFace.cycO :
    IsCycleList (facePerm st.S) (st.boOuter pl A) ∧ ∀ x ∈ st.boOuter pl A, st.C.faceColour x = false :=
  inv.records.outerCycle _ (mem_facePieces dat.piece)

include dat in
/-- The outer face of the black-outer move is a face of the state. -/
theorem BOFace.memO : st.boOuter pl A ∈ st.blacks ++ st.whites.map (·.ds) ++ facePieces st.pieces :=
  List.mem_append_right _ (mem_facePieces dat.piece)

include inv dat in
/-- **The darts of the two sides are none of the four removed darts.** -/
theorem BOFace.side_keep {z : D} (hz : z ∈ A ∨ z ∈ pl.w₂ :: pl.L₂) :
    z ≠ pl.e₁ ∧ z ≠ st.bbE₂ pl ∧ z ≠ st.bbRe₁ pl ∧ z ≠ st.bbRe₂ pl := by
  obtain ⟨cyc, white⟩ := dat.cycO inv
  have nd := cyc.nodup
  have inO : z ∈ st.boOuter pl A := by
    unfold OState.boOuter
    rcases hz with h | h
    · exact List.mem_cons_of_mem _ (List.mem_append_left _ h)
    · exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ h))
  obtain ⟨n₁, n₂⟩ := dat.not_bigon inv (white z inO)
  unfold OState.boOuter at nd
  obtain ⟨ndA, ndB, apart⟩ := List.nodup_append.mp nd
  refine ⟨n₁, n₂, ?_, ?_⟩
  · rcases hz with h | h
    · exact fun e => (List.nodup_cons.mp ndA).1 (e ▸ h)
    · exact fun e => apart _ List.mem_cons_self _ (List.mem_cons_of_mem _ h) e.symm
  · rcases hz with h | h
    · exact fun e => apart _ (List.mem_cons_of_mem _ h) _ List.mem_cons_self e
    · exact fun e => (List.nodup_cons.mp ndB).1 (e ▸ h)

include inv dat in
/-- **The darts of the other faces are none of the four removed darts**: the inner white faces and the outer faces
other than `O` hold neither the bigon (black) nor the far ends (on `O`). -/
theorem BOFace.face_keep {L : List D} (hL : L ∈ st.whites.map (·.ds) ++ facePieces st.pieces)
    (hne : L ≠ st.boOuter pl A) {z : D} (hz : z ∈ L) :
    z ≠ pl.e₁ ∧ z ≠ st.bbE₂ pl ∧ z ≠ st.bbRe₁ pl ∧ z ≠ st.bbRe₂ pl := by
  have hL' : L ∈ st.blacks ++ st.whites.map (·.ds) ++ facePieces st.pieces := by
    rw [List.append_assoc]; exact List.mem_append_right _ hL
  have white : st.C.faceColour z = false := by
    rcases List.mem_append.mp hL with h | h
    · exact (inv.records.whiteCycle L h).2 z hz
    · exact (inv.records.outerCycle L h).2 z hz
  obtain ⟨n₁, n₂⟩ := dat.not_bigon inv white
  refine ⟨n₁, n₂, fun e => hne (inv.face_eq hL' dat.memO hz (by rw [e]; exact List.mem_cons_self)), fun e => ?_⟩
  exact hne (inv.face_eq hL' dat.memO hz (by
    rw [e]; unfold OState.boOuter; exact List.mem_append_right _ List.mem_cons_self))

variable {K : OpenCut st.S st.C} (hK : st.BBCut pl K)

include inv dat hK in
/-- Every dart of the two sides survives the cut. -/
theorem BOFace.surv_side {z : D} (hz : z ∈ A ∨ z ∈ pl.w₂ :: pl.L₂) : ∃ e, K.flag e = z := by
  obtain ⟨n₁, n₂, n₃, n₄⟩ := dat.side_keep inv hz
  exact BBCore.surv_of hK n₁ n₂ n₃ n₄

include inv dat hK in
/-- Every dart of the faces other than the outer face survives the cut. -/
theorem BOFace.surv_face {L : List D} (hL : L ∈ st.whites.map (·.ds) ++ facePieces st.pieces)
    (hne : L ≠ st.boOuter pl A) {z : D} (hz : z ∈ L) : ∃ e, K.flag e = z := by
  obtain ⟨n₁, n₂, n₃, n₄⟩ := dat.face_keep inv hL hne hz
  exact BBCore.surv_of hK n₁ n₂ n₃ n₄

include inv dat in
/-- No inner white face is the outer face of the bigon. -/
theorem BOFace.white_ne {w : WRec D} (hw : w ∈ st.whites) : w.ds ≠ st.boOuter pl A := fun e => by
  have hwds : w.ds ∈ st.whites.map (·.ds) := List.mem_map.mpr ⟨w, hw, rfl⟩
  have ne := (inv.records.whiteCycle _ hwds).1.ne_nil
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ ne
  exact inv.face_parts.2.2.2 x (List.mem_flatten.mpr ⟨_, hwds, hx⟩)
    (List.mem_flatten.mpr ⟨_, mem_facePieces dat.piece, show x ∈ st.boOuter pl A from e ▸ hx⟩)

include inv dat hK in
/-- **The inner white faces after BO** at the original addresses are the old ones. -/
theorem BOFace.frameD_whites {ps : List (Piece D)} {om : List ℕ → ℂ} :
    (st.frameD K (st.bbDataG pl Kt K st.whites ps om)).whites = st.whites := by
  show ((st.whites.map fun w => (⟨pullList K.flag w.ds, w.R⟩ : WRec _)).map
    fun w => (⟨w.ds.map K.flag, w.R⟩ : WRec D)) = _
  rw [List.map_map]
  conv_rhs => rw [← List.map_id st.whites]
  refine List.map_congr_left fun w hw => ?_
  simp only [Function.comp_apply, id]
  rw [pullList_map_of_surv _ fun x hx => dat.surv_face inv hK
    (List.mem_append_left _ (List.mem_map.mpr ⟨w, hw, rfl⟩)) (dat.white_ne inv hw) hx]

include inv dat hK in
/-- **The outer pieces after BO** at the original addresses: `O` replaced by pieces whose faces are its sides. -/
theorem BOFace.frameD_split {ws : List (WRec D)} {om : List ℕ → ℂ} {sides : List (Piece D)}
    (hs : ∀ L, Piece.face L ∈ sides → L = A ∨ L = pl.w₂ :: pl.L₂) :
    (st.frameD K (st.bbDataG pl Kt K ws (st.pieces.flatMap (Piece.splitFace (st.boOuter pl A) sides)) om)).pieces =
      st.pieces.flatMap (Piece.splitFace (st.boOuter pl A) sides) := by
  show ((st.pieces.flatMap (Piece.splitFace (st.boOuter pl A) sides)).map (Piece.pullTo K.flag)).map
    (Piece.map K.flag) = _
  rw [List.map_map]
  conv_rhs => rw [← List.map_id (st.pieces.flatMap (Piece.splitFace (st.boOuter pl A) sides))]
  refine List.map_congr_left fun P hP => ?_
  obtain ⟨P₀, hP₀, hPP⟩ := List.mem_flatMap.mp hP
  have sideSurv : ∀ L, Piece.face L ∈ sides → ∀ x ∈ L, ∃ e, K.flag e = x := by
    intro L hL x hx
    rcases hs L hL with rfl | rfl
    · exact dat.surv_side inv hK (.inl hx)
    · exact dat.surv_side inv hK (.inr hx)
  cases P₀ with
  | face L =>
      simp only [Piece.splitFace] at hPP
      split_ifs at hPP with h
      · cases P with
        | face L' =>
            simp only [Function.comp_apply, Piece.pullTo, Piece.map, id]
            rw [pullList_map_of_surv _ (sideSurv L' hPP)]
        | tree m t => rfl
      · rw [List.mem_singleton.mp hPP]
        simp only [Function.comp_apply, Piece.pullTo, Piece.map, id]
        rw [pullList_map_of_surv _ fun x hx => dat.surv_face inv hK
          (List.mem_append_right _ (mem_facePieces hP₀)) h hx]
  | tree m t =>
      simp only [Piece.splitFace, List.mem_singleton] at hPP
      rw [hPP]
      rfl

end Face

section Frame

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {st : OState D} (inv : StateInv Kt letters decs PM st) {pl : BBPlan D} (dat : BOData st pl)
  (move : OuterBigonAt st.S st.C st.OuterP st.markedP pl.e₁)

include inv dat in
/-- The outer face of the black-outer move is a white face cycle. -/
theorem BOData.cycO : IsCycleList (facePerm st.S) (st.boO pl) ∧ ∀ x ∈ st.boO pl, st.C.faceColour x = false :=
  dat.toFace.cycO inv

include dat in
/-- The outer face of the black-outer move is a face of the state. -/
theorem BOData.memO : st.boO pl ∈ st.blacks ++ st.whites.map (·.ds) ++ facePieces st.pieces := dat.toFace.memO

include inv dat in
/-- The darts of the white sides are not among the four cut darts. -/
theorem BOData.side_keep {z : D} (hz : z ∈ pl.w₁ :: pl.L₁ ∨ z ∈ pl.w₂ :: pl.L₂) :
    z ≠ pl.e₁ ∧ z ≠ st.bbE₂ pl ∧ z ≠ st.bbRe₁ pl ∧ z ≠ st.bbRe₂ pl := dat.toFace.side_keep inv hz

include inv dat in
/-- The darts of every face other than the outer one are not among the four cut darts. -/
theorem BOData.face_keep {L : List D} (hL : L ∈ st.whites.map (·.ds) ++ facePieces st.pieces)
    (hne : L ≠ st.boO pl) {z : D} (hz : z ∈ L) :
    z ≠ pl.e₁ ∧ z ≠ st.bbE₂ pl ∧ z ≠ st.bbRe₁ pl ∧ z ≠ st.bbRe₂ pl := dat.toFace.face_keep inv hL hne hz

variable {K : OpenCut st.S st.C} (hK : st.BBCut pl K)

include inv dat hK in
/-- Every dart of the two sides survives the cut. -/
theorem BOData.surv_side {z : D} (hz : z ∈ pl.w₁ :: pl.L₁ ∨ z ∈ pl.w₂ :: pl.L₂) : ∃ e, K.flag e = z :=
  dat.toFace.surv_side inv hK hz

include inv dat hK in
/-- Every dart of the faces other than the outer face survives the cut. -/
theorem BOData.surv_face {L : List D} (hL : L ∈ st.whites.map (·.ds) ++ facePieces st.pieces)
    (hne : L ≠ st.boO pl) {z : D} (hz : z ∈ L) : ∃ e, K.flag e = z :=
  dat.toFace.surv_face inv hK hL hne hz

include inv dat in
/-- No white face record is the outer face. -/
theorem BOData.white_ne {w : WRec D} (hw : w ∈ st.whites) : w.ds ≠ st.boO pl := dat.toFace.white_ne inv hw

include inv dat hK in
/-- The white faces of the framed state are the white faces of the state. -/
theorem BOData.frameD_whites {ps : List (Piece D)} {om : List ℕ → ℂ} :
    (st.frameD K (st.bbDataG pl Kt K st.whites ps om)).whites = st.whites :=
  dat.toFace.frameD_whites inv hK

include inv dat hK in
/-- **The outer pieces after BO** at the original addresses: `O` replaced by its two sides. -/
theorem BOData.frameD_pieces {ws : List (WRec D)} {om : List ℕ → ℂ} :
    (st.frameD K (st.bbDataG pl Kt K ws (st.boPieces pl Kt) om)).pieces = st.boPieces pl Kt :=
  dat.toFace.frameD_split inv hK fun L hL => by
    unfold OState.boSides at hL
    split_ifs at hL <;> simp only [List.mem_cons, Piece.face.injEq, List.not_mem_nil, or_false] at hL <;> tauto

end Frame

/-! ### The readings -/

section ReadingsFace

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {st : OState D} (inv : StateInv Kt letters decs PM st) {pl : BBPlan D} {A : List D} (dat : BOFace st pl A)

/-- The pairing at a dart before `v` in the face walk ends at the corner before `v`. -/
theorem OState.right_of_facePerm (st : OState D) {u v : D} (h : facePerm st.S u = v) :
    st.deco.right u = st.S.left⁻¹ v := by
  rw [← h]
  show st.S.right u = st.S.left⁻¹ (st.S.left (st.S.right u))
  simp

include inv dat in
/-- The run of the side of `x` ends at the dart paired with the corner `h₂`. -/
theorem BOFace.right_last_A :
    st.deco.right ((st.bbRe₁ pl :: A).getLast (List.cons_ne_nil _ _)) = st.bbH₂ pl := by
  obtain ⟨cyc, -⟩ := dat.cycO inv
  unfold OState.boOuter at cyc
  exact st.right_of_facePerm cyc.run_next

include inv dat in
/-- The run of the side of `y` ends at the dart paired with the corner `h₁`. -/
theorem BOFace.right_last_B :
    st.deco.right ((pl.w₂ :: pl.L₂).getLast (List.cons_ne_nil _ _)) = st.bbH₁ pl := by
  obtain ⟨cyc, -⟩ := dat.cycO inv
  unfold OState.boOuter at cyc
  have rot := cyc.rotate (st.bbRe₁ pl :: A).length
  rw [List.rotate_append_length_eq] at rot
  have h := rot.run_next
  rw [List.getLast_cons (List.cons_ne_nil _ _)] at h
  exact st.right_of_facePerm h

include inv dat in
/-- **The reading of the outer face** (`bo_reading_old`). -/
theorem BOFace.reading_O :
    st.deco.reading (st.boOuter pl A) = st.deco.chain (st.bbRe₂ pl) (pl.w₂ :: pl.L₂) ++
      ((intervalLegs (st.bbJ pl)).map Sum.inl ++ st.seg (st.bbH₂ pl)) ++ st.deco.chain (st.bbRe₁ pl) A ++
      ((intervalLegs (st.bbI pl)).map Sum.inl ++ st.seg (st.bbH₁ pl)) := by
  unfold OState.boOuter
  exact bo_reading_old st.deco A pl.L₂ (st.C.pairInvolutive pl.e₁) (st.C.pairInvolutive _)
    (dat.right_last_A inv) (dat.right_last_B inv)

include inv dat in
/-- **The reading of the side of `y` after the move** (`bo_reading_side`): its entries, the graft at `Q_y` and the
corner `h₁`. -/
theorem BOFace.reading_B :
    (st.bbDeco pl Kt).reading (pl.w₂ :: pl.L₂) =
      st.deco.chain (st.bbRe₂ pl) (pl.w₂ :: pl.L₂) ++ (st.bbYg pl Kt).items ++ st.seg (st.bbH₁ pl) := by
  obtain ⟨cyc, -⟩ := dat.cycO inv
  have nd := cyc.nodup
  unfold OState.boOuter at cyc nd
  have hO : ∀ z ∈ pl.w₂ :: pl.L₂, z ≠ st.bbRe₁ pl ∧ z ≠ st.bbRe₂ pl := by
    intro z hz
    obtain ⟨-, ndB, apart⟩ := List.nodup_append.mp nd
    exact ⟨fun e => apart _ List.mem_cons_self _ (List.mem_cons_of_mem _ hz) e.symm,
      fun e => (List.nodup_cons.mp ndB).1 (e ▸ hz)⟩
  have run₂ : (st.bbDeco pl Kt).chain pl.w₂ pl.L₂ = st.deco.chain pl.w₂ pl.L₂ := by
    refine Deco.chain_congr_pairs st.deco (st.bbDeco pl Kt) pl.w₂ pl.L₂ fun pr hpr => ?_
    have step := (show IsCycleList (facePerm st.S) ((st.bbRe₁ pl :: A ++ [st.bbRe₂ pl]) ++
      pl.w₂ :: pl.L₂ ++ []) by simpa using cyc).pairs_of_infix pr hpr
    have hm : pr.1 ∈ pl.w₂ :: pl.L₂ := List.mem_cons_of_mem _ (mem_pairsOf_fst hpr)
    show (st.deco.fringeLegs (st.S.right pr.1)).map Sum.inl ++ st.bbSeg pl Kt (st.S.right pr.2) =
      (st.deco.fringeLegs (st.S.right pr.1)).map Sum.inl ++ st.seg (st.S.right pr.2)
    rw [OState.bbSeg_off st pl Kt step (hO _ hm).1 (hO _ hm).2]
  have seg₁ : (st.bbDeco pl Kt).seg (st.bbH₁ pl) =
      st.deco.seg (st.bbE₂ pl) ++ (st.bbYg pl Kt).items ++ st.deco.seg (st.bbH₁ pl) := by
    show st.bbSeg pl Kt (st.bbH₁ pl) = _
    unfold OState.bbSeg
    rw [Function.update_of_ne (dat.h_ne inv), Function.update_self]
    rfl
  exact bo_reading_side (dc := st.deco) (dc' := st.bbDeco pl Kt) pl.L₂ (st.bbYg pl Kt).items rfl
    (st.C.pairInvolutive _) (dat.right_last_B inv) seg₁ run₂ rfl

end ReadingsFace

section Readings

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {st : OState D} (inv : StateInv Kt letters decs PM st) {pl : BBPlan D} (dat : BOData st pl)

include inv dat in
/-- **The readings of the outer face and of its two sides** (`bo_reading_old`, `bo_reading_side`). -/
theorem BOData.readings :
    st.deco.reading (st.boO pl) = st.deco.chain (st.bbRe₂ pl) (pl.w₂ :: pl.L₂) ++
      ((intervalLegs (st.bbJ pl)).map Sum.inl ++ st.seg (st.bbH₂ pl)) ++ st.deco.chain (st.bbRe₁ pl) (pl.w₁ :: pl.L₁) ++
      ((intervalLegs (st.bbI pl)).map Sum.inl ++ st.seg (st.bbH₁ pl)) ∧
    (st.bbDeco pl Kt).reading (pl.w₁ :: pl.L₁) =
      st.deco.chain (st.bbRe₁ pl) (pl.w₁ :: pl.L₁) ++ (st.bbXg pl Kt).items ++ st.seg (st.bbH₂ pl) ∧
    (st.bbDeco pl Kt).reading (pl.w₂ :: pl.L₂) =
      st.deco.chain (st.bbRe₂ pl) (pl.w₂ :: pl.L₂) ++ (st.bbYg pl Kt).items ++ st.seg (st.bbH₁ pl) := by
  obtain ⟨cyc, -⟩ := dat.cycO inv
  have nd := cyc.nodup
  unfold OState.boO at cyc nd
  have hO : ∀ z ∈ pl.w₁ :: pl.L₁, z ≠ st.bbRe₁ pl ∧ z ≠ st.bbRe₂ pl := by
    intro z hz
    obtain ⟨ndA, -, apart⟩ := List.nodup_append.mp nd
    exact ⟨fun e => (List.nodup_cons.mp ndA).1 (e ▸ hz),
      fun e => apart _ (List.mem_cons_of_mem _ hz) _ List.mem_cons_self e⟩
  have run₁ : (st.bbDeco pl Kt).chain pl.w₁ pl.L₁ = st.deco.chain pl.w₁ pl.L₁ := by
    refine Deco.chain_congr_pairs st.deco (st.bbDeco pl Kt) pl.w₁ pl.L₁ fun pr hpr => ?_
    have step := (show IsCycleList (facePerm st.S) ([st.bbRe₁ pl] ++ pl.w₁ :: pl.L₁ ++ st.bbRe₂ pl :: pl.w₂ :: pl.L₂)
      by simpa using cyc).pairs_of_infix pr hpr
    have hm : pr.1 ∈ pl.w₁ :: pl.L₁ := List.mem_cons_of_mem _ (mem_pairsOf_fst hpr)
    show (st.deco.fringeLegs (st.S.right pr.1)).map Sum.inl ++ st.bbSeg pl Kt (st.S.right pr.2) =
      (st.deco.fringeLegs (st.S.right pr.1)).map Sum.inl ++ st.seg (st.S.right pr.2)
    rw [OState.bbSeg_off st pl Kt step (hO _ hm).1 (hO _ hm).2]
  have hl₂' : st.deco.right ((pl.w₁ :: pl.L₁).getLast (List.cons_ne_nil _ _)) = st.bbH₂ pl := by
    rw [← dat.toFace.right_last_A inv, List.getLast_cons (List.cons_ne_nil _ _)]
  have seg₂ : (st.bbDeco pl Kt).seg (st.bbH₂ pl) =
      st.deco.seg pl.e₁ ++ (st.bbXg pl Kt).items ++ st.deco.seg (st.bbH₂ pl) := by
    show st.bbSeg pl Kt (st.bbH₂ pl) = _
    unfold OState.bbSeg
    rw [Function.update_self]
    rfl
  exact ⟨dat.toFace.reading_O inv,
    bo_reading_side (dc := st.deco) (dc' := st.bbDeco pl Kt) pl.L₁ (st.bbXg pl Kt).items rfl
      (st.C.pairInvolutive pl.e₁) hl₂' seg₂ run₁ rfl, dat.toFace.reading_B inv⟩

end Readings

end SymPlGH.Decision.Even.Open
