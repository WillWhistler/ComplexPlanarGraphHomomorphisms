module

public import SymPlGH.Decision.Even.Open.StateBOFrame

/-!
# The records and the selector data after an outer black bigon

Lemmas 14.5 and 14.9 (the separating bigon), Theorem 42.1 and Section 14, on the open state with the data
`BOData`: the
records after the move are those of the cut of `OuterBigonAt` (`OuterBigonAt.recInv`), the outer face `O` falling into
its two sides (`OuterBigonAt.sideFirst` is the side `A` of `x`, `OuterBigonAt.sideSecond` the side `B` of `y`), in the
order of the marks (`RecInv.perm_outers`); the outer darts, the marked darts and the selector data pass to the state
after the move (`BOData.bo_sel`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Source.Permutation
open SymPlGH.Decision.Even (PlaneMaps)

/-- **The records do not depend on the order of the outer faces.** -/
theorem RecInv.perm_outers {D : Type} {S : PermutationSystem D} {C : S.CheckerboardColouring}
    {verts : List (D × List D)} {blacks whites outers outers' : List (List D)}
    (R : RecInv S C verts blacks whites outers) (h : outers.Perm outers') : RecInv S C verts blacks whites outers' where
  vertCycle := R.vertCycle
  rootBlack := R.rootBlack
  blackCycle := R.blackCycle
  whiteCycle := R.whiteCycle
  outerCycle L hL := R.outerCycle L (h.mem_iff.mpr hL)
  vertNodup := R.vertNodup
  vertCover := R.vertCover
  faceNodup := ((List.Perm.append_left _ h).flatten).nodup_iff.mp R.faceNodup
  face_cover d := ((List.Perm.append_left _ h).flatten).mem_iff.mp (R.face_cover d)

/-- The face lists of appended pieces. -/
theorem facePieces_append {E : Type} : ∀ ps qs : List (Piece E), facePieces (ps ++ qs) = facePieces ps ++ facePieces qs
  | [], _ => rfl
  | .face L :: ps, qs => by rw [List.cons_append, facePieces, facePieces, facePieces_append ps qs, List.cons_append]
  | .tree m t :: ps, qs => by rw [List.cons_append, facePieces, facePieces, facePieces_append ps qs]

/-- The tree pieces of appended pieces. -/
theorem treePieces_append {E : Type} : ∀ ps qs : List (Piece E), treePieces (ps ++ qs) = treePieces ps ++ treePieces qs
  | [], _ => rfl
  | .face L :: ps, qs => by rw [List.cons_append, treePieces, treePieces, treePieces_append ps qs]
  | .tree m t :: ps, qs => by rw [List.cons_append, treePieces, treePieces, treePieces_append ps qs, List.cons_append]

/-- The face lists of pieces with one face split. -/
theorem facePieces_flatMap_splitFace {E : Type} [DecidableEq E] (old : List E) (new : List (Piece E)) :
    ∀ ps : List (Piece E), facePieces (ps.flatMap (Piece.splitFace old new)) =
      (facePieces ps).flatMap fun L => if L = old then facePieces new else [L]
  | [] => rfl
  | .face L :: ps => by
      rw [List.flatMap_cons, facePieces, List.flatMap_cons, ← facePieces_flatMap_splitFace old new ps]
      simp only [Piece.splitFace]
      split_ifs <;> simp [facePieces_append, facePieces]
  | .tree m t :: ps => by
      rw [List.flatMap_cons, facePieces, ← facePieces_flatMap_splitFace old new ps]
      simp [Piece.splitFace, facePieces]

/-- The tree pieces of pieces with one face split into faces. -/
theorem treePieces_flatMap_splitFace {E : Type} [DecidableEq E] (old : List E) {new : List (Piece E)}
    (hnew : treePieces new = []) :
    ∀ ps : List (Piece E), treePieces (ps.flatMap (Piece.splitFace old new)) = treePieces ps
  | [] => rfl
  | .face L :: ps => by
      rw [List.flatMap_cons, treePieces_append, treePieces_flatMap_splitFace old hnew ps]
      simp only [Piece.splitFace]
      split_ifs <;> simp [hnew, treePieces]
  | .tree m t :: ps => by
      rw [List.flatMap_cons, treePieces_append, treePieces_flatMap_splitFace old hnew ps]
      simp [Piece.splitFace, treePieces]

/-- A tree among pieces with one face split into faces is an old tree. -/
theorem mem_tree_of_splitFace {E : Type} [DecidableEq E] {old : List E} {new : List (Piece E)}
    (hnew : ∀ m t, Piece.tree m t ∉ new) {m : ℕ} {t : CTree} {ps : List (Piece E)}
    (h : Piece.tree m t ∈ ps.flatMap (Piece.splitFace old new)) : Piece.tree m t ∈ ps := by
  obtain ⟨P, hP, hPt⟩ := List.mem_flatMap.mp h
  cases P with
  | face L =>
      simp only [Piece.splitFace] at hPt
      split_ifs at hPt
      · exact absurd hPt (hnew m t)
      · simp at hPt
  | tree m' t' =>
      simp only [Piece.splitFace, List.mem_singleton] at hPt
      rw [hPt]
      exact hP

variable {D : Type} [Fintype D] [DecidableEq D]

section RecordsFace

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {st : OState D} (inv : StateInv Kt letters decs PM st) {pl : BBPlan D} {A : List D} (dat : BOFace st pl A)
  (move : OuterBigonAt st.S st.C st.OuterP st.markedP pl.e₁)

include inv dat in
/-- The far end `re₁` lies on no inner white face and on no outer face other than `O`. -/
theorem BOFace.re₁_off {L : List D} (hL : L ∈ st.whites.map (·.ds) ++ facePieces st.pieces)
    (hne : L ≠ st.boOuter pl A) : st.S.right pl.e₁ ∉ L := fun h =>
  hne (inv.face_eq (by rw [List.append_assoc]; exact List.mem_append_right _ hL) dat.memO h List.mem_cons_self)

include inv dat move in
/-- **The inner white faces after BO** are those of the cut. -/
theorem BOFace.whites_eq {ps : List (Piece D)} {om : List ℕ → ℂ} :
    (st.bbDataG pl Kt (move.cut st.C) st.whites ps om).whites.map (·.ds) =
      (st.whites.map (·.ds)).flatMap (move.facesAfter st.C) := by
  have each : ∀ L ∈ st.whites.map (·.ds), move.facesAfter st.C L = [pullList (move.cut st.C).flag L] := by
    intro L hL
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hL
    unfold OuterBigonAt.facesAfter
    rw [ite_eq_right (dat.re₁_off inv (List.mem_append_left _ hL) (dat.white_ne inv hw))]
    unfold nonemptyPull
    rw [ite_eq_right (pullList_ne_nil_of_all _ (inv.records.whiteCycle _ hL).1.ne_nil fun x hx =>
      dat.surv_face inv move.bbCut (List.mem_append_left _ hL) (dat.white_ne inv hw) hx)]
  rw [List.flatMap_congr each]
  simp only [OState.bbDataG, List.map_map]
  induction st.whites with
  | nil => rfl
  | cons w ws ih => simp only [List.map_cons, List.flatMap_cons, List.singleton_append, ih, Function.comp_apply]

include inv dat move in
/-- **The black faces after BO** are those of the cut: the bigon vanishes. -/
theorem BOFace.blacks_eq {ws : List (WRec D)} {ps : List (Piece D)} {om : List ℕ → ℂ} :
    (st.bbDataG pl Kt (move.cut st.C) ws ps om).blacks = st.blacks.flatMap (move.facesAfter st.C) := by
  obtain ⟨c₁, -⟩ := dat.mates_white inv
  have off : ∀ L ∈ st.blacks, st.S.right pl.e₁ ∉ L := fun L hL h => by
    have := (inv.records.blackCycle L hL).2 _ h
    rw [show st.C.faceColour (st.S.right pl.e₁) = false from c₁] at this
    exact absurd this (by decide)
  have each : ∀ L ∈ st.blacks, move.facesAfter st.C L = nonemptyPull (move.cut st.C).flag L := fun L hL => by
    unfold OuterBigonAt.facesAfter
    rw [ite_eq_right (off L hL)]
  rw [List.flatMap_congr each, dat.blacks, List.flatMap_cons]
  have bigon : nonemptyPull (move.cut st.C).flag [pl.e₁, st.bbE₂ pl] = [] := by
    unfold nonemptyPull
    rw [move.pullList_bigon st.C (dat.bigonCycle inv).1 List.mem_cons_self, ite_eq_left rfl]
  rw [bigon, List.nil_append, flatMap_nonemptyPull_eq_map _ fun L hL =>
    pullList_ne_nil_of_all _ (inv.records.blackCycle L (dat.memRestB hL)).1.ne_nil fun x hx =>
      dat.surv_restB inv move.bbCut hL hx]
  rfl

include inv dat move in
/-- **The two sides of the outer face** are the parts of `O` cut at the far ends of the bigon; the side of `x` is
dropped when no dart of it survives. -/
theorem BOFace.facesAfter_O : move.facesAfter st.C (st.boOuter pl A) =
    nonemptyPull (move.cut st.C).flag A ++ [pullList (move.cut st.C).flag (pl.w₂ :: pl.L₂)] := by
  obtain ⟨cyc, -⟩ := dat.cycO inv
  have nd := cyc.nodup
  unfold OState.boOuter at nd
  have notA : st.bbRe₂ pl ∉ A := fun h =>
    (List.nodup_append.mp nd).2.2 _ (List.mem_cons_of_mem _ h) _ List.mem_cons_self rfl
  have cut : cutAt (st.S.right pl.e₁) (st.boOuter pl A) = A ++ st.bbRe₂ pl :: pl.w₂ :: pl.L₂ := by
    unfold OState.boOuter
    exact cutAt_head _ _
  have idx : (A ++ st.bbRe₂ pl :: pl.w₂ :: pl.L₂).idxOf (st.S.right (facePerm st.S pl.e₁)) = A.length := by
    rw [show st.S.right (facePerm st.S pl.e₁) = st.bbRe₂ pl from rfl, List.idxOf_append_of_notMem notA]
    show _ + (st.bbRe₂ pl :: pl.w₂ :: pl.L₂).idxOf (st.bbRe₂ pl) = _
    rw [List.idxOf_cons_self, Nat.add_zero]
  have first : OuterBigonAt.sideFirst st.S pl.e₁ (st.boOuter pl A) = A := by
    unfold OuterBigonAt.sideFirst
    first | rw [cut, idx, List.take_left' rfl] | (rw [cut]; dsimp only; rw [idx, List.take_left' rfl])
  have second : OuterBigonAt.sideSecond st.S pl.e₁ (st.boOuter pl A) = pl.w₂ :: pl.L₂ := by
    unfold OuterBigonAt.sideSecond
    rw [cut, idx, show A.length + 1 = (A ++ [st.bbRe₂ pl]).length by simp,
      show A ++ st.bbRe₂ pl :: pl.w₂ :: pl.L₂ = (A ++ [st.bbRe₂ pl]) ++ pl.w₂ :: pl.L₂ by simp, List.drop_left' rfl]
  have neB : pullList (move.cut st.C).flag (pl.w₂ :: pl.L₂) ≠ [] :=
    pullList_ne_nil_of_all _ (List.cons_ne_nil _ _) fun x hx => dat.surv_side inv move.bbCut (.inr hx)
  have hB : nonemptyPull (move.cut st.C).flag (pl.w₂ :: pl.L₂) = [pullList (move.cut st.C).flag (pl.w₂ :: pl.L₂)] := by
    unfold nonemptyPull
    rw [ite_eq_right neB]
  unfold OuterBigonAt.facesAfter
  rw [ite_eq_left (show st.S.right pl.e₁ ∈ st.boOuter pl A from List.mem_cons_self), first, second, hB]

include inv dat move in
/-- **The outer faces after BO** are those of the cut, for pieces in place of `O` whose faces are its sides after the
move. -/
theorem BOFace.outers_split {ws : List (WRec D)} {om : List ℕ → ℂ} {sides : List (Piece D)}
    (hs : (nonemptyPull (move.cut st.C).flag A ++ [pullList (move.cut st.C).flag (pl.w₂ :: pl.L₂)]).Perm
      ((facePieces sides).map (pullList (move.cut st.C).flag))) :
    ((facePieces st.pieces).flatMap (move.facesAfter st.C)).Perm
      (facePieces (st.bbDataG pl Kt (move.cut st.C) ws
        (st.pieces.flatMap (Piece.splitFace (st.boOuter pl A) sides)) om).pieces) := by
  have each : ∀ L ∈ facePieces st.pieces, L ≠ st.boOuter pl A →
      move.facesAfter st.C L = [pullList (move.cut st.C).flag L] := by
    intro L hL hne
    unfold OuterBigonAt.facesAfter
    rw [ite_eq_right (dat.re₁_off inv (List.mem_append_right _ hL) hne)]
    unfold nonemptyPull
    rw [ite_eq_right (pullList_ne_nil_of_all _ (inv.records.outerCycle L hL).1.ne_nil fun x hx =>
      dat.surv_face inv move.bbCut (List.mem_append_right _ hL) hne hx)]
  show List.Perm _ (facePieces ((st.pieces.flatMap (Piece.splitFace (st.boOuter pl A) sides)).map
    (Piece.pullTo (move.cut st.C).flag)))
  rw [facePieces_map_pullTo, facePieces_flatMap_splitFace, List.map_flatMap]
  refine List.Perm.flatMap_left _ fun L hL => ?_
  by_cases hO : L = st.boOuter pl A
  · subst hO
    rw [ite_eq_left rfl, dat.facesAfter_O inv move]
    exact hs
  · rw [ite_eq_right hO, each L hL hO]
    rfl

end RecordsFace

section Records

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {st : OState D} (inv : StateInv Kt letters decs PM st) {pl : BBPlan D} (dat : BOData st pl)
  (move : OuterBigonAt st.S st.C st.OuterP st.markedP pl.e₁)

include inv move in
/-- The two far ends of the bigon lie on one face. -/
theorem BOData.parallel :
    (facePerm st.S).SameCycle (st.S.right pl.e₁) (st.S.right (facePerm st.S pl.e₁)) :=
  move.parallel st.C inv.sel

include inv dat in
/-- The right neighbour of the first bigon dart lies on no face other than the outer face. -/
theorem BOData.re₁_off {L : List D} (hL : L ∈ st.whites.map (·.ds) ++ facePieces st.pieces)
    (hne : L ≠ st.boO pl) : st.S.right pl.e₁ ∉ L := dat.toFace.re₁_off inv hL hne

include inv dat move in
/-- The white faces after the black-outer move are the faces after the bigon move of the white
    faces. -/
theorem BOData.whites_eq {ps : List (Piece D)} {om : List ℕ → ℂ} :
    (st.bbDataG pl Kt (move.cut st.C) st.whites ps om).whites.map (·.ds) =
      (st.whites.map (·.ds)).flatMap (move.facesAfter st.C) := dat.toFace.whites_eq inv move

include inv dat move in
/-- The black faces after the black-outer move are the faces after the bigon move of the black
    faces. -/
theorem BOData.blacks_eq {ws : List (WRec D)} {ps : List (Piece D)} {om : List ℕ → ℂ} :
    (st.bbDataG pl Kt (move.cut st.C) ws ps om).blacks = st.blacks.flatMap (move.facesAfter st.C) :=
  dat.toFace.blacks_eq inv move

include inv dat move in
/-- **The two sides of the outer face** are the parts of `O` cut at the far ends of the bigon. -/
theorem BOData.facesAfter_O : move.facesAfter st.C (st.boO pl) =
    [pullList (move.cut st.C).flag (pl.w₁ :: pl.L₁), pullList (move.cut st.C).flag (pl.w₂ :: pl.L₂)] := by
  have neA : pullList (move.cut st.C).flag (pl.w₁ :: pl.L₁) ≠ [] :=
    pullList_ne_nil_of_all _ (List.cons_ne_nil _ _) fun x hx => dat.surv_side inv move.bbCut (.inl hx)
  rw [show st.boO pl = st.boOuter pl (pl.w₁ :: pl.L₁) from rfl, dat.toFace.facesAfter_O inv move]
  unfold nonemptyPull
  rw [ite_eq_right neA]
  rfl

include inv dat move in
/-- **The outer faces after BO** are those of the cut, in the order of the marks. -/
theorem BOData.outers_perm {ws : List (WRec D)} {om : List ℕ → ℂ} :
    ((facePieces st.pieces).flatMap (move.facesAfter st.C)).Perm
      (facePieces (st.bbDataG pl Kt (move.cut st.C) ws (st.boPieces pl Kt) om).pieces) := by
  have neA : pullList (move.cut st.C).flag (pl.w₁ :: pl.L₁) ≠ [] :=
    pullList_ne_nil_of_all _ (List.cons_ne_nil _ _) fun x hx => dat.surv_side inv move.bbCut (.inl hx)
  refine dat.toFace.outers_split inv move ?_
  unfold nonemptyPull
  rw [ite_eq_right neA]
  unfold OState.boSides
  split_ifs
  · simp only [facePieces, List.map_cons, List.map_nil, List.singleton_append]
    exact List.Perm.refl _
  · simp only [facePieces, List.map_cons, List.map_nil, List.singleton_append]
    exact List.Perm.swap _ _ _

end Records

section Next

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {st : OState D} (inv : StateInv Kt letters decs PM st) {pl : BBPlan D} (dat : BOData st pl)
  (move : OuterBigonAt st.S st.C st.OuterP st.markedP pl.e₁) {om : List ℕ → ℂ}

include inv dat move in
/-- **The records after BO.** -/
theorem BOData.bo_records : RecInv (move.cut st.C).map (move.cut st.C).colouring
    ((st.bbDataG pl Kt (move.cut st.C) st.whites (st.boPieces pl Kt) om).verts.map fun v => (v.root, v.ds))
    (st.bbDataG pl Kt (move.cut st.C) st.whites (st.boPieces pl Kt) om).blacks
    ((st.bbDataG pl Kt (move.cut st.C) st.whites (st.boPieces pl Kt) om).whites.map (·.ds))
    (facePieces (st.bbDataG pl Kt (move.cut st.C) st.whites (st.boPieces pl Kt) om).pieces) := by
  rw [dat.bb_verts_eq inv move.bbCut, dat.blacks_eq inv move, dat.whites_eq inv move]
  exact (move.recInv st.C inv.records (BOData.parallel inv move)).perm_outers (dat.outers_perm inv move)

include inv dat move in
/-- **The outer darts after BO** are those of the cut. -/
theorem BOData.bo_outer_iff (e : (move.cut st.C).Dart) :
    (st.bbNextG pl Kt (move.cut st.C) st.whites (st.boPieces pl Kt) om).OuterP e ↔
      (move.cut st.C).outerOf st.OuterP e := by
  rw [OuterBigonAt.outerOf_iff st.C move inv.records (BOData.parallel inv move) (fun _ => Iff.rfl) e]
  change OuterListed (facePieces (st.bbDataG pl Kt (move.cut st.C) st.whites (st.boPieces pl Kt) om).pieces) e ↔ _
  exact ⟨fun ⟨L, hL, he⟩ => ⟨L, (dat.outers_perm inv move).mem_iff.mpr hL, he⟩,
    fun ⟨L, hL, he⟩ => ⟨L, (dat.outers_perm inv move).mem_iff.mp hL, he⟩⟩

include inv dat move in
/-- **The marked darts after BO** are those of the cut. -/
theorem BOData.bo_marked_iff (e : (move.cut st.C).Dart) :
    (st.bbNextG pl Kt (move.cut st.C) st.whites (st.boPieces pl Kt) om).markedP e ↔
      (move.cut st.C).MarkedOf st.markedP e := by
  rw [OuterBigonAt.markedOf_iff st.C move inv.records (BOData.parallel inv move) e,
    ← dat.bb_verts_eq inv move.bbCut (ws := st.whites) (ps := st.boPieces pl Kt) (om := om)]
  constructor
  · rintro ⟨v, hv, he, hm⟩
    exact ⟨(v.root, v.ds), List.mem_map.mpr ⟨v, hv, rfl⟩, List.mem_cons.mpr he,
      (dat.bb_marked_rec inv move.bbCut (ws := st.whites) (ps := st.boPieces pl Kt) (om := om) hv).mp hm⟩
  · rintro ⟨p, hp, he, hf⟩
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hp
    exact ⟨v, hv, List.mem_cons.mp he,
      (dat.bb_marked_rec inv move.bbCut (ws := st.whites) (ps := st.boPieces pl Kt) (om := om) hv).mpr hf⟩

include inv dat move in
/-- **The selector data after BO.** -/
theorem BOData.bo_sel :
    OpenSelectorData (st.bbNextG pl Kt (move.cut st.C) st.whites (st.boPieces pl Kt) om).S
      (st.bbNextG pl Kt (move.cut st.C) st.whites (st.boPieces pl Kt) om).C
      (st.bbNextG pl Kt (move.cut st.C) st.whites (st.boPieces pl Kt) om).OuterP
      (st.bbNextG pl Kt (move.cut st.C) st.whites (st.boPieces pl Kt) om).markedP := by
  have ho : (st.bbNextG pl Kt (move.cut st.C) st.whites (st.boPieces pl Kt) om).OuterP =
      (move.cut st.C).outerOf st.OuterP := funext fun e => propext (dat.bo_outer_iff inv move e)
  have hm : (st.bbNextG pl Kt (move.cut st.C) st.whites (st.boPieces pl Kt) om).markedP =
      (move.cut st.C).MarkedOf st.markedP := funext fun e => propext (dat.bo_marked_iff inv move e)
  rw [ho, hm]
  exact OuterBigonAt.cut_data st.C move inv.sel

end Next

section NextFace

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {st : OState D} (inv : StateInv Kt letters decs PM st) {pl : BBPlan D} {A : List D} (dat : BOFace st pl A)
  (move : OuterBigonAt st.S st.C st.OuterP st.markedP pl.e₁) {ps : List (Piece D)} {om : List ℕ → ℂ}

include inv dat move in
/-- An inner white face after BO reads as before. -/
theorem BOFace.bo_white_reading {w : WRec D} (hw : w ∈ st.whites) :
    (st.bbNextG pl Kt (move.cut st.C) st.whites ps om).deco.reading
      (pullList (move.cut st.C).flag w.ds) = st.deco.reading w.ds := by
  have hwds : w.ds ∈ st.whites.map (·.ds) := List.mem_map.mpr ⟨w, hw, rfl⟩
  rw [OState.bbNext_reading, pullList_map_of_surv _ fun x hx => dat.surv_face inv move.bbCut
    (List.mem_append_left _ hwds) (dat.white_ne inv hw) hx]
  exact inv.bbReading_same (List.mem_append_left _ hwds)
    (dat.re₁_off inv (List.mem_append_left _ hwds) (dat.white_ne inv hw))
    (fun h => inv.face_parts.2.2.2 _ (List.mem_flatten.mpr ⟨_, hwds, h⟩) (List.mem_flatten.mpr
      ⟨_, mem_facePieces dat.piece, List.mem_append_right _ List.mem_cons_self⟩))

include inv dat move in
/-- **The inner white faces after BO read no mark.** -/
theorem BOFace.bo_inner_marks : ∀ w ∈ (st.bbNextG pl Kt (move.cut st.C) st.whites ps om).whites,
    Sum.inr markOne ∉ (st.bbNextG pl Kt (move.cut st.C) st.whites ps om).deco.reading w.ds ∧
      Sum.inr markTwo ∉ (st.bbNextG pl Kt (move.cut st.C) st.whites ps om).deco.reading w.ds := by
  intro w hw
  obtain ⟨w₀, hw₀, rfl⟩ := List.mem_map.mp hw
  rw [dat.bo_white_reading inv move hw₀]
  exact inv.inner_marks _ hw₀

include inv dat move in
/-- **The region maps of the inner white faces after BO are plane**: they and their readings are kept. -/
theorem BOFace.bo_region_mem : ∀ w ∈ (st.bbNextG pl Kt (move.cut st.C) st.whites ps om).whites,
    PM.mem ((st.bbNextG pl Kt (move.cut st.C) st.whites ps om).legWord
      (itemLegs ((st.bbNextG pl Kt (move.cut st.C) st.whites ps om).deco.reading w.ds))) w.R := by
  intro w hw
  obtain ⟨w₀, hw₀, rfl⟩ := List.mem_map.mp hw
  show PM.mem (st.legWord (itemLegs ((st.bbNextG pl Kt (move.cut st.C) st.whites ps om).deco.reading
    (pullList (move.cut st.C).flag w₀.ds)))) w₀.R
  rw [dat.bo_white_reading inv move hw₀]
  exact inv.region_mem _ hw₀

end NextFace

section NextData

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {st : OState D} (inv : StateInv Kt letters decs PM st) {pl : BBPlan D} (dat : BOData st pl)
  (move : OuterBigonAt st.S st.C st.OuterP st.markedP pl.e₁) {om : List ℕ → ℂ}

include inv dat move in
/-- After an outer black bigon the reading of every white face is unchanged. -/
theorem BOData.bo_white_reading {w : WRec D} (hw : w ∈ st.whites) :
    (st.bbNextG pl Kt (move.cut st.C) st.whites (st.boPieces pl Kt) om).deco.reading
      (pullList (move.cut st.C).flag w.ds) = st.deco.reading w.ds := dat.toFace.bo_white_reading inv move hw

include inv dat move in
/-- After the black-outer move, no white face carries either of the two marks. -/
theorem BOData.bo_inner_marks : ∀ w ∈ (st.bbNextG pl Kt (move.cut st.C) st.whites (st.boPieces pl Kt) om).whites,
    Sum.inr markOne ∉ (st.bbNextG pl Kt (move.cut st.C) st.whites (st.boPieces pl Kt) om).deco.reading w.ds ∧
      Sum.inr markTwo ∉ (st.bbNextG pl Kt (move.cut st.C) st.whites (st.boPieces pl Kt) om).deco.reading w.ds :=
  dat.toFace.bo_inner_marks inv move

include inv dat move in
/-- After the black-outer move, every white face lies in the region of the marking. -/
theorem BOData.bo_region_mem : ∀ w ∈ (st.bbNextG pl Kt (move.cut st.C) st.whites (st.boPieces pl Kt) om).whites,
    PM.mem ((st.bbNextG pl Kt (move.cut st.C) st.whites (st.boPieces pl Kt) om).legWord
      (itemLegs ((st.bbNextG pl Kt (move.cut st.C) st.whites (st.boPieces pl Kt) om).deco.reading w.ds))) w.R :=
  dat.toFace.bo_region_mem inv move

end NextData

end SymPlGH.Decision.Even.Open
