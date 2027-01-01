module

public import SymPlGH.Decision.Even.Open.StateBLFrame

/-!
# The records, the outer darts and the marked darts after a black leaf petal

Theorem 42.1, Section 14 and Lemma 14.9: a black leaf petal merges and splits no vertex and
no face, so the lists of the state after the move are the old lists restricted to the surviving darts
(`LeafAt.recInv`): the bigon vanishes, `u` vanishes, the hub loses the bigon and its corner in it, `W` loses the mate
of `blU` and the corner of `u`, and every other list restricts (`BLBase.bl_blacks_eq`, `bl_whites_eq`,
`bl_outers_eq`, `BLBase.bl_records`, from the records of the two ends supplied by the shape of the ends). The outer
darts and the marked darts after the move are those of the cut (`bl_outer_iff`, `bl_marked_iff`), so
the selector data pass to the state after the move (`bl_sel`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Source.Permutation
open SymPlGH.Decision.Even (PlaneMaps)

variable {D : Type} [Fintype D] [DecidableEq D]

section Lists

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {st : OState D} (inv : StateInv Kt letters decs PM st) {pl : BBPlan D} {s : Bool} (dat : BLBase st pl s)
  {K : OpenCut st.S st.C} (hK : st.BBCut pl K)

include inv dat hK in
/-- **The black faces after the move** are the black faces of the cut: the bigon vanishes. -/
theorem BLBase.bl_blacks_eq {ws : List (WRec D)} {ps : List (Piece D)} {om : List ℕ → ℂ} :
    (st.blNext pl Kt s K ws ps om).blacks = restrictLists K.flag st.blacks := by
  show pl.restB.map (pullList K.flag) = _
  have out₁ : ∀ e, K.flag e ≠ pl.e₁ := fun e h => ((hK _).mp ⟨e, h⟩).1 rfl
  have out₂ : ∀ e, K.flag e ≠ st.bbE₂ pl := fun e h => ((hK _).mp ⟨e, h⟩).2.1 rfl
  have bigon : nonemptyPull K.flag [pl.e₁, st.bbE₂ pl] = [] := by
    unfold nonemptyPull
    rw [ite_eq_left (by rw [pullList_cons_out _ out₁, pullList_cons_out _ out₂]; rfl)]
  rw [restrictLists, dat.blacks, List.flatMap_cons, bigon, List.nil_append,
    flatMap_nonemptyPull_eq_map _ fun L hL => pullList_ne_nil_of_all _
      (inv.records.blackCycle L (dat.memRestB hL)).1.ne_nil fun x hx => dat.surv_restB inv hK hL hx]

end Lists

/-- **The inner white faces after the move** are those of the cut, when the faces keep their lists and each keeps a
dart. -/
theorem bl_whites_eq {st : OState D} {pl : BBPlan D} {Kt : OpenKit} {s : Bool} {K : OpenCut st.S st.C}
    {ws : List (WRec D)} (hws : ws.map (·.ds) = st.whites.map (·.ds))
    (hsurv : ∀ L ∈ st.whites.map (·.ds), ∃ x ∈ L, ∃ e, K.flag e = x) {ps : List (Piece D)}
    {om : List ℕ → ℂ} :
    (st.blNext pl Kt s K ws ps om).whites.map (·.ds) = restrictLists K.flag (st.whites.map (·.ds)) := by
  show (ws.map fun w => (⟨pullList K.flag w.ds, w.R⟩ : WRec _)).map (·.ds) = _
  rw [restrictLists, flatMap_nonemptyPull_eq_map _ fun L hL => by
    obtain ⟨x, hx, e, he⟩ := hsurv L hL
    exact pullList_ne_nil_of_mem _ hx he, ← hws, List.map_map, List.map_map]
  rfl

/-- **The outer faces after the move** are those of the cut, when the pieces are kept and each face keeps a dart. -/
theorem bl_outers_eq {st : OState D} {pl : BBPlan D} {Kt : OpenKit} {s : Bool} {K : OpenCut st.S st.C}
    (hsurv : ∀ L ∈ facePieces st.pieces, ∃ x ∈ L, ∃ e, K.flag e = x) {ws : List (WRec D)} {om : List ℕ → ℂ} :
    facePieces (st.blNext pl Kt s K ws st.pieces om).pieces = restrictLists K.flag (facePieces st.pieces) := by
  show facePieces (st.pieces.map (Piece.pullTo K.flag)) = _
  rw [facePieces_map_pullTo, restrictLists, flatMap_nonemptyPull_eq_map _ fun L hL => by
    obtain ⟨x, hx, e, he⟩ := hsurv L hL
    exact pullList_ne_nil_of_mem _ hx he]

section Cut

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {st : OState D} (inv : StateInv Kt letters decs PM st) {pl : BBPlan D} {s : Bool} (dat : BLBase st pl s)
  (move : LeafAt st.S st.OuterP st.markedP (st.blU pl s))
  {ws : List (WRec D)} {ps : List (Piece D)} {om : List ℕ → ℂ}

include inv dat move in
/-- **The records after a black leaf petal**, from the vertex records and the white faces of the cut. -/
theorem BLBase.bl_records
    (hv : (st.blNext pl Kt s (move.cut st.C) ws ps om).verts.map (fun v => (v.root, v.ds)) =
      (move.cut st.C).rootVerts (restrictLists (move.cut st.C).flag (vertLists (st.verts.map fun v => (v.root, v.ds)))))
    (hw : (st.blNext pl Kt s (move.cut st.C) ws ps om).whites.map (·.ds) =
      restrictLists (move.cut st.C).flag (st.whites.map (·.ds)))
    (ho : facePieces (st.blNext pl Kt s (move.cut st.C) ws ps om).pieces =
      restrictLists (move.cut st.C).flag (facePieces st.pieces)) :
    RecInv (st.blNext pl Kt s (move.cut st.C) ws ps om).S (st.blNext pl Kt s (move.cut st.C) ws ps om).C
      ((st.blNext pl Kt s (move.cut st.C) ws ps om).verts.map fun v => (v.root, v.ds))
      (st.blNext pl Kt s (move.cut st.C) ws ps om).blacks
      ((st.blNext pl Kt s (move.cut st.C) ws ps om).whites.map (·.ds))
      (facePieces (st.blNext pl Kt s (move.cut st.C) ws ps om).pieces) := by
  rw [hv, dat.bl_blacks_eq inv (dat.leafCut inv move), hw, ho]
  exact move.recInv st.C inv.records

include inv move in
/-- **The outer darts after a black leaf petal** are those of the cut. -/
theorem bl_outer_iff
    (ho : facePieces (st.blNext pl Kt s (move.cut st.C) ws ps om).pieces =
      restrictLists (move.cut st.C).flag (facePieces st.pieces)) (e : (move.cut st.C).Dart) :
    (st.blNext pl Kt s (move.cut st.C) ws ps om).OuterP e ↔ (move.cut st.C).outerOf st.OuterP e := by
  rw [LeafAt.outerOf_iff st.C move inv.records (fun _ => Iff.rfl) e]
  change OuterListed (facePieces (st.blNext pl Kt s (move.cut st.C) ws ps om).pieces) e ↔ _
  rw [ho]

include inv move in
/-- **The marked darts after a black leaf petal** are those of the cut, when every record after the move carries a
mark exactly when one of its darts is an old marked dart. -/
theorem bl_marked_iff
    (hv : (st.blNext pl Kt s (move.cut st.C) ws ps om).verts.map (fun v => (v.root, v.ds)) =
      (move.cut st.C).rootVerts (restrictLists (move.cut st.C).flag (vertLists (st.verts.map fun v => (v.root, v.ds)))))
    (hrec : ∀ v ∈ (st.blNext pl Kt s (move.cut st.C) ws ps om).verts,
      (Sum.inr markOne ∈ v.tree.items ∨ Sum.inr markTwo ∈ v.tree.items) ↔
        ∃ f ∈ v.root :: v.ds, st.markedP ((move.cut st.C).flag f)) (e : (move.cut st.C).Dart) :
    (st.blNext pl Kt s (move.cut st.C) ws ps om).markedP e ↔ (move.cut st.C).MarkedOf st.markedP e := by
  rw [LeafAt.markedOf_iff st.C move inv.records e, ← hv]
  constructor
  · rintro ⟨v, hv', he, hm⟩
    exact ⟨(v.root, v.ds), List.mem_map.mpr ⟨v, hv', rfl⟩, List.mem_cons.mpr he, (hrec v hv').mp hm⟩
  · rintro ⟨p, hp, he, hf⟩
    obtain ⟨v, hv', rfl⟩ := List.mem_map.mp hp
    exact ⟨v, hv', List.mem_cons.mp he, (hrec v hv').mpr hf⟩

include inv move in
/-- **The selector data after a black leaf petal.** -/
theorem bl_sel
    (hv : (st.blNext pl Kt s (move.cut st.C) ws ps om).verts.map (fun v => (v.root, v.ds)) =
      (move.cut st.C).rootVerts (restrictLists (move.cut st.C).flag (vertLists (st.verts.map fun v => (v.root, v.ds)))))
    (hrec : ∀ v ∈ (st.blNext pl Kt s (move.cut st.C) ws ps om).verts,
      (Sum.inr markOne ∈ v.tree.items ∨ Sum.inr markTwo ∈ v.tree.items) ↔
        ∃ f ∈ v.root :: v.ds, st.markedP ((move.cut st.C).flag f))
    (ho : facePieces (st.blNext pl Kt s (move.cut st.C) ws ps om).pieces =
      restrictLists (move.cut st.C).flag (facePieces st.pieces)) :
    OpenSelectorData (st.blNext pl Kt s (move.cut st.C) ws ps om).S (st.blNext pl Kt s (move.cut st.C) ws ps om).C
      (st.blNext pl Kt s (move.cut st.C) ws ps om).OuterP (st.blNext pl Kt s (move.cut st.C) ws ps om).markedP := by
  have ho' : (st.blNext pl Kt s (move.cut st.C) ws ps om).OuterP = (move.cut st.C).outerOf st.OuterP :=
    funext fun e => propext (bl_outer_iff inv move ho e)
  have hm' : (st.blNext pl Kt s (move.cut st.C) ws ps om).markedP = (move.cut st.C).MarkedOf st.markedP :=
    funext fun e => propext (bl_marked_iff inv move hv hrec e)
  rw [ho', hm']
  exact LeafAt.cut_data st.C move inv.sel

end Cut

/-! ### The faces of the cut, `W` inner -/

section Inner

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {st : OState D} (inv : StateInv Kt letters decs PM st) {pl : BBPlan D} {s : Bool} (dat : BLBase st pl s)
  {w : D} {L : List D} {R : List ℕ → ℂ} {restW : List (WRec D)}
  (hWi : st.whites = ⟨st.S.right (st.blU pl s) :: st.blR pl s :: w :: L, R⟩ :: restW)
  {K : OpenCut st.S st.C} (hK : st.BBCut pl K)

include inv dat hWi hK in
/-- Every inner white face keeps a dart, `W` its run. -/
theorem BLBase.surv_whites_inner : ∀ L' ∈ st.whites.map (·.ds), ∃ x ∈ L', ∃ e, K.flag e = x := by
  have hW := BLBase.memW_inner hWi
  intro L' hL'
  by_cases hne : L' = st.S.right (st.blU pl s) :: st.blR pl s :: w :: L
  · rw [hne]
    exact ⟨w, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self),
      dat.surv_run inv hW hK w List.mem_cons_self⟩
  · obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil L' (inv.white_face (List.mem_append_left _ hL')).1.ne_nil
    exact ⟨x, hx, dat.surv_face inv hW hK (List.mem_append_left _ hL') hne x hx⟩

include inv dat hWi hK in
/-- Every outer face keeps its darts, `W` being inner. -/
theorem BLBase.surv_outers_inner : ∀ L' ∈ facePieces st.pieces, ∃ x ∈ L', ∃ e, K.flag e = x := by
  have hW := BLBase.memW_inner hWi
  intro L' hL'
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil L' (inv.white_face (List.mem_append_right _ hL')).1.ne_nil
  exact ⟨x, hx, dat.surv_face inv hW hK (List.mem_append_right _ hL') (BLBase.outer_ne inv hWi hL') x hx⟩

end Inner

end SymPlGH.Decision.Even.Open
