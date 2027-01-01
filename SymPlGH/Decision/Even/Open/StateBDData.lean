module

public import SymPlGH.Decision.Even.Open.StateBD
public import SymPlGH.Decision.Even.Open.StateBONorm
public import SymPlGH.Decision.Even.Open.StateBDPiece

/-!
# The state after an outer black bigon with a detached end

Lemmas 14.5 and 14.9 (the separating bigon) and Theorem 42.1 (a detached marked tree is retained), on the open
state. When the end `x` (shore `L`) of an outer black bigon has degree two, the side of `x`
is `x` alone: the outer face is `O = re₁ :: re₂ :: w₂ :: L₂`, with no run on the side of `x` (`BDData`, an outer face
`BOFace` with the empty run). After the move `x` is the tree piece rooted at its mark (`OState.bdTree`: its tree
re-rooted at the mark, the graft at `P_x` at the old root); the outer face is replaced by this piece and the side of
`y`, the piece reading `markOne` first (`OState.bdSides`, `OState.bdPieces`), and the outer map is `boMerge` of the old
one (`OState.bdMap`).

* `BDData.frameD_pieces`, `BDData.outers_perm`: the pieces and the outer faces after the move;
* `BDData.bd_records`, `BDData.bd_outer_iff`, `BDData.bd_marked_iff`, `BDData.bd_sel`: the records and the selector
  data after the move are those of the cut.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Source.Permutation
open SymPlGH.Decision.Even (PlaneMaps)

variable {D : Type} [Fintype D] [DecidableEq D]

/-- **The data of an outer black bigon whose end `x` has degree two**: the data of the bigon with `x` of degree two,
and the outer face `O` holding both far ends, listed from `re₁`: `re₂` right after it (no run on the side of `x`),
then the run `w₂ :: L₂` on the side of `y`. -/
structure BDData (st : OState D) (pl : BBPlan D) : Prop extends BDCore st pl where
  piece : Piece.face (st.bbRe₁ pl :: [] ++ st.bbRe₂ pl :: pl.w₂ :: pl.L₂) ∈ st.pieces

/-- The data have the outer face of the bigon with the empty run on the side of `x`. -/
theorem BDData.toFace {st : OState D} {pl : BBPlan D} (dat : BDData st pl) : BOFace st pl [] :=
  ⟨dat.toBBBase, dat.piece⟩

namespace OState

variable (st : OState D) (pl : BBPlan D) (Kt : OpenKit)

/-- **Which piece reads `markOne`** after the move: the detached tree when the white corner of `x` reads it. -/
def bdFirst : Bool := decide (Sum.inr markOne ∈ st.seg pl.e₁)

/-- The mark of `x`. -/
def bdMark : ℕ := if st.bdFirst pl then markOne else markTwo

/-- The mark of the side of `y`. -/
def bdOther : ℕ := if st.bdFirst pl then markTwo else markOne

/-- **The detached tree**: the tree of `x` re-rooted at its mark, with the leaf of `P_x` at the old root and the graft
at `P_x` in place of that leaf. -/
def bdTree : CTree :=
  (pl.Tx.rerootIn (st.bdMark pl) (.leaf (st.cname (st.bbRe₂ pl)))).substAt (st.cname (st.bbRe₂ pl)) (st.bbXg pl Kt)

/-- The pieces in place of the outer face after the move, the piece reading `markOne` first. -/
def bdSides : List (Piece D) :=
  if st.bdFirst pl then [.tree markOne (st.bdTree pl Kt), .face (pl.w₂ :: pl.L₂)]
  else [.face (pl.w₂ :: pl.L₂), .tree markTwo (st.bdTree pl Kt)]

/-- **The outer pieces after BO with `x` detached**: the outer face replaced by the detached tree and the side of
`y`. -/
def bdPieces : List (Piece D) := st.pieces.flatMap (Piece.splitFace (st.boOuter pl []) (st.bdSides pl Kt))

/-- **The outer map after BO with `x` detached**: `boMerge` of the old one, with the numbers of legs of the parts `U₂`,
`U₁`, `V₂` read from the marks and the cups of the piece reading `markOne`. -/
def bdMap (nU₂ nU₁ nV₂ : ℕ) : List ℕ → ℂ :=
  boMerge st.outerMap nU₂ (pl.cupC₁ (st.bdFirst pl)).length (pl.cupC₂ (st.bdFirst pl)).length nU₁ nV₂

end OState

/-- The mark of a black-double move is the first or the second mark. -/
theorem OState.bdMark_is (st : OState D) (pl : BBPlan D) : st.bdMark pl = markOne ∨ st.bdMark pl = markTwo := by
  unfold OState.bdMark
  split_ifs
  · exact .inl rfl
  · exact .inr rfl

/-- The two sides of the outer face after the move hold one face, the side of `y`. -/
theorem OState.bdSides_faces (st : OState D) (pl : BBPlan D) (Kt : OpenKit) :
    facePieces (st.bdSides pl Kt) = [pl.w₂ :: pl.L₂] := by
  unfold OState.bdSides
  split_ifs <;> rfl

/-- The trees of the two sides: the detached tree. -/
theorem OState.bdSides_trees (st : OState D) (pl : BBPlan D) (Kt : OpenKit) :
    treePieces (st.bdSides pl Kt) = [st.bdTree pl Kt] := by
  unfold OState.bdSides
  split_ifs <;> rfl

/-! ### The frame and the records after the move -/

section Records

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {st : OState D} (inv : StateInv Kt letters decs PM st) {pl : BBPlan D} (dat : BDData st pl)
  (move : OuterBigonAt st.S st.C st.OuterP st.markedP pl.e₁)

include inv dat in
/-- **The outer pieces after the move** at the original addresses: the outer face replaced by the detached tree and
the side of `y`. -/
theorem BDData.frameD_pieces {K : OpenCut st.S st.C} (hK : st.BBCut pl K) {ws : List (WRec D)}
    {om : List ℕ → ℂ} :
    (st.frameD K (st.bbDataG pl Kt K ws (st.bdPieces pl Kt) om)).pieces = st.bdPieces pl Kt :=
  dat.toFace.frameD_split inv hK fun L hL => by
    unfold OState.bdSides at hL
    split_ifs at hL <;> simp at hL <;> exact .inr hL

include inv dat move in
/-- **The outer faces after the move** are those of the cut: the side of `y`, and the other outer faces. -/
theorem BDData.outers_perm {ws : List (WRec D)} {om : List ℕ → ℂ} :
    ((facePieces st.pieces).flatMap (move.facesAfter st.C)).Perm
      (facePieces (st.bbDataG pl Kt (move.cut st.C) ws (st.bdPieces pl Kt) om).pieces) := by
  refine dat.toFace.outers_split inv move ?_
  have e : nonemptyPull (move.cut st.C).flag ([] : List D) = [] := by
    unfold nonemptyPull
    simp [pullList]
  rw [e, List.nil_append, OState.bdSides_faces]
  exact List.Perm.refl _

include inv dat move in
/-- **The records after the move.** -/
theorem BDData.bd_records {om : List ℕ → ℂ} : RecInv (move.cut st.C).map (move.cut st.C).colouring
    ((st.bbDataG pl Kt (move.cut st.C) st.whites (st.bdPieces pl Kt) om).verts.map fun v => (v.root, v.ds))
    (st.bbDataG pl Kt (move.cut st.C) st.whites (st.bdPieces pl Kt) om).blacks
    ((st.bbDataG pl Kt (move.cut st.C) st.whites (st.bdPieces pl Kt) om).whites.map (·.ds))
    (facePieces (st.bbDataG pl Kt (move.cut st.C) st.whites (st.bdPieces pl Kt) om).pieces) := by
  rw [dat.bd_verts_eq inv move.bbCut, dat.toFace.blacks_eq inv move, dat.toFace.whites_eq inv move]
  exact (move.recInv st.C inv.records (BOData.parallel inv move)).perm_outers (dat.outers_perm inv move)

include inv dat move in
/-- **The outer darts after the move** are those of the cut. -/
theorem BDData.bd_outer_iff {om : List ℕ → ℂ} (e : (move.cut st.C).Dart) :
    (st.bbNextG pl Kt (move.cut st.C) st.whites (st.bdPieces pl Kt) om).OuterP e ↔
      (move.cut st.C).outerOf st.OuterP e := by
  rw [OuterBigonAt.outerOf_iff st.C move inv.records (BOData.parallel inv move) (fun _ => Iff.rfl) e]
  change OuterListed (facePieces (st.bbDataG pl Kt (move.cut st.C) st.whites (st.bdPieces pl Kt) om).pieces) e ↔ _
  exact ⟨fun ⟨L, hL, he⟩ => ⟨L, (dat.outers_perm inv move).mem_iff.mpr hL, he⟩,
    fun ⟨L, hL, he⟩ => ⟨L, (dat.outers_perm inv move).mem_iff.mp hL, he⟩⟩

include inv dat move in
/-- **The marked darts after the move** are those of the cut. -/
theorem BDData.bd_marked_iff {om : List ℕ → ℂ} (e : (move.cut st.C).Dart) :
    (st.bbNextG pl Kt (move.cut st.C) st.whites (st.bdPieces pl Kt) om).markedP e ↔
      (move.cut st.C).MarkedOf st.markedP e := by
  rw [OuterBigonAt.markedOf_iff st.C move inv.records (BOData.parallel inv move) e,
    ← dat.bd_verts_eq inv move.bbCut (ws := st.whites) (ps := st.bdPieces pl Kt) (om := om)]
  constructor
  · rintro ⟨v, hv, he, hm⟩
    exact ⟨(v.root, v.ds), List.mem_map.mpr ⟨v, hv, rfl⟩, List.mem_cons.mpr he,
      (dat.bd_marked_rec inv move.bbCut (ws := st.whites) (ps := st.bdPieces pl Kt) (om := om) hv).mp hm⟩
  · rintro ⟨p, hp, he, hf⟩
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hp
    exact ⟨v, hv, List.mem_cons.mp he,
      (dat.bd_marked_rec inv move.bbCut (ws := st.whites) (ps := st.bdPieces pl Kt) (om := om) hv).mpr hf⟩

include inv dat move in
/-- **The selector data after the move.** -/
theorem BDData.bd_sel {om : List ℕ → ℂ} :
    OpenSelectorData (st.bbNextG pl Kt (move.cut st.C) st.whites (st.bdPieces pl Kt) om).S
      (st.bbNextG pl Kt (move.cut st.C) st.whites (st.bdPieces pl Kt) om).C
      (st.bbNextG pl Kt (move.cut st.C) st.whites (st.bdPieces pl Kt) om).OuterP
      (st.bbNextG pl Kt (move.cut st.C) st.whites (st.bdPieces pl Kt) om).markedP := by
  have ho : (st.bbNextG pl Kt (move.cut st.C) st.whites (st.bdPieces pl Kt) om).OuterP =
      (move.cut st.C).outerOf st.OuterP := funext fun e => propext (dat.bd_outer_iff inv move e)
  have hm : (st.bbNextG pl Kt (move.cut st.C) st.whites (st.bdPieces pl Kt) om).markedP =
      (move.cut st.C).MarkedOf st.markedP := funext fun e => propext (dat.bd_marked_iff inv move e)
  rw [ho, hm]
  exact OuterBigonAt.cut_data st.C move inv.sel

end Records

end SymPlGH.Decision.Even.Open
