module

public import SymPlGH.Decision.Even.Open.StateM2Step
public import SymPlGH.Decision.Even.Open.BigonMerge
public import SymPlGH.Decision.Even.Open.RecInvBigon

/-!
# The state after the merge of a white bigon

Theorem 14.10 (the unshaded bigon with distinct hosts; at the end the new cyclic product is
`Q_y X P_x Y`), on the open state, after the host visit has made the
deleted corner `Q` of `y` bare. The disk is the white bigon `B = [d, φ d]` (`φ` the face walk). Its vertex `x` holds
`d`: the black corner at `d` (the surviving `P`, in the black face `F₁` of `right d`), the white corner of the disk at
`left⁻¹ d` (reading the first side `a` of the root strip of `x` and the first sides `c` of the stack), the black corner
at `left⁻² d` (the deleted `P`, in the black face `F₂` of `right (φ d)`) with the stack on its stem, and the white
corner beyond it at `left⁻³ d` (reading the second sides of the stack first). Its vertex `y` holds `φ d`: the black
corner at `φ d` (the surviving `Q`, in `F₂`), the empty white corner of the disk at `right d`, and the bare black
corner at `left⁻¹ (right d)` (the deleted `Q`, in `F₁`).

The merge deletes the two edges of the disk (`BigonAt.cut`). On the surviving darts:

* the corners of `x` around the disk merge into one black corner at `left⁻² d`, named as the surviving `P`; those of
  `y` merge at `left⁻¹ (right d)`, named as the surviving `Q` (`OState.mgCname`);
* the tree of `x` loses the stack and the deleted `P`, the tree of `y` the deleted `Q` (`OState.mgX'`, `OState.mgY'`);
* `F₁` and `F₂` merge (`OState.mgData`), the disk vanishes;
* the white corner beyond the stem reads the first side of the root strip where it read the second sides of the stack
  (`OState.mgSeg`), and the map of its face reads the old map of the disk there (`OState.mgCompose`).

* `MergePlan`, `OState.mgData`, `OState.mgNext`: the state after the merge.
* `MergeData`: the data of a merge in a state.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Source.Permutation
open SymPlGH.Decision.Even (PlaneMaps)

/-- **The plan of a merge**: the disk `[d, φ d]`, the darts of `x` after the deleted `P` and of `y` after the deleted
`Q`, the root strip of `x` (word `W`, sides `a`, `b`), the stack on the stem of the deleted `P`, the other children of
the COPY nodes of `x` and `y`, and the other records, black faces and inner white faces; `F₁` listed from `right d`,
`F₂` from `right (φ d)`. -/
structure MergePlan (D : Type) where
  d : D
  dsX : List D
  dsY : List D
  W : Word
  a : List ℕ
  b : List ℕ
  ps : StripStack
  Tr : CForest
  Ty : CForest
  restV : List (VRec D)
  Fx : List D
  Fy : List D
  restB : List (List D)
  disk : List ℕ → ℂ
  restW : List (WRec D)

/-- **The old map of the disk**, read on the first sides of the stack (`γ`) and the first side of the root strip read
backwards (`α`). -/
def MergePlan.O {D : Type} (pl : MergePlan D) (γ α : List ℕ) : ℂ := pl.disk (α.reverse ++ γ)

variable {D : Type} [Fintype D] [DecidableEq D]

namespace OState

variable (st : OState D) (pl : MergePlan D)

/-- The dart of the deleted `P` (the black corner of `x` after the disk). -/
def mgKz : D := st.S.left⁻¹ (st.S.left⁻¹ pl.d)

/-- The dart of the deleted `Q` (the black corner of `y` after the disk). -/
def mgKb : D := st.S.left⁻¹ (st.S.right pl.d)

/-- The white corner beyond the stem of the deleted `P`. -/
def mgBeyond : D := st.S.left⁻¹ (st.mgKz pl)

/-- The record of `x` before the merge: the root strip of its visit above a COPY node whose first child is the stack
on the stem of the deleted `P`. -/
def mgX : VRec D :=
  ⟨pl.d, st.S.left⁻¹ pl.d :: st.mgKz pl :: pl.dsX,
    .strip pl.W pl.a pl.b (.copy (.cons (stackOn pl.ps (.leaf (st.cname (st.mgKz pl)))) pl.Tr))⟩

/-- The record of `y` before the merge: the bare deleted `Q` is the first child of its COPY node. -/
def mgY : VRec D :=
  ⟨facePerm st.S pl.d, st.S.right pl.d :: st.mgKb pl :: pl.dsY, .copy (.cons (.leaf (st.cname (st.mgKb pl))) pl.Ty)⟩

/-- The corner names after the merge: the merged corner of `x` takes the name of the surviving `P`, that of `y` the
name of the surviving `Q`. -/
def mgCname : D → ℕ :=
  Function.update (Function.update st.cname (st.mgKb pl) (st.cname (facePerm st.S pl.d))) (st.mgKz pl)
    (st.cname pl.d)

/-- The white corners after the merge: the corner beyond the stem reads the first side of the root strip where it
read the second sides of the stack. -/
def mgSeg : D → List Item :=
  Function.update st.seg (st.mgBeyond pl)
    (pl.a.map Sum.inl ++ (st.seg (st.mgBeyond pl)).drop (stackSecond pl.ps).length)

/-- **The decorations after the merge**, read at the original addresses. -/
def mgDeco : Deco D := ⟨st.S.right, st.C.shore, st.mgCname pl, st.mgSeg pl, st.fringes⟩

/-- The record of `x` after the merge (at the original addresses): the stack and the deleted `P` leave its tree. -/
def mgX' : VRec D :=
  ⟨pl.d, st.S.left⁻¹ pl.d :: st.mgKz pl :: pl.dsX, .strip pl.W pl.a pl.b (.copy pl.Tr)⟩

/-- The record of `y` after the merge (at the original addresses): the deleted `Q` leaves its tree. -/
def mgY' : VRec D := ⟨facePerm st.S pl.d, st.S.right pl.d :: st.mgKb pl :: pl.dsY, .copy pl.Ty⟩

variable (Kt : OpenKit)

/-- **A map reading the old map of the disk** in place of the second sides of the stack: on the indices `l` of the legs
`new` after the merge, the sum over the indices of the second sides of the stack of the old map of the disk times the
old map `R` on the legs `old` before the merge; zero on lists of another length. -/
def mgCompose (old new : List ℕ) (R : List ℕ → ℂ) (l : List ℕ) : ℂ :=
  if l.length = new.length then
    sumVars (fun n => Kt.dim (st.ltr n).1) (stackSecond pl.ps)
      (fun ℓ₁ => pl.O ((stackSecond pl.ps).map ℓ₁).reverse (pl.a.map ℓ₁).reverse * R (old.map ℓ₁))
      (assign (fun _ => 0) new l)
  else 0

/-- The inner white faces after the merge (at the original addresses): the face beyond the stem reads the old map of
the disk. -/
def mgWhitesD : List (WRec D) :=
  pl.restW.map fun w => ⟨w.ds, if st.mgKz pl ∈ w.ds then
    st.mgCompose pl Kt (itemLegs (st.deco.reading w.ds)) (itemLegs ((st.mgDeco pl).reading w.ds)) w.R else w.R⟩

/-- The outer reading after the merge. -/
def mgOuterReading : List Item :=
  Frame.outerReading ⟨st.mgDeco pl, [], [], [], st.pieces, fun _ => 0, st.ltr, [], []⟩

/-- The outer map after the merge: when the face beyond the stem is outer, it reads the old map of the disk. -/
def mgOuterMap : List ℕ → ℂ :=
  if st.mgKz pl ∈ (facePieces st.pieces).flatten then
    st.mgCompose pl Kt (itemLegs st.frame.outerReading) (itemLegs (st.mgOuterReading pl)) st.outerMap
  else st.outerMap

variable {pl} (move : BigonAt st.S st.OuterP pl.d)

/-- **The data of the state after the merge** on the surviving darts. -/
def mgData : CutData D (move.cut st.C).Dart where
  verts := (st.mgX' pl :: st.mgY' pl :: pl.restV).filterMap (VRec.pullTo (move.cut st.C).flag)
  blacks := ((pl.Fx ++ pl.Fy) :: pl.restB).map (pullList (move.cut st.C).flag)
  whites := (st.mgWhitesD pl Kt).map fun w => ⟨pullList (move.cut st.C).flag w.ds, w.R⟩
  pieces := st.pieces.map (Piece.pullTo (move.cut st.C).flag)
  outerMap := st.mgOuterMap pl Kt
  dc := st.mgDeco pl
  ltr := st.ltr
  legs := st.legs.filter fun n => n ∉ stackFirst pl.ps ++ stackSecond pl.ps
  corners := (st.corners.erase (st.cname (st.mgKz pl))).erase (st.cname (st.mgKb pl))

/-- **The state after the merge** of the white bigon `[d, φ d]`. -/
def mgNext : OState (move.cut st.C).Dart := st.onCut (move.cut st.C) (st.mgData Kt move)

end OState

/-- **The data of a merge** in a state: the records of `x` and `y` first, `x` rooted at `d` with the root strip of its
visit above a COPY node whose first child is the stack on the stem of the deleted `P`, `y` rooted at `φ d` with the
bare deleted `Q` as the first child of its COPY node; `F₁` and `F₂` first, listed from `right d` and `right (φ d)`,
with no fringes on the two edges of the disk; the disk first among the inner white faces; `x` on the shore `L`. -/
structure MergeData (st : OState D) (pl : MergePlan D) : Prop where
  verts : st.verts = st.mgX pl :: st.mgY pl :: pl.restV
  blacks : st.blacks = (st.S.right pl.d :: pl.Fx) :: (st.S.right (facePerm st.S pl.d) :: pl.Fy) :: pl.restB
  whites : st.whites = ⟨[pl.d, facePerm st.S pl.d], pl.disk⟩ :: pl.restW
  fringe₁ : st.fringes (st.S.right pl.d) = []
  fringe₂ : st.fringes (st.S.right (facePerm st.S pl.d)) = []
  shoreX : st.C.shore pl.d = false

end SymPlGH.Decision.Even.Open
