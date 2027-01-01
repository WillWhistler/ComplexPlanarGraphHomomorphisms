module

public import SymPlGH.Decision.Even.Open.StateM2Norm
public import SymPlGH.Decision.Even.Open.M2Step
public import SymPlGH.Decision.Even.Open.M2Region
public import SymPlGH.Decision.Even.Open.RecInvM2
public import SymPlGH.Decision.Even.Open.FreshNames

/-!
# The state after M2

Lemma 14.8 (the contraction): in the normal form for M2 at `d`
(`OState.m2Norm`), with `b = right d`, `c = left d`, `rc = right c` and `ra = left⁻¹ b`, the black face `F` is listed
`b, c, LF₀, a` and the records of `x`, `z`, `x'` come first. The state after the move (`OState.m2Next`) lives on the
surviving darts of the cut of M2 (`M2At.cut`):

* the merged vertex `x ∪ x'` is rooted at `ra`, lists the darts of `x` after `ra` but its last one `b`, then those of
  `x'` after `rc`, and carries the merged root tree `m2Tree` (the strip of the interval word beside the tree of `x'`,
  above the tree of `x`); the other records keep their trees;
* `F` loses `b` and `c`, the white face `W` around `z` (listed `rc, d, …`) loses `rc` and `d`;
* the corner of `ra` takes the name of the corner of `rc`, the edge `a` gains the interval `F_b j_s(T_z) F_c` (`s`
  the shore of `z`) with its legs renamed (`yf`), the first white corner `h` of the merged vertex gains the strip legs `ys` (reversed) and the
  merged white corner `rg = left⁻¹ rc` reads the old white corner of `x` at `b`, the old legs of the interval and the
  old white corner of `x'` (`Sm`);
* the region maps gain the cup joining `yf` to `ys` where the dart `ra` is read (`insertCup`).

The new legs `yf` and `ys` are given with the move: names outside the legs of the state whose letters are those of
the interval word and their flips (`M2Fresh`); the letters of the state do not change.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Source.Permutation

/-! ### Records and pieces read on the surviving darts -/

/-- A record read on the surviving darts of a cut (none when its root does not survive). -/
def VRec.pullTo {D E : Type} (f : E ↪ D) (v : VRec D) : Option (VRec E) :=
  match pullList f (v.root :: v.ds) with
  | [] => none
  | r :: rest => some ⟨r, rest, v.tree⟩

/-- A piece read on the surviving darts of a cut. -/
def Piece.pullTo {D E : Type} (f : E ↪ D) : Piece D → Piece E
  | .face ds => .face (pullList f ds)
  | .tree m t => .tree m t

variable {D : Type} [Fintype D] [DecidableEq D]

namespace OState

variable (Kt : OpenKit) (st : OState D) (d : D) {marked : D → Prop} (move : M2At st.S marked d) (yf ys : List ℕ)

/-! ### The parts of the normal form -/

/-- The record of the first neighbour `x` (the first record of the normal form). -/
def m2PX : VRec D := st.verts.getD 0 (m2Dflt d)

/-- The record of `z`. -/
def m2PZ : VRec D := st.verts.getD 1 (m2Dflt d)

/-- The record of the second neighbour `x'`. -/
def m2PX' : VRec D := st.verts.getD 2 (m2Dflt d)

/-- The other records. -/
def m2PRest : List (VRec D) := st.verts.drop 3

/-- The black face of the move, listed `b, c, LF₀, a`. -/
def m2PF : List D := st.blacks.headD []

/-- The dart `a` of `F` before the corner of `x`. -/
def m2Pa : D := st.S.right (st.S.left⁻¹ (st.S.right d))

/-- The darts of `F` between `c` and `a`. -/
def m2PLF₀ : List D := ((st.m2PF).drop 2).dropLast

/-- The interval of the move: the fringes of `b`, the tree of `z` as a fringe of the shore of `z`, the fringes
of `c`. -/
def m2Fz : List (Bool × CTree) :=
  st.fringes (st.S.right d) ++ [(st.C.shore d, (st.m2PZ d).tree)] ++ st.fringes (st.S.left d)

/-- The white corner of `x'` after `rc` (the merged white corner after the move). -/
def m2rg : D := st.S.left⁻¹ (st.S.right (st.S.left d))

/-- The first white corner of the merged vertex after its root: that of `x` after `ra`, or `rg` when `x` has degree
two. -/
def m2h : D := if (st.m2PX d).ds.length = 1 then st.m2rg d else st.S.left⁻¹ (st.S.left⁻¹ (st.S.right d))

/-- The merged white corner: the white corner of `x` at `b`, the old legs of the interval, the white corner of `x'`. -/
def m2Sm : List Item :=
  st.seg (st.S.right d) ++ (st.deco.fringeLegs (st.S.right d)).map Sum.inl ++ st.seg (st.S.left d) ++
    (st.deco.fringeLegs (st.S.left d)).map Sum.inl ++ st.seg (st.m2rg d)

/-- The white corner contents after M2, with the strip legs `ys`. -/
def m2Seg (e : D) : List Item :=
  if st.m2h d = st.m2rg d then
    (if e = st.m2rg d then ys.reverse.map Sum.inl ++ st.m2Sm d else st.seg e)
  else if e = st.m2h d then ys.reverse.map Sum.inl ++ st.seg (st.m2h d)
  else if e = st.m2rg d then st.m2Sm d else st.seg e

/-- The contents of the corner at a dart after M2, read at its original address. -/
def m2CornerItems (x : D) : List Item :=
  if st.black x then [Sum.inr (Function.update st.cname (st.S.left⁻¹ (st.S.right d))
    (st.cname (st.S.right (st.S.left d))) x)] else st.m2Seg d ys x

/-- **The decorations after M2**, read at the original addresses, with the renamed legs `yf` and the strip legs
`ys`. -/
def m2Deco : Deco D :=
  ⟨st.S.right, st.C.shore,
    Function.update st.cname (st.S.left⁻¹ (st.S.right d)) (st.cname (st.S.right (st.S.left d))),
    st.m2Seg d ys,
    Function.update st.fringes (st.m2Pa d)
      (st.fringes (st.m2Pa d) ++ m2Renamed (st.m2Fz d) yf)⟩

/-- The white faces losing the darts `rc` and `d` of `W` (listed `rc, d, …`). -/
def m2Tr (L : List D) : List D := if d ∈ L then L.drop 2 else L

/-- The merged record of `x ∪ x'` (at the original addresses). -/
def m2Merged : VRec D :=
  ⟨st.S.left⁻¹ (st.S.right d), (st.m2PX d).ds.dropLast ++ (st.m2PX' d).ds,
    m2Tree (intervalWord Kt (st.m2Fz d)) ys (intervalLegs (st.m2Fz d)) (st.m2PX d).tree
      (st.m2PX' d).tree⟩

/-- The white faces after M2 (at the original addresses), with the cup where `ra` is read. -/
def m2WhitesD : List (WRec D) :=
  st.whites.map fun w => ⟨m2Tr d w.ds, insertCup yf.head? yf.length
    (itemLegs ((st.m2Deco d yf ys).reading (m2Tr d w.ds))) w.R⟩

/-- The outer pieces after M2 (at the original addresses). -/
def m2PiecesD : List (Piece D) := st.pieces.map (Piece.mapFace (m2Tr d))

/-- The outer reading after M2. -/
def m2OuterReading : List Item :=
  Frame.outerReading ⟨st.m2Deco d yf ys, [], [], [], st.m2PiecesD d, fun _ => 0, st.ltr, [], []⟩

/-- **The data of the state after M2** on the surviving darts. -/
def m2Data : CutData D (move.cut st.C).Dart where
  verts := (st.m2Merged Kt d ys :: st.m2PRest).filterMap (VRec.pullTo (move.cut st.C).flag)
  blacks := ((st.m2PLF₀ ++ [st.m2Pa d]) :: st.blacks.tail).map (pullList (move.cut st.C).flag)
  whites := (st.m2WhitesD d yf ys).map fun w => ⟨pullList (move.cut st.C).flag w.ds, w.R⟩
  pieces := (st.m2PiecesD d).map (Piece.pullTo (move.cut st.C).flag)
  outerMap := insertCup yf.head? yf.length (itemLegs (st.m2OuterReading d yf ys)) st.outerMap
  dc := st.m2Deco d yf ys
  ltr := st.ltr
  legs := st.legs ++ (yf ++ ys)
  corners := (st.corners.erase (st.cname (st.S.left⁻¹ (st.S.right d)))).erase (st.cname d)

/-- **The state after M2** at `d`, from a state in the normal form for M2, with the renamed legs `yf` and the strip
legs `ys` of the move. -/
def m2Next : OState (move.cut st.C).Dart := st.onCut (move.cut st.C) (st.m2Data Kt d move yf ys)

end OState

/-- The dual of a word reads the flipped letters backwards. -/
theorem dualWord_eq_map_flip (W : Word) : WordNode.dualWord W = (W.map flipLetter).reverse := by
  simp only [WordNode.dualWord, List.map_reverse]

/-- **Names for M2 in a state**: distinct names outside the legs of the state; the renamed legs `yf` carry the
letters of the interval word, the strip legs `ys` their flips. -/
structure M2Fresh (Kt : OpenKit) (st : OState D) (d : D) (yf ys : List ℕ) : Prop where
  letters_f : yf.map st.ltr = intervalWord Kt (st.m2Fz d)
  letters_s : ys.map st.ltr = (intervalWord Kt (st.m2Fz d)).map flipLetter
  nodup : (yf ++ ys).Nodup
  fresh : ∀ n ∈ st.legs, n ∉ yf ∧ n ∉ ys

/-- **A state in the normal form for M2 at `d`**: the records of `x`, `z`, `x'` first, rooted at `ra`, `d` (with
the other dart `left d`) and `rc`; the black face of the move first, listed `b, c, LF₀, a`; every white face
holding `d` listed from `rc`. -/
structure M2Normal (st : OState D) (d : D) : Prop where
  len : 3 ≤ st.verts.length
  rootX : (st.m2PX d).root = st.S.left⁻¹ (st.S.right d)
  rootZ : (st.m2PZ d).root = d
  dsZ : (st.m2PZ d).ds = [st.S.left d]
  rootX' : (st.m2PX' d).root = st.S.right (st.S.left d)
  face : st.m2PF = st.S.right d :: st.S.left d :: (st.m2PLF₀ ++ [st.m2Pa d])
  blacks_ne : st.blacks ≠ []
  white : ∀ L ∈ st.whites.map (·.ds) ++ facePieces st.pieces, d ∈ L →
    ∃ L₄, L = st.S.right (st.S.left d) :: d :: L₄

end SymPlGH.Decision.Even.Open
