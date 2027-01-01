module

public import SymPlGH.Decision.Even.Open.Readings
public import SymPlGH.Decision.Even.Open.Records

/-!
# The invariant of the open state

Section 14 (the core is a plane bipartite multigraph that is even; each core vertex carries a coordinate
COPY tree of its strand; each black face carries an ordered host product tree of `C` having, for every live
incidence of a core vertex with the face, exactly one corner leaf `j_L` or `j_R` (the corner-leaf invariant),
any further leaves being fringe trees) and Lemma 14.5 and Theorem 42.1. `StateInv` collects the facts every state of the
open reduction keeps:

* the vertices and faces of the core are listed (`RecInv`), the outer pieces' faces being the outer faces;
* every black corner has its own name, never a mark, and the summed colours are the names of the black corners, read
  once each by the hosts (the corner-leaf invariant);
* the contour of every root tree reads, corner after corner from its root, the leaf of every other black corner and the
  contents of the white corners, which hold legs and marks only;
* every tree is well formed, its contour word is the word of its legs, and fringe trees have no leaves;
* the leaves of the root trees are distinct (the names of the black corners and at most one copy of each mark), and
  the vertices carrying a mark lie on the left shore;
* every leg of every tree is a summed leg, and the summed legs are distinct;
* every inner region map is a plane map of the word of its reading;
* the outer region is the plane map of the readings from the marks, one map on each interval between the two marks of
  one piece or one map on the readings of two pieces;
* the selector data of the open reduction hold, with the outer faces of the pieces and the vertices carrying a mark;
* the decoders of every tree are listed decoders of its shore, the detached trees are rooted at marks with only marks as
  leaves, and the inner white faces read no mark.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source
open scoped BigOperators

variable {D : Type} [Fintype D] [DecidableEq D]

namespace OState

variable (st : OState D)

/-- The legs of all trees of the state: the root trees, the fringe trees of the black faces and the detached trees. -/
def objLegs : List ℕ :=
  st.verts.flatMap (fun v => v.tree.legs) ++ st.blacks.flatten.flatMap (fun e => st.deco.fringeLegs e) ++
    (treePieces st.pieces).flatMap CTree.legs

/-- A dart lies on a listed outer face. -/
def OuterP (d : D) : Prop := OuterListed (facePieces st.pieces) d

/-- A dart lies at a vertex whose root tree carries a mark. -/
def markedP (d : D) : Prop :=
  ∃ v ∈ st.verts, (d = v.root ∨ d ∈ v.ds) ∧
    (Sum.inr markOne ∈ v.tree.items ∨ Sum.inr markTwo ∈ v.tree.items)

/-- The word of a list of legs. -/
def legWord (l : List ℕ) : Word := l.map st.ltr

end OState

mutual
/-- The decoders of a tree are among the listed decoders `ds`. -/
def CTree.DecsIn (ds : List ℕ) : CTree → Prop
  | .copy cs => cs.DecsIn ds
  | .strip _ _ _ c => c.DecsIn ds
  | .decoder d _ => d ∈ ds
  | .leaf _ => True

/-- The decoders of a forest are among the listed decoders `ds`. -/
def CForest.DecsIn (ds : List ℕ) : CForest → Prop
  | .nil => True
  | .cons t rest => t.DecsIn ds ∧ rest.DecsIn ds
end

namespace OState

variable (st : OState D)

/-- **The outer region is plane**: with one piece, one plane map on the legs of each interval between the two marks
(read from the first mark, the first interval ends at the second mark); with two pieces, one plane map on the legs of
the two readings. -/
def OuterPlane (Kt : OpenKit) (PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ) : Prop :=
  match st.pieces with
  | [_] => ∃ (k : ℕ) (g₁ g₂ : List ℕ → ℂ),
      k = (itemLegs (st.frame.outerReading.takeWhile fun x => decide (x ≠ Sum.inr markTwo))).length ∧
      PM.mem (st.legWord ((itemLegs st.frame.outerReading).take k)) g₁ ∧
      PM.mem (st.legWord ((itemLegs st.frame.outerReading).drop k)) g₂ ∧
      ∀ l, st.outerMap l = g₁ (l.take k) * g₂ (l.drop k)
  | [_, _] => PM.mem (st.legWord (itemLegs st.frame.outerReading)) st.outerMap
  | _ => False

end OState

/-- **The invariant of the open state** (Section 14, with the marks of Lemma 14.5). -/
structure StateInv (Kt : OpenKit) (letters : List ℕ) (decs : Bool → List ℕ)
    (PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ) (st : OState D) : Prop where
  records : RecInv st.S st.C (st.verts.map fun v => (v.root, v.ds)) st.blacks (st.whites.map (·.ds))
    (facePieces st.pieces)
  cname_inj : ∀ d d', st.black d = true → st.black d' = true → st.cname d = st.cname d' → d = d'
  cname_mark : ∀ d, st.black d = true → st.cname d ≠ markOne ∧ st.cname d ≠ markTwo
  corners : st.corners.Perm (st.blacks.flatten.map fun e => st.cname (st.S.right e))
  items : ∀ v ∈ st.verts, v.tree.items = (v.ds.map st.cornerItems).flatten
  seg_items : ∀ d, st.black d = false → ∀ x ∈ st.seg d,
    (∃ n, x = Sum.inl n) ∨ x = Sum.inr markOne ∨ x = Sum.inr markTwo
  tree_ok : ∀ v ∈ st.verts, v.tree.WF (Kt.strand (st.C.shore v.root)) letters ∧
    v.tree.word (Kt.strand (st.C.shore v.root)) = st.legWord v.tree.legs ∧
    v.tree.DecsIn (decs (st.C.shore v.root))
  leaves_nodup : (st.verts.flatMap fun v => v.tree.leaves).Nodup
  marks_left : ∀ v ∈ st.verts, (Sum.inr markOne ∈ v.tree.items ∨ Sum.inr markTwo ∈ v.tree.items) →
    st.C.shore v.root = false
  fringe_ok : ∀ e, ∀ f ∈ st.fringes e, f.2.leaves = [] ∧ f.2.WF (Kt.strand f.1) letters ∧
    f.2.word (Kt.strand f.1) = st.legWord f.2.legs ∧ f.2.DecsIn (decs f.1)
  piece_ok : ∀ m t, Piece.tree m t ∈ st.pieces → (m = markOne ∨ m = markTwo) ∧
    (∀ k ∈ t.leaves, k = markOne ∨ k = markTwo) ∧ t.WF (Kt.strand false) letters ∧
    t.word (Kt.strand false) = st.legWord t.legs ∧ t.DecsIn (decs false)
  legs_nodup : st.legs.Nodup
  legs_obj : st.objLegs.Perm st.legs
  region_mem : ∀ w ∈ st.whites, PM.mem (st.legWord (itemLegs (st.deco.reading w.ds))) w.R
  inner_marks : ∀ w ∈ st.whites, Sum.inr markOne ∉ st.deco.reading w.ds ∧ Sum.inr markTwo ∉ st.deco.reading w.ds
  pieces_shape : (∃ P, st.pieces = [P] ∧ Sum.inr markOne ∈ st.deco.pieceReading P ∧
      Sum.inr markTwo ∈ st.deco.pieceReading P) ∨
    ∃ P₁ P₂, st.pieces = [P₁, P₂] ∧ Sum.inr markOne ∈ st.deco.pieceReading P₁ ∧
      Sum.inr markTwo ∈ st.deco.pieceReading P₂
  outer_ok : st.OuterPlane Kt PM
  sel : OpenSelectorData st.S st.C st.OuterP st.markedP

end SymPlGH.Decision.Even.Open
