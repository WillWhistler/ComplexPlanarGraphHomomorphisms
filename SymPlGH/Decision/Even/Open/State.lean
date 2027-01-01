module

public import SymPlGH.Decision.Even.Open.Kit
public import SymPlGH.Source.Permutation.PermutationCheckerboardMoveExists

/-!
# The state of the open reduction

Theorem 42.1 and Section 14 (the core is a plane bipartite multigraph that is even; each core vertex
carries a coordinate COPY tree of its strand, called the root tree; each black face carries an ordered host
product tree of `C` having, for every live incidence of a core vertex with the face, exactly one corner leaf
`j_L` or `j_R`, any further leaves being fringe trees), left open at the marks and at all old ports.

The **core** is a map on the darts `D` (`left` the rotation at the vertices, `right` the pairing of the two darts
of an edge, `left * right` the face walk) with its checkerboard colouring. The corner at a dart `d` is the angle from
`d` to `left d`; it lies in the face of `left d`. A black corner is the incidence of its vertex with the host of its
black face. The vertices and faces are listed explicitly:

* a **vertex record** (`VRec`) holds a root dart `r` (with a black corner), the other darts of the vertex in the order
  of `left⁻¹` from `r`, and the root tree of the vertex rooted at the corner leaf of `r`; the contour of the tree
  reads, corner after corner, the leaf of every other black corner and the contents (`seg`) of the white corners;
* a **black face** is listed by its darts in the order of the face walk; its host word reads, along each edge `e`,
  the fringe trees of `e` (`fringes`) and then the corner at the end of `e`;
* an **inner white face** (`WRec`) is listed by its darts with its region map (the old content of the face, a map of
  its reading);
* the **outer region** is listed by its pieces (`Piece`: the outer face of a component, or a detached tree rooted at a
  mark), the first holding the first mark, with one map (`outerMap`) of the legs of their readings, each read from
  its mark.

The **reading** of a white face (`readingD`) runs against the face walk: at each dart `w` the fringe trees along the
edge of `w`, then the contents of the white corner where the walk turned before `w`, both in contour order.

The value depends on the core only through the pairing `right` and the shores; these and the decorations form a
`Deco`, so that a cut of the core (a smaller dart type embedded in `D`) reads its value on the embedded lists
(`Deco.comap`).

`OState.value` sums over the colours of the corner names and over the indices of the legs the product of the root
trees, the host traces, the region maps and the outer content, at the colours `m₁, m₂` of the two marks (the names
`0` and `1`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source
open scoped BigOperators

variable (Kt : OpenKit)

/-- **A vertex record**: the root dart, the other darts of the vertex from `left⁻¹ root` to `left root`, and the root
tree rooted at the corner leaf of the root dart. -/
structure VRec (D : Type) where
  root : D
  ds : List D
  tree : CTree

/-- **An inner white face**: its darts in the order of the face walk and its region map. -/
structure WRec (D : Type) where
  ds : List D
  R : List ℕ → ℂ

/-- **A piece of the outer region**: the outer face of a component (its darts in the order of the face walk), or a
detached tree rooted at a mark. -/
inductive Piece (D : Type)
  | face (ds : List D)
  | tree (m : ℕ) (t : CTree)

/-- The darts of a piece moved by a map. -/
def Piece.map {D E : Type} (f : E → D) : Piece E → Piece D
  | .face ds => .face (ds.map f)
  | .tree m t => .tree m t

/-- The face lists of the outer pieces. -/
def facePieces {D : Type} : List (Piece D) → List (List D)
  | [] => []
  | .face ds :: ps => ds :: facePieces ps
  | .tree _ _ :: ps => facePieces ps

/-- The trees of the outer pieces. -/
def treePieces {D : Type} : List (Piece D) → List CTree
  | [] => []
  | .face _ :: ps => treePieces ps
  | .tree _ t :: ps => t :: treePieces ps

/-- **The decorations read by the value**: the pairing of the darts, their shores, the corner names, the contents of
the white corners and the fringe intervals. -/
structure Deco (D : Type) where
  right : D → D
  shore : D → Bool
  cname : D → ℕ
  seg : D → List Item
  fringes : D → List (Bool × CTree)

/-- The legs of the items of a contour. -/
def itemLegs (l : List Item) : List ℕ := l.filterMap Sum.getLeft?

/-- The contour read from just after the mark `m` (ending with the mark). -/
def afterMark (rd : List Item) (m : ℕ) : List Item := rd.rotate (rd.idxOf (Sum.inr m) + 1)

namespace Deco

variable {D : Type} (dc : Deco D)

/-- The legs of the fringe trees along the edge of `e`, in order. -/
def fringeLegs (e : D) : List ℕ := (dc.fringes e).flatMap fun f => f.2.legs

/-- The entry of the dart `w` of a white face in its reading, `w'` the dart before `w` in the face walk: the fringe
trees along the edge of `w`, then the white corner at `right w'` (where the walk turned before `w`). -/
def entry (w w' : D) : List Item := (dc.fringeLegs (dc.right w)).map Sum.inl ++ dc.seg (dc.right w')

/-- The entries of a run of darts of a white face against the walk, `prev` the dart before the run. -/
def chain (prev : D) : List D → List Item
  | [] => []
  | w :: ws => chain w ws ++ dc.entry w prev

/-- **The reading of a white face** listed by its darts in the order of the face walk: the entries against the walk,
each dart with the dart before it (the dart before the first is the last). -/
def reading (ds : List D) : List Item :=
  match ds.getLast? with
  | none => []
  | some g => dc.chain g ds

/-- The reading of a piece of the outer region (a detached tree is read from its mark around to the mark). -/
def pieceReading : Piece D → List Item
  | .face ds => dc.reading ds
  | .tree m t => t.items ++ [Sum.inr m]

/-- **The host word of a black face** listed by its darts in the order of the face walk: along each edge `e` its
fringe trees, then the corner at the end of `e` (the corner of `right e`). -/
def hostWord (ds : List D) (κ ℓ : ℕ → ℕ) : Matrix (Fin Kt.q) (Fin Kt.q) ℂ :=
  (ds.map fun e => fringeMat Kt (dc.fringes e) κ ℓ * cornerAt Kt (dc.shore (dc.right e)) (κ (dc.cname (dc.right e)))).prod

/-- The tensor of the root tree of a vertex record at the colour of its root corner. -/
def vertexVal (v : VRec D) (κ ℓ : ℕ → ℕ) : ℂ :=
  v.tree.val (Kt.strand (dc.shore v.root)) (κ (dc.cname v.root)) κ ℓ

omit Kt in
/-- **The decorations read through an embedding** `flag : E ↪ D`, with the pairing `right'` of `E`. -/
def comap {E : Type} (flag : E ↪ D) (right' : E → E) (shore' : E → Bool) : Deco E :=
  ⟨right', shore', dc.cname ∘ flag, dc.seg ∘ flag, dc.fringes ∘ flag⟩

end Deco

/-- The tensor of the tree of a piece (a face contributes nothing here: its trees are vertex trees). -/
def pieceVal {D : Type} (P : Piece D) (κ ℓ : ℕ → ℕ) : ℂ :=
  match P with
  | .face _ => 1
  | .tree m t => t.val (Kt.strand false) (κ m) κ ℓ

/-- **The data read by the value of a state** on the darts `D`: the decorations, the records of the vertices, the black
faces, the inner white faces and the outer pieces, the map of the outer region, the letters of the legs and the
summed names. -/
structure Frame (D : Type) where
  dc : Deco D
  verts : List (VRec D)
  blacks : List (List D)
  whites : List (WRec D)
  pieces : List (Piece D)
  outerMap : List ℕ → ℂ
  ltr : ℕ → Letter
  legs : List ℕ
  corners : List ℕ

namespace Frame

variable {D : Type} (fr : Frame D)

/-- **The outer reading**: the readings of the pieces, each read from its mark (the first piece from the first mark,
the second from the second). -/
def outerReading : List Item :=
  match fr.pieces with
  | [P] => afterMark (fr.dc.pieceReading P) markOne
  | [P₁, P₂] => afterMark (fr.dc.pieceReading P₁) markOne ++ afterMark (fr.dc.pieceReading P₂) markTwo
  | _ => []

/-- The product of the root trees of the vertices. -/
def vertexProd (κ ℓ : ℕ → ℕ) : ℂ := (fr.verts.map fun v => fr.dc.vertexVal Kt v κ ℓ).prod

/-- The product of the host traces of the black faces. -/
def hostProd (κ ℓ : ℕ → ℕ) : ℂ := (fr.blacks.map fun ds => Matrix.trace (fr.dc.hostWord Kt ds κ ℓ)).prod

/-- The product of the region maps of the inner white faces. -/
def regionProd (ℓ : ℕ → ℕ) : ℂ := (fr.whites.map fun w => w.R ((itemLegs (fr.dc.reading w.ds)).map ℓ)).prod

/-- The content of the outer region with the tensors of its detached trees. -/
def outerVal (κ ℓ : ℕ → ℕ) : ℂ :=
  (fr.pieces.map fun P => pieceVal Kt P κ ℓ).prod * fr.outerMap ((itemLegs fr.outerReading).map ℓ)

/-- The range of the index of a leg. -/
def ldim (n : ℕ) : ℕ := Kt.dim (fr.ltr n).1

/-- The integrand of the value at the colours `κ` and the indices `ℓ`. -/
def integrand (κ ℓ : ℕ → ℕ) : ℂ :=
  fr.vertexProd Kt κ ℓ * fr.hostProd Kt κ ℓ * fr.regionProd ℓ * fr.outerVal Kt κ ℓ

/-- **The value** at the colours of the two marks. -/
def value (m₁ m₂ : ℕ) : ℂ :=
  sumVars (fun _ => Kt.q) fr.corners
    (fun κ => sumVars (fr.ldim Kt) fr.legs (fun ℓ => fr.integrand Kt κ ℓ) (fun _ => 0)) (markBase m₁ m₂)

end Frame

/-- **The data of a state of the open reduction** on the darts `D`. -/
structure OState (D : Type) [Fintype D] [DecidableEq D] where
  S : PermutationSystem D
  C : S.CheckerboardColouring
  verts : List (VRec D)
  blacks : List (List D)
  whites : List (WRec D)
  pieces : List (Piece D)
  outerMap : List ℕ → ℂ
  cname : D → ℕ
  seg : D → List Item
  fringes : D → List (Bool × CTree)
  ltr : ℕ → Letter
  legs : List ℕ
  corners : List ℕ

namespace OState

variable {D : Type} [Fintype D] [DecidableEq D] (st : OState D)

/-- The face walk. -/
abbrev φ : Equiv.Perm D := st.S.left * st.S.right

/-- The decorations of the state. -/
def deco : Deco D := ⟨st.S.right, st.C.shore, st.cname, st.seg, st.fringes⟩

/-- The data read by the value. -/
def frame : Frame D := ⟨st.deco, st.verts, st.blacks, st.whites, st.pieces, st.outerMap, st.ltr, st.legs, st.corners⟩

/-- The corner at `d` is black. -/
def black (d : D) : Bool := st.C.faceColour (st.S.left d)

/-- The items of the corner at `d` in the contour of its root tree: the leaf of a black corner, the contents of a white
corner. -/
def cornerItems (d : D) : List Item := if st.black d then [Sum.inr (st.cname d)] else st.seg d

/-- **The value of a state** at the colours of the two marks. -/
def value (m₁ m₂ : ℕ) : ℂ := st.frame.value Kt m₁ m₂

end OState

/-! ### Reading through an embedding -/

namespace Deco

variable {D E : Type} (dc : Deco D) (flag : E ↪ D) {right' : E → E} {shore' : E → Bool}

/-- Pulling back the decoration keeps the fringe legs. -/
theorem comap_fringeLegs (e : E) : (dc.comap flag right' shore').fringeLegs e = dc.fringeLegs (flag e) := rfl

variable (hr : ∀ e, flag (right' e) = dc.right (flag e)) (hs : ∀ e, shore' e = dc.shore (flag e))
include hr

/-- Pulling back the decoration keeps the entries. -/
theorem comap_entry (w w' : E) : (dc.comap flag right' shore').entry w w' = dc.entry (flag w) (flag w') := by
  simp only [entry, comap, fringeLegs, Function.comp_apply, hr]

/-- Pulling back the decoration keeps the chains. -/
theorem comap_chain (p : E) : ∀ ds : List E,
    (dc.comap flag right' shore').chain p ds = dc.chain (flag p) (ds.map flag)
  | [] => rfl
  | w :: ws => by
      simp only [chain, List.map_cons, comap_chain w ws, comap_entry dc flag hr]

/-- The reading of the pulled-back decoration is the reading of the image darts. -/
theorem comap_reading (ds : List E) : (dc.comap flag right' shore').reading ds = dc.reading (ds.map flag) := by
  simp only [reading, List.getLast?_map]
  cases ds.getLast? with
  | none => rfl
  | some g => exact comap_chain dc flag hr g ds

include hs in
/-- Pulling back the decoration keeps the host words. -/
theorem comap_hostWord (ds : List E) (κ ℓ : ℕ → ℕ) :
    (dc.comap flag right' shore').hostWord Kt ds κ ℓ = dc.hostWord Kt (ds.map flag) κ ℓ := by
  simp only [hostWord, comap, List.map_map]
  congr 1
  refine List.map_congr_left fun e _ => ?_
  simp only [Function.comp_apply, hr, hs]

include hs in
/-- Pulling back the decoration keeps the vertex values. -/
theorem comap_vertexVal (v : VRec E) (κ ℓ : ℕ → ℕ) :
    (dc.comap flag right' shore').vertexVal Kt v κ ℓ = dc.vertexVal Kt ⟨flag v.root, v.ds.map flag, v.tree⟩ κ ℓ := by
  simp only [vertexVal, comap, Function.comp_apply, hs]

/-- The piece reading of the pulled-back decoration is the reading of the image piece. -/
theorem comap_pieceReading (P : Piece E) :
    (dc.comap flag right' shore').pieceReading P = dc.pieceReading (P.map flag) := by
  cases P with
  | face ds => exact comap_reading dc flag hr ds
  | tree m t => rfl

end Deco

/-- **A frame on `E` read in `D`**: the decorations `dc` of `D` and the darts of the records moved by `flag`. -/
def Frame.withDarts {D E : Type} (fr : Frame E) (dc : Deco D) (flag : E ↪ D) : Frame D :=
  ⟨dc, fr.verts.map (fun v => ⟨flag v.root, v.ds.map flag, v.tree⟩), fr.blacks.map (·.map flag),
    fr.whites.map (fun w => ⟨w.ds.map flag, w.R⟩), fr.pieces.map (Piece.map flag), fr.outerMap, fr.ltr, fr.legs,
    fr.corners⟩

/-- Relabelling a piece keeps its value. -/
theorem pieceVal_map {D E : Type} (f : E → D) (P : Piece E) (κ ℓ : ℕ → ℕ) :
    pieceVal Kt (P.map f) κ ℓ = pieceVal Kt P κ ℓ := by
  cases P <;> rfl

/-- **The value of a frame whose decorations are read through an embedding** is the value of the frame read in the
larger type. -/
theorem Frame.value_withDarts {D E : Type} (fr : Frame E) (dc : Deco D) (flag : E ↪ D) {right' : E → E}
    {shore' : E → Bool} (hdc : fr.dc = dc.comap flag right' shore') (hr : ∀ e, flag (right' e) = dc.right (flag e))
    (hs : ∀ e, shore' e = dc.shore (flag e)) (m₁ m₂ : ℕ) :
    fr.value Kt m₁ m₂ = (fr.withDarts dc flag).value Kt m₁ m₂ := by
  have hint : ∀ κ ℓ, fr.integrand Kt κ ℓ = (fr.withDarts dc flag).integrand Kt κ ℓ := by
    intro κ ℓ
    simp only [Frame.integrand, Frame.vertexProd, Frame.hostProd, Frame.regionProd, Frame.outerVal,
      Frame.outerReading, Frame.withDarts, hdc, List.map_map]
    congr 1
    · congr 1
      · congr 1
        · congr 1
          refine List.map_congr_left fun v _ => ?_
          exact Deco.comap_vertexVal Kt dc flag hr hs v κ ℓ
        · congr 1
          refine List.map_congr_left fun ds _ => ?_
          simp only [Function.comp_apply, Deco.comap_hostWord Kt dc flag hr hs ds κ ℓ]
      · congr 1
        refine List.map_congr_left fun w _ => ?_
        simp only [Function.comp_apply, Deco.comap_reading dc flag hr w.ds]
    · congr 1
      · congr 1
        refine List.map_congr_left fun P _ => ?_
        simp only [Function.comp_apply, pieceVal_map]
      · congr 2
        rcases fr.pieces with _ | ⟨P, _ | ⟨P₂, _ | ⟨P₃, rest⟩⟩⟩ <;>
          simp [Deco.comap_pieceReading dc flag hr]
  simp only [Frame.value, Frame.withDarts]
  exact sumVars_congr _ _ _ _ _ fun κ => sumVars_congr _ _ _ _ _ fun ℓ => hint κ ℓ

end SymPlGH.Decision.Even.Open
