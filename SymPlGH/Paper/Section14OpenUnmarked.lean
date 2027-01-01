module

public import SymPlGH.Decision.Even.Open.EvenMoves

/-!
# The unmarked open state of Section 14

Lemma 14.23 runs the moves of Section 14 on the diagram with no protected vertex. On the open state `OState` of the
even reduction this is the invariant `UInv`: the vertices and faces of the core are listed with one outer face (or no
darts at all), every black corner has its own name, never a mark, the contents of the white corners are legs only,
every tree is well formed with the word of its legs, the summed legs are distinct and are the legs of the trees, the
inner region maps are plane maps of their readings, the outer map is a plane map of the outer reading, the selector
data hold with no protected vertex, and every letter has fresh names.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14OpenUnmarked

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source
open SymPlGH.Decision.Even.Open

/-- **The invariant of the unmarked open state** (Lemma 14.23: no protected vertex). -/
structure UInv (Kt : OpenKit) (letters : List ℕ) (decs : Bool → List ℕ)
    (PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ) {D : Type} [Fintype D] [DecidableEq D] (st : OState D) :
    Prop where
  records : RecInv st.S st.C (st.verts.map fun v => (v.root, v.ds)) st.blacks (st.whites.map (·.ds))
    (facePieces st.pieces)
  cname_inj : ∀ d d', st.black d = true → st.black d' = true → st.cname d = st.cname d' → d = d'
  cname_mark : ∀ d, st.black d = true → st.cname d ≠ markOne ∧ st.cname d ≠ markTwo
  corners : st.corners.Perm (st.blacks.flatten.map fun e => st.cname (st.S.right e))
  items : ∀ v ∈ st.verts, v.tree.items = (v.ds.map st.cornerItems).flatten
  seg_legs : ∀ d, st.black d = false → ∀ x ∈ st.seg d, ∃ n, x = Sum.inl n
  tree_ok : ∀ v ∈ st.verts, v.tree.WF (Kt.strand (st.C.shore v.root)) letters ∧
    v.tree.word (Kt.strand (st.C.shore v.root)) = st.legWord v.tree.legs ∧
    v.tree.DecsIn (decs (st.C.shore v.root))
  leaves_nodup : (st.verts.flatMap fun v => v.tree.leaves).Nodup
  fringe_ok : ∀ e, ∀ f ∈ st.fringes e, f.2.leaves = [] ∧ f.2.WF (Kt.strand f.1) letters ∧
    f.2.word (Kt.strand f.1) = st.legWord f.2.legs ∧ f.2.DecsIn (decs f.1)
  legs_nodup : st.legs.Nodup
  legs_obj : st.objLegs.Perm st.legs
  region_mem : ∀ w ∈ st.whites, PM.mem (st.legWord (itemLegs (st.deco.reading w.ds))) w.R
  pieces_face : (∃ ds, st.pieces = [Piece.face ds]) ∨ (st.pieces = [] ∧ IsEmpty D)
  outer_plane : st.pieces ≠ [] → PM.mem (st.legWord (itemLegs st.frame.outerReading)) st.outerMap
  sel : OpenSelectorData st.S st.C st.OuterP (fun _ => False)
  supply : Supply st.ltr

end SymPlGH.Paper.Section14OpenUnmarked
