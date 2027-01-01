module

public import SymPlGH.Decision.Even.Open.StateWLPNorm
public import SymPlGH.Decision.Even.Open.WhiteLeafStep
public import SymPlGH.Decision.Even.Open.CutLeaf

/-!
# The state after the move of a folded white petal

Lemma 14.11 (the unshaded leaf with repeated host: the corner `P_x` is fused into the hub tree, the
interval `F` stays once as a fringe at its exterior corner, the two hub incidences become one, and the leaf `v` and
its
two core edges are deleted), on the open
state, after the hub has been rooted at its corner `P_j` at `r₂ = right (left d)` and cleared. The petal is the white
face `[d, r₂]`; the vertex `u` of `d` has the darts `d`, `left d`; the hub holds `r₂`, the corner of the petal at
`r₁ = right d`, the corner `P_i` at `left⁻¹ r₁` with its stack, and the corner after the stem of `P_i` at
`left⁻² r₁`, which reads the second sides of the stack first.

The move deletes `u` and its two edges (`LeafAt.cut`). On the surviving darts:

* the corners `P_i` and `P_j` of the hub merge into one black corner at `left⁻¹ r₁`, named as `P_j`
  (`OState.lpCname`); the hub is rooted there;
* the stack of `P_i` leaves the hub tree and the decoder of the term enters it as the first child of the root COPY
  vertex, its legs `n` read by the corner after the root where the second sides of the stack were read
  (`OState.lpSeg`);
* the interval, the fringes of `right d`, the tree of `u` and the fringes of `left d`, renamed `y'`, ends the fringes of
  the edge before the merged corner (`OState.lpFringes`);
* the face beyond the stem of `P_i` reads the new legs through the map of the term where it read the second sides of
  the stack (`OState.lpCompose`).

* `LeafPlan`, `OState.lpData`, `OState.lpNext`: the state after the move.
* `LeafData`: the data of the move in a state.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Source.Permutation
open SymPlGH.Decision.Even (PlaneMaps)

/-- **The plan of the move of a folded white petal**: the dart `d` of the petal at `u`, the darts of the hub after
`P_i`, the stack on the stem of `P_i`, the other children of the root COPY vertex of the hub, the tree of `u`, the other
records, the black face `F` after `left d`, the other black faces, the map of the petal, the other inner white faces,
and the data of the term: the decoder child `Tdec` of the hub (none without a current) with its new legs `n`, the new
names `y'` of the interval, the map `L` of the term, the constant `c` of the emission, the word `Aw` and the vacuum `ω`
of the current of the term, and the decoder `dec` read by the hub. -/
structure LeafPlan (D : Type) where
  d : D
  dsH : List D
  ps : StripStack
  Th : List CTree
  Tu : CTree
  restV : List (VRec D)
  Fr : List D
  restB : List (List D)
  petal : List ℕ → ℂ
  restW : List (WRec D)
  Tdec : List CTree
  n : List ℕ
  y' : List ℕ
  L : List ℕ → List ℕ → ℂ
  c : ℂ
  Aw : Word
  ω : List ℕ → ℂ
  dec : ℕ → List ℕ → ℂ

variable {D : Type} [Fintype D] [DecidableEq D]

namespace OState

variable (st : OState D) (pl : LeafPlan D)

/-- The corner of the hub in the petal. -/
def lpR₁ : D := st.S.right pl.d

/-- The corner `P_j` of the hub, its root. -/
def lpR₂ : D := st.S.right (st.S.left pl.d)

/-- The corner `P_i` of the hub. -/
def lpKi : D := st.S.left⁻¹ (st.lpR₁ pl)

/-- The white corner after the stem of `P_i`. -/
def lpKb : D := st.S.left⁻¹ (st.lpKi pl)

/-- The record of the hub before the move. -/
def lpH : VRec D :=
  ⟨st.lpR₂ pl, st.lpR₁ pl :: st.lpKi pl :: pl.dsH,
    .copy (CForest.ofList (stackOn pl.ps (.leaf (st.cname (st.lpKi pl))) :: pl.Th))⟩

/-- The record of the vertex of the petal. -/
def lpU : VRec D := ⟨pl.d, [st.S.left pl.d], pl.Tu⟩

/-- The interval of the move: the fringes of `right d`, the tree of `u` and the fringes of `left d`. -/
def lpInterval : List (Bool × CTree) :=
  st.fringes (st.S.right pl.d) ++ (st.C.shore pl.d, pl.Tu) :: st.fringes (st.S.left pl.d)

/-- The corner names after the move: the merged corner at `P_i` takes the name of `P_j`. -/
def lpCname : D → ℕ := Function.update st.cname (st.lpKi pl) (st.cname (st.lpR₂ pl))

/-- The white corners after the move: the corner after the stem of `P_i` reads the legs of the decoder where it read
the second sides of the stack. -/
def lpSeg : D → List Item :=
  Function.update st.seg (st.lpKb pl) (pl.n.map Sum.inl ++ (st.seg (st.lpKb pl)).drop (stackSecond pl.ps).length)

/-- The fringes after the move: the interval, renamed, ends the fringes of the edge before the merged corner. -/
def lpFringes : D → List (Bool × CTree) :=
  Function.update st.fringes (st.S.right (st.lpKi pl))
    (st.fringes (st.S.right (st.lpKi pl)) ++ m2Renamed (st.lpInterval pl) pl.y')

/-- **The decorations after the move**, read at the original addresses. -/
def lpDeco : Deco D := ⟨st.S.right, st.C.shore, st.lpCname pl, st.lpSeg pl, st.lpFringes pl⟩

/-- The record of the hub after the move (at the original addresses): rooted at the merged corner, the decoder of the
term first under its root COPY vertex. -/
def lpH' : VRec D := ⟨st.lpKi pl, pl.dsH, .copy (CForest.ofList (pl.Tdec ++ pl.Th))⟩

variable (Kt : OpenKit)

/-- **A map reading the term in place of the second sides of the stack**: on the indices `l` of the legs `new` after
the move, the sum over the indices of the second sides of the stack of `c · L` (read on those sides reversed and the
new names of the interval, and on the legs of the decoder) times the old map `R` on the legs `old` before the move;
zero on lists of another length. -/
def lpCompose (old new : List ℕ) (R : List ℕ → ℂ) (l : List ℕ) : ℂ :=
  if l.length = new.length then
    sumVars (fun n => Kt.dim (st.ltr n).1) (stackSecond pl.ps)
      (fun ℓ₁ => pl.c * pl.L (((stackSecond pl.ps).map ℓ₁).reverse ++ pl.y'.map ℓ₁) (pl.n.map ℓ₁) * R (old.map ℓ₁))
      (assign (fun _ => 0) new l)
  else 0

/-- The inner white faces after the move (at the original addresses): the face beyond the stem of `P_i` reads the
term. -/
def lpWhitesD : List (WRec D) :=
  pl.restW.map fun w => ⟨w.ds, if st.lpKi pl ∈ w.ds then
    st.lpCompose pl Kt (itemLegs (st.deco.reading w.ds)) (itemLegs ((st.lpDeco pl).reading w.ds)) w.R else w.R⟩

/-- The outer reading after the move. -/
def lpOuterReading : List Item :=
  Frame.outerReading ⟨st.lpDeco pl, [], [], [], st.pieces, fun _ => 0, st.ltr, [], []⟩

/-- The outer map after the move: when the face beyond the stem of `P_i` is outer, it reads the term. -/
def lpOuterMap : List ℕ → ℂ :=
  if st.lpKi pl ∈ (facePieces st.pieces).flatten then
    st.lpCompose pl Kt (itemLegs st.frame.outerReading) (itemLegs (st.lpOuterReading pl)) st.outerMap
  else st.outerMap

variable {pl} (move : LeafAt st.S st.OuterP st.markedP pl.d)

/-- **The data of the state after the move** on the surviving darts. -/
def lpData : CutData D (move.cut st.C).Dart where
  verts := (st.lpH' pl :: pl.restV).filterMap (VRec.pullTo (move.cut st.C).flag)
  blacks := (pl.Fr :: pl.restB).map (pullList (move.cut st.C).flag)
  whites := (st.lpWhitesD pl Kt).map fun w => ⟨pullList (move.cut st.C).flag w.ds, w.R⟩
  pieces := st.pieces.map (Piece.pullTo (move.cut st.C).flag)
  outerMap := st.lpOuterMap pl Kt
  dc := st.lpDeco pl
  ltr := st.ltr
  legs := st.legs.filter (fun m => m ∉ stackFirst pl.ps ++ stackSecond pl.ps ++ intervalLegs (st.lpInterval pl)) ++
    (pl.y' ++ pl.n)
  corners := (st.corners.erase (st.cname (st.lpKi pl))).erase (st.cname pl.d)

/-- **The state after the move** of the folded white petal at `d`. -/
def lpNext : OState (move.cut st.C).Dart := st.onCut (move.cut st.C) (st.lpData Kt move)

end OState

/-- **The data of the move of a folded white petal** in a state: the record of the hub first, rooted at `P_j` with the
stack of `P_i` as the first child of its root COPY vertex, then the record of `u`; the black face `F` first, listed
from `right d`; the petal first among the inner white faces, listed `[right (left d), d]`; the decoder child of the
term (a decoder of the shore of the hub reading the new legs `n`, or none) and the decoder `dec` it reads; the map of
the petal is `Σ_m L(a ++ I, m) ω(m)` read on its reading `I ++ a`; new and distinct names `y'` and `n`, the names `y'`
carrying the word of the interval. -/
structure LeafData (Kt : OpenKit) (decs : Bool → List ℕ) (st : OState D) (pl : LeafPlan D) : Prop where
  verts : st.verts = st.lpH pl :: st.lpU pl :: pl.restV
  blacks : st.blacks = (st.S.right pl.d :: st.S.left pl.d :: pl.Fr) :: pl.restB
  whites : st.whites = ⟨[st.lpR₂ pl, pl.d], pl.petal⟩ :: pl.restW
  dec : (pl.Tdec = [] ∧ pl.n = [] ∧ ∀ x l, pl.dec x l = 1) ∨ ∃ dd ∈ decs (st.C.shore (st.lpR₂ pl)),
    pl.Tdec = [.decoder dd pl.n] ∧ Kt.decWord (st.C.shore (st.lpR₂ pl)) dd = st.legWord pl.n ∧
      ∀ x l, pl.dec x l = Kt.decEntry (st.C.shore (st.lpR₂ pl)) dd x l
  petal_eq : ∀ l, pl.petal l = sumOver Kt.dim pl.Aw fun m =>
    pl.L (l.drop (intervalLegs (st.lpInterval pl)).length ++ l.take (intervalLegs (st.lpInterval pl)).length) m * pl.ω m
  nodup : (pl.y' ++ pl.n).Nodup
  fresh : ∀ m ∈ pl.y' ++ pl.n, m ∉ st.legs
  letters_y : st.legWord pl.y' = intervalWord Kt (st.lpInterval pl)

end SymPlGH.Decision.Even.Open
