module

public import SymPlGH.Decision.Even.Open.StateMergeRead
public import SymPlGH.Decision.Even.Open.BBStep
public import SymPlGH.Decision.Even.Open.BBRegions
public import SymPlGH.Decision.Even.Open.RecInvBigon

/-!
# The state after a black bigon

Lemma 14.9 (the shaded bigon), on the open state. The bigon
is the black face `B = [e₁, e₂]` (`e₂ = φ e₁`) between the vertex `x` (shore `L`) holding `e₁` and the vertex `y`
(shore `R`) holding `e₂`; its corners are `P_x` at `re₂ = right e₂` and `Q_y` at `re₁ = right e₁`, and its opposite
faces are the white faces `W₁` of `re₁` and `W₂` of `re₂`. Around the bigon `x` lists `e₁, re₂, h₂`
(`h₂ = left⁻¹ re₂`, its white corner in `W₂`; its corner at `e₁` lies in `W₁`) and `y` lists `e₂, re₁, h₁`
(`h₁ = left⁻¹ re₁`). The move deletes the two edges of `B` (`BigonAt.cut`). On the surviving darts:

* the white corners of `x` at `e₁` and `h₂` merge at `h₂`, reading the graft at `P_x` between them; those of `y` at `e₂`
  and `h₁` merge at `h₁`, reading the graft at `Q_y` (`OState.bbSeg`);
* the corner leaves of `P_x` and `Q_y` in the trees of `x` and `y` are replaced by the grafts (`OState.bbX'`,
  `OState.bbY'`), the bigon leaves the black faces, and `W₁`, `W₂` merge into one face with the map `bbMerge`
  (`OState.bbData`).

* `BBPlan`, `OState.BBCut`: a cut of the two edges of the bigon (BB, BO and the black leaf petal delete the same four
  darts); `OState.bbDataG`, `OState.bbNextG`: the state after the move on such a cut with given inner white faces,
  outer pieces and outer map; `OState.bbData`, `OState.bbNext`: BB with both opposite faces inner.
* `BBCore`, `BBData`: the data of a black bigon in a state, with both opposite faces inner for `BBData`.
* `BBBase`, `BBEnds`, `BBXBig`, `BBYBig`: the parts of these data that hold also when an end of the bigon has degree
  two: the black faces, the records of the two ends first, the record of an end of degree at least four.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Source.Permutation
open SymPlGH.Decision.Even (PlaneMaps)

/-- **The plan of a black bigon**: the dart `e₁` of the bigon at `x`, the darts of `x` and `y` after their roots before
the bigon, their root trees, the other records and black faces, the two opposite faces (`W₁ = w₁ :: L₁ ++ [re₁]`,
`W₂ = w₂ :: L₂ ++ [re₂]`) with their maps, the other inner white faces, and the new legs of the move. -/
structure BBPlan (D : Type) where
  e₁ : D
  dsX : List D
  dsY : List D
  Tx : CTree
  Ty : CTree
  restV : List (VRec D)
  restB : List (List D)
  w₁ : D
  L₁ : List D
  w₂ : D
  L₂ : List D
  R₁ : List ℕ → ℂ
  R₂ : List ℕ → ℂ
  restW : List (WRec D)
  zpx : List ℕ
  zpy : List ℕ
  zLx : List ℕ
  zLy : List ℕ

/-- The new legs of a black bigon. -/
def BBPlan.fresh {D : Type} (pl : BBPlan D) : List ℕ := pl.zpx ++ pl.zpy ++ pl.zLx ++ pl.zLy

variable {D : Type} [Fintype D] [DecidableEq D]

namespace OState

variable (st : OState D) (pl : BBPlan D)

/-- The dart of the bigon at `y`. -/
def bbE₂ : D := facePerm st.S pl.e₁

/-- The corner `Q_y` (at `y`). -/
def bbRe₁ : D := st.S.right pl.e₁

/-- The corner `P_x` (at `x`). -/
def bbRe₂ : D := st.S.right (st.bbE₂ pl)

/-- The white corner of `y` in `W₁`. -/
def bbH₁ : D := st.S.left⁻¹ (st.bbRe₁ pl)

/-- The white corner of `x` in `W₂`. -/
def bbH₂ : D := st.S.left⁻¹ (st.bbRe₂ pl)

/-- The root of `x`. -/
def bbRx : D := st.S.left⁻¹ (st.bbH₂ pl)

/-- The root of `y`. -/
def bbRy : D := st.S.left⁻¹ (st.bbH₁ pl)

/-- The fringe interval along `e₁`. -/
def bbI : List (Bool × CTree) := st.fringes pl.e₁

/-- The fringe interval along `e₂`. -/
def bbJ : List (Bool × CTree) := st.fringes (st.bbE₂ pl)

variable (Kt : OpenKit)

/-- **The graft at `P_x`** (BBStep.verts'). -/
def bbXg : CTree :=
  xgTree (fringeWord ((st.bbI pl).map (toFringe Kt))) (intervalLegs (st.bbI pl)) pl.zpx (st.bbJ pl ++ st.bbI pl)
    (renameTo (lLegs (st.bbJ pl ++ st.bbI pl)) pl.zLx)

/-- **The graft at `Q_y`** (BBStep.verts'). -/
def bbYg : CTree := ygTree Kt (st.bbJ pl ++ st.bbI pl) (intervalLegs (st.bbJ pl) ++ pl.zpy) pl.zLy

/-- **The white corners after the move**: the corner of `y` at `h₁` reads its old corner in `W₂`, the graft at `Q_y` and
its old corner in `W₁`; the corner of `x` at `h₂` its old corner in `W₁`, the graft at `P_x` and its old corner in
`W₂`. -/
def bbSeg : D → List Item :=
  Function.update (Function.update st.seg (st.bbH₁ pl)
      (st.seg (st.bbE₂ pl) ++ (st.bbYg pl Kt).items ++ st.seg (st.bbH₁ pl))) (st.bbH₂ pl)
    (st.seg pl.e₁ ++ (st.bbXg pl Kt).items ++ st.seg (st.bbH₂ pl))

/-- **The decorations after the move**, read at the original addresses. -/
def bbDeco : Deco D := ⟨st.S.right, st.C.shore, st.cname, st.bbSeg pl Kt, st.fringes⟩

/-- The record of `x` after the move (at the original addresses). -/
def bbX' : VRec D := ⟨st.bbRx pl, pl.dsX ++ [st.bbH₂ pl], pl.Tx.substAt (st.cname (st.bbRe₂ pl)) (st.bbXg pl Kt)⟩

/-- The record of `y` after the move (at the original addresses). -/
def bbY' : VRec D := ⟨st.bbRy pl, pl.dsY ++ [st.bbH₁ pl], pl.Ty.substAt (st.cname (st.bbRe₁ pl)) (st.bbYg pl Kt)⟩

/-- The legs of `W₁` after its fringe interval: the old corner of `y` in `W₁`, the run of `W₁`, the old corner of `x`
in `W₁`. -/
def bbA₁ : List ℕ :=
  itemLegs (st.seg (st.bbH₁ pl) ++ st.deco.chain pl.w₁ pl.L₁ ++ (st.deco.fringeLegs (st.S.right pl.w₁)).map Sum.inl ++
    st.seg pl.e₁)

/-- The legs of `W₂` after its fringe interval and the old corner of `x` in `W₂`. -/
def bbA₂ : List ℕ :=
  itemLegs (st.deco.chain pl.w₂ pl.L₂ ++ (st.deco.fringeLegs (st.S.right pl.w₂)).map Sum.inl ++ st.seg (st.bbE₂ pl))

/-- **The map of the merged face** (`bbMerge`). -/
def bbMap : List ℕ → ℂ :=
  bbMerge pl.R₁ pl.R₂ (st.bbA₂ pl).length (intervalLegs (st.bbJ pl)).length pl.zpx.length pl.zLx.length
    (st.bbA₁ pl).length (intervalLegs (st.bbI pl)).length

/-- **A cut of the two edges of the bigon** at `e₁`: its surviving darts are the darts other than `e₁`, `e₂`, `re₁`
and `re₂`. -/
def BBCut (K : OpenCut st.S st.C) : Prop :=
  ∀ z, (∃ e, K.flag e = z) ↔ z ≠ pl.e₁ ∧ z ≠ st.bbE₂ pl ∧ z ≠ st.bbRe₁ pl ∧ z ≠ st.bbRe₂ pl

variable (K : OpenCut st.S st.C)

/-- **The data of the state after a black bigon** on the surviving darts of a cut `K` of its two edges, with the
inner white faces `ws`, the outer pieces `ps` and the outer map `om` read at the original addresses: the records of `x`
and `y` with the grafts, the bigon gone, the merged white corners, the corner names, fringes and letters kept, the new
legs added and the two corner names of the bigon no longer summed. -/
def bbDataG (ws : List (WRec D)) (ps : List (Piece D)) (om : List ℕ → ℂ) : CutData D K.Dart where
  verts := (st.bbX' pl Kt :: st.bbY' pl Kt :: pl.restV).filterMap (VRec.pullTo K.flag)
  blacks := pl.restB.map (pullList K.flag)
  whites := ws.map fun w => ⟨pullList K.flag w.ds, w.R⟩
  pieces := ps.map (Piece.pullTo K.flag)
  outerMap := om
  dc := st.bbDeco pl Kt
  ltr := st.ltr
  legs := st.legs ++ pl.fresh
  corners := (st.corners.erase (st.cname (st.bbRe₂ pl))).erase (st.cname (st.bbRe₁ pl))

/-- **The state after a black bigon** on the cut `K`, with the inner white faces `ws`, the outer pieces `ps` and the
outer map `om`. -/
def bbNextG (ws : List (WRec D)) (ps : List (Piece D)) (om : List ℕ → ℂ) : OState K.Dart :=
  st.onCut K (st.bbDataG pl Kt K ws ps om)

variable {pl}

/-- **The data of the state after a black bigon**, both opposite faces inner: `W₁` and `W₂` merged with the map
`bbMerge`, the outer pieces and the outer map kept. -/
abbrev bbData (move : BigonAt st.S st.OuterP pl.e₁) : CutData D (move.cut st.C).Dart :=
  st.bbDataG pl Kt (move.cut st.C) (⟨pl.w₁ :: pl.L₁ ++ pl.w₂ :: pl.L₂, st.bbMap pl⟩ :: pl.restW) st.pieces st.outerMap

/-- **The state after the black bigon** `[e₁, e₂]`, both opposite faces inner. -/
abbrev bbNext (move : BigonAt st.S st.OuterP pl.e₁) : OState (move.cut st.C).Dart :=
  st.bbNextG pl Kt (move.cut st.C) (⟨pl.w₁ :: pl.L₁ ++ pl.w₂ :: pl.L₂, st.bbMap pl⟩ :: pl.restW) st.pieces st.outerMap

end OState

/-- **The cut of BB deletes the two edges of the bigon.** -/
theorem BigonAt.bbCut {st : OState D} {pl : BBPlan D} (move : BigonAt st.S st.OuterP pl.e₁) :
    st.BBCut pl (move.cut st.C) :=
  move.cut_flag_iff st.C

/-- **The black faces of a black bigon** in a state: the bigon first among the black faces, listed from `e₁`; `x` on
the shore `L`. -/
structure BBBase (st : OState D) (pl : BBPlan D) : Prop where
  blacks : st.blacks = [pl.e₁, st.bbE₂ pl] :: pl.restB
  shoreX : st.C.shore pl.e₁ = false

/-- **The two ends of a black bigon** in a state: the records `recX` of `x` and `recY` of `y` first, `x` holding `e₁`
and the corner `P_x`, `y` holding `e₂` and the corner `Q_y`. -/
structure BBEnds (st : OState D) (pl : BBPlan D) (recX recY : VRec D) : Prop extends BBBase st pl where
  verts : st.verts = recX :: recY :: pl.restV
  hasX : pl.e₁ ∈ recX.root :: recX.ds ∧ st.bbRe₂ pl ∈ recX.root :: recX.ds
  hasY : st.bbE₂ pl ∈ recY.root :: recY.ds ∧ st.bbRe₁ pl ∈ recY.root :: recY.ds

/-- **The end `x` of a black bigon, of degree at least four**: its record, rooted at the black corner after its white
corner `h₂` and listing the bigon last, is a record of the state. -/
structure BBXBig (st : OState D) (pl : BBPlan D) : Prop extends BBBase st pl where
  memX : (⟨st.bbRx pl, pl.dsX ++ [pl.e₁, st.bbRe₂ pl, st.bbH₂ pl], pl.Tx⟩ : VRec D) ∈ st.verts

/-- **The end `y` of a black bigon, of degree at least four**: its record, rooted at the black corner after its white
corner `h₁` and listing the bigon last, is a record of the state. -/
structure BBYBig (st : OState D) (pl : BBPlan D) : Prop extends BBBase st pl where
  memY : (⟨st.bbRy pl, pl.dsY ++ [st.bbE₂ pl, st.bbRe₁ pl, st.bbH₁ pl], pl.Ty⟩ : VRec D) ∈ st.verts

/-- **The data of a black bigon** in a state: the records of `x` and `y` first, rooted at the black corners after their
white corners `h₂` and `h₁` and listing the bigon last; the bigon first among the black faces, listed from `e₁`; `x`
on the shore `L`. -/
structure BBCore (st : OState D) (pl : BBPlan D) : Prop where
  verts : st.verts = ⟨st.bbRx pl, pl.dsX ++ [pl.e₁, st.bbRe₂ pl, st.bbH₂ pl], pl.Tx⟩ ::
    ⟨st.bbRy pl, pl.dsY ++ [st.bbE₂ pl, st.bbRe₁ pl, st.bbH₁ pl], pl.Ty⟩ :: pl.restV
  blacks : st.blacks = [pl.e₁, st.bbE₂ pl] :: pl.restB
  shoreX : st.C.shore pl.e₁ = false

section Parts

variable {st : OState D} {pl : BBPlan D} (dat : BBCore st pl)
include dat

/-- The core data of a black-black plan give its base data. -/
theorem BBCore.toBase : BBBase st pl := ⟨dat.blacks, dat.shoreX⟩

/-- Both ends of the data of a black bigon have degree at least four. -/
theorem BBCore.toEnds : BBEnds st pl ⟨st.bbRx pl, pl.dsX ++ [pl.e₁, st.bbRe₂ pl, st.bbH₂ pl], pl.Tx⟩
    ⟨st.bbRy pl, pl.dsY ++ [st.bbE₂ pl, st.bbRe₁ pl, st.bbH₁ pl], pl.Ty⟩ :=
  ⟨dat.toBase, dat.verts, by simp, by simp⟩

/-- The core data of a black-black plan give its data at a large vertex `x`. -/
theorem BBCore.toXBig : BBXBig st pl := ⟨dat.toBase, by rw [dat.verts]; exact List.mem_cons_self⟩

/-- The core data of a black-black plan give its data at a large vertex `y`. -/
theorem BBCore.toYBig : BBYBig st pl :=
  ⟨dat.toBase, by rw [dat.verts]; exact List.mem_cons_of_mem _ List.mem_cons_self⟩

end Parts

/-- **The data of a black bigon with both opposite faces inner**: moreover `W₁` and `W₂` first among the inner white
faces, listed to end at `re₁` and `re₂`. -/
structure BBData (st : OState D) (pl : BBPlan D) : Prop extends BBCore st pl where
  whites : st.whites = ⟨pl.w₁ :: pl.L₁ ++ [st.bbRe₁ pl], pl.R₁⟩ :: ⟨pl.w₂ :: pl.L₂ ++ [st.bbRe₂ pl], pl.R₂⟩ :: pl.restW

/-- **New legs for a black bigon** in a state: distinct names outside the legs of the state with the letters read by
the two grafts (`BBNames.exists_of_supply`). -/
structure BBFresh (Kt : OpenKit) (st : OState D) (pl : BBPlan D) : Prop where
  len_px : pl.zpx.length = (intervalLegs (st.bbI pl)).length
  len_py : pl.zpy.length = (intervalLegs (st.bbI pl)).length
  len_Lx : pl.zLx.length = (lLegs (st.bbJ pl ++ st.bbI pl)).length
  len_Ly : pl.zLy.length = (lLegs (st.bbJ pl ++ st.bbI pl)).length
  nodup : (intervalLegs (st.bbJ pl) ++ intervalLegs (st.bbI pl) ++ pl.zpx ++ pl.zpy ++ pl.zLx ++ pl.zLy).Nodup
  fresh : ∀ n ∈ st.legs, n ∉ pl.fresh
  letters_px : pl.zpx.map st.ltr = (fringeWord ((st.bbI pl).map (toFringe Kt))).map flipLetter
  letters_py : pl.zpy.map st.ltr = fringeWord ((st.bbI pl).map (toFringe Kt))
  letters_Lx : pl.zLx.map st.ltr = lWord ((st.bbJ pl ++ st.bbI pl).map (toFringe Kt))
  letters_Ly : pl.zLy.map st.ltr = (lWord ((st.bbJ pl ++ st.bbI pl).map (toFringe Kt))).map flipLetter

/-- The letter indices of a named list read as a word are those of the word. -/
theorem dims_of_letters {ltr : ℕ → Letter} {z : List ℕ} {v : Word} (h : z.map ltr = v) :
    z.map (fun n => (ltr n).1) = v.map Prod.fst := by
  rw [← h, List.map_map]
  rfl

/-- The letter indices of a named list read as a flipped word are those of the word. -/
theorem dims_of_letters_flip {ltr : ℕ → Letter} {z : List ℕ} {v : Word} (h : z.map ltr = v.map flipLetter) :
    z.map (fun n => (ltr n).1) = v.map Prod.fst := by
  rw [dims_of_letters h, List.map_map]
  rfl

/-- The names of `BBNames` from new legs for a black bigon. -/
def BBFresh.names {Kt : OpenKit} {st : OState D} {pl : BBPlan D} (f : BBFresh Kt st pl) :
    BBNames Kt st.ltr (st.bbI pl) (st.bbJ pl) where
  zpx := pl.zpx
  zpy := pl.zpy
  zLx := pl.zLx
  zLy := pl.zLy
  len_px := f.len_px
  len_py := f.len_py
  len_Lx := f.len_Lx
  len_Ly := f.len_Ly
  nodup := f.nodup
  dims_px := dims_of_letters_flip f.letters_px
  dims_py := dims_of_letters f.letters_py
  dims_Lx := dims_of_letters f.letters_Lx
  dims_Ly := dims_of_letters_flip f.letters_Ly

end SymPlGH.Decision.Even.Open
