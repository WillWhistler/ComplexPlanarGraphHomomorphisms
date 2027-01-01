module

public import SymPlGH.Decision.Even.Open.StateBB
public import SymPlGH.Decision.Even.Open.StateMergeGeo

/-!
# The geometry of a black bigon in a state

Lemma 14.9 (the shaded bigon): for the black faces of a black bigon in a
state (`BBBase`), the bigon is a black face of two darts, the corners of the two vertices around it alternate in
colour,
and the shores of `x` and `y` are `L` and `R`; the darts of an end of degree at least four lie on its shore
(`BBXBig.shore_x`, `BBYBig.shore_y`). The data of a black bigon (`BBCore`) have these parts.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Source.Permutation
open SymPlGH.Decision.Even (PlaneMaps)

variable {D : Type} [Fintype D] [DecidableEq D]

/-! ### Colours and shores around a black bigon -/

section Colours

variable (st : OState D) (pl : BBPlan D)

/-- The left neighbour of `re₁` is `e₂`. -/
theorem OState.bb_left_re₁ : st.S.left (st.bbRe₁ pl) = st.bbE₂ pl := rfl

/-- The left neighbour of the first hinge is the first re-entry dart. -/
theorem OState.bb_left_h₁ : st.S.left (st.bbH₁ pl) = st.bbRe₁ pl := by
  simp [OState.bbH₁]

/-- The left neighbour of the second hinge is the second re-entry dart. -/
theorem OState.bb_left_h₂ : st.S.left (st.bbH₂ pl) = st.bbRe₂ pl := by
  simp [OState.bbH₂]

/-- The left neighbour of `rx` is `h₂`. -/
theorem OState.bb_left_rx : st.S.left (st.bbRx pl) = st.bbH₂ pl := by
  simp [OState.bbRx]

/-- The left neighbour of `ry` is `h₁`. -/
theorem OState.bb_left_ry : st.S.left (st.bbRy pl) = st.bbH₁ pl := by
  simp [OState.bbRy]

end Colours

section Geo

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {st : OState D} (inv : StateInv Kt letters decs PM st) {pl : BBPlan D} (dat : BBBase st pl)

include dat in
/-- The bigon is a black face. -/
theorem BBBase.memB : [pl.e₁, st.bbE₂ pl] ∈ st.blacks := by rw [dat.blacks]; exact List.mem_cons_self

include dat in
/-- Every remaining black face is a black face. -/
theorem BBBase.memRestB {L : List D} (hL : L ∈ pl.restB) : L ∈ st.blacks := by
  rw [dat.blacks]; exact List.mem_cons_of_mem _ hL

include inv dat in
/-- **The bigon is a black face of two darts.** -/
theorem BBBase.bigonCycle : IsCycleList (facePerm st.S) [pl.e₁, st.bbE₂ pl] ∧
    st.C.faceColour pl.e₁ = true ∧ st.C.faceColour (st.bbE₂ pl) = true := by
  obtain ⟨cyc, col⟩ := inv.records.blackCycle _ dat.memB
  exact ⟨cyc, col _ List.mem_cons_self, col _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩

include inv dat in
/-- The face permutation sends `e₂` to `e₁`. -/
theorem BBBase.phi_e₂ : facePerm st.S (st.bbE₂ pl) = pl.e₁ := by
  have h := (dat.bigonCycle inv).1.2.2 1 (by simp)
  simpa using h

include inv dat in
/-- **The corner `P_x` precedes `e₁` at `x`.** -/
theorem BBBase.left_re₂ : st.S.left (st.bbRe₂ pl) = pl.e₁ := dat.phi_e₂ inv

include inv dat in
/-- The second re-entry dart is black. -/
theorem BBBase.black_re₂ : st.black (st.bbRe₂ pl) = true := by
  unfold OState.black
  rw [dat.left_re₂ inv]
  exact (dat.bigonCycle inv).2.1

include inv dat in
/-- The first re-entry dart is black. -/
theorem BBBase.black_re₁ : st.black (st.bbRe₁ pl) = true := by
  unfold OState.black
  rw [OState.bb_left_re₁]
  exact (dat.bigonCycle inv).2.2

include inv dat in
/-- The second hinge is white. -/
theorem BBBase.white_h₂ : st.black (st.bbH₂ pl) = false := by
  unfold OState.black
  rw [OState.bb_left_h₂, OState.bbRe₂, st.C.colourAcrossEdge, (dat.bigonCycle inv).2.2]
  rfl

include inv dat in
/-- The first hinge is white. -/
theorem BBBase.white_h₁ : st.black (st.bbH₁ pl) = false := by
  unfold OState.black
  rw [OState.bb_left_h₁, OState.bbRe₁, st.C.colourAcrossEdge, (dat.bigonCycle inv).2.1]
  rfl

include inv dat in
/-- The second re-entry dart is on the left shore. -/
theorem BBBase.shore_re₂ : st.C.shore (st.bbRe₂ pl) = false := by
  have h := st.C.shoreAtVertex (st.bbRe₂ pl)
  rw [dat.left_re₂ inv] at h
  rw [← h]
  exact dat.shoreX

include dat in
/-- The first re-entry dart is on the right shore. -/
theorem BBBase.shore_re₁ : st.C.shore (st.bbRe₁ pl) = true := by
  rw [OState.bbRe₁, st.C.shoreAcrossEdge, dat.shoreX]
  rfl

include dat in
/-- The second bigon dart is on the right shore. -/
theorem BBBase.shore_e₂ : st.C.shore (st.bbE₂ pl) = true := by
  rw [← OState.bb_left_re₁, st.C.shoreAtVertex]
  exact dat.shore_re₁

include inv dat in
/-- The second hinge is on the left shore. -/
theorem BBBase.shore_h₂ : st.C.shore (st.bbH₂ pl) = false := by
  rw [← st.C.shoreAtVertex, OState.bb_left_h₂]
  exact dat.shore_re₂ inv

include dat in
/-- The first hinge is on the right shore. -/
theorem BBBase.shore_h₁ : st.C.shore (st.bbH₁ pl) = true := by
  rw [← st.C.shoreAtVertex, OState.bb_left_h₁]
  exact dat.shore_re₁

include inv dat in
/-- The root of `x` is on the left shore. -/
theorem BBBase.shore_rx : st.C.shore (st.bbRx pl) = false := by
  rw [← st.C.shoreAtVertex, OState.bb_left_rx]
  exact dat.shore_h₂ inv

include dat in
/-- The root of `y` is on the right shore. -/
theorem BBBase.shore_ry : st.C.shore (st.bbRy pl) = true := by
  rw [← st.C.shoreAtVertex, OState.bb_left_ry]
  exact dat.shore_h₁

include inv dat in
/-- The far end of the first edge of the bigon lies on a white face. -/
theorem BBBase.white_re₁ : st.C.faceColour (st.bbRe₁ pl) = false := by
  rw [OState.bbRe₁, st.C.colourAcrossEdge, (dat.bigonCycle inv).2.1]
  rfl

include inv dat in
/-- The far end of the second edge of the bigon lies on a white face. -/
theorem BBBase.white_re₂ : st.C.faceColour (st.bbRe₂ pl) = false := by
  rw [OState.bbRe₂, st.C.colourAcrossEdge, (dat.bigonCycle inv).2.2]
  rfl

end Geo

section Ends

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {st : OState D} (inv : StateInv Kt letters decs PM st) {pl : BBPlan D}

/-- Every remaining vertex record is a vertex of the state. -/
theorem BBEnds.memRest {recX recY : VRec D} (dat : BBEnds st pl recX recY) {v : VRec D} (hv : v ∈ pl.restV) :
    v ∈ st.verts := by
  rw [dat.verts]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hv)

/-- The first end record is a vertex of the state. -/
theorem BBEnds.mem_xr {recX recY : VRec D} (dat : BBEnds st pl recX recY) : recX ∈ st.verts := by
  rw [dat.verts]; exact List.mem_cons_self

/-- The second end record is a vertex of the state. -/
theorem BBEnds.mem_yr {recX recY : VRec D} (dat : BBEnds st pl recX recY) : recY ∈ st.verts := by
  rw [dat.verts]; exact List.mem_cons_of_mem _ List.mem_cons_self

include inv in
/-- The white corner `h₂` of `x` in `W₂` is a dart of `x`. -/
theorem BBEnds.h₂_mem {recX recY : VRec D} (dat : BBEnds st pl recX recY) :
    st.bbH₂ pl ∈ recX.root :: recX.ds :=
  (inv.records.vertCycle _ (List.mem_map.mpr ⟨_, dat.mem_xr, rfl⟩)).apply_mem dat.hasX.2

include inv in
/-- The white corner `h₁` of `y` in `W₁` is a dart of `y`. -/
theorem BBEnds.h₁_mem {recX recY : VRec D} (dat : BBEnds st pl recX recY) :
    st.bbH₁ pl ∈ recY.root :: recY.ds :=
  (inv.records.vertCycle _ (List.mem_map.mpr ⟨_, dat.mem_yr, rfl⟩)).apply_mem dat.hasY.2

include inv in
/-- The record of `x` is a cycle of `left⁻¹` from its root. -/
theorem BBXBig.cycX (dat : BBXBig st pl) :
    IsCycleList st.S.left⁻¹ (st.bbRx pl :: (pl.dsX ++ [pl.e₁, st.bbRe₂ pl, st.bbH₂ pl])) :=
  inv.records.vertCycle _ (List.mem_map.mpr ⟨_, dat.memX, rfl⟩)

include inv in
/-- The record of `y` is a cycle of `left⁻¹` from its root. -/
theorem BBYBig.cycY (dat : BBYBig st pl) :
    IsCycleList st.S.left⁻¹ (st.bbRy pl :: (pl.dsY ++ [st.bbE₂ pl, st.bbRe₁ pl, st.bbH₁ pl])) :=
  inv.records.vertCycle _ (List.mem_map.mpr ⟨_, dat.memY, rfl⟩)

include inv in
/-- **The darts of `x` lie on the shore `L`.** -/
theorem BBXBig.shore_x (dat : BBXBig st pl) {z : D}
    (hz : z ∈ st.bbRx pl :: (pl.dsX ++ [pl.e₁, st.bbRe₂ pl, st.bbH₂ pl])) : st.C.shore z = false := by
  rcases List.mem_cons.mp hz with rfl | h
  · exact dat.shore_rx inv
  · rw [inv.shore_of_mem dat.memX h]
    exact dat.shore_rx inv

include inv in
/-- **The darts of `y` lie on the shore `R`.** -/
theorem BBYBig.shore_y (dat : BBYBig st pl) {z : D}
    (hz : z ∈ st.bbRy pl :: (pl.dsY ++ [st.bbE₂ pl, st.bbRe₁ pl, st.bbH₁ pl])) : st.C.shore z = true := by
  rcases List.mem_cons.mp hz with rfl | h
  · exact dat.shore_ry
  · rw [inv.shore_of_mem dat.memY h]
    exact dat.shore_ry

end Ends

/-! ### The data of a black bigon -/

section GeoCore

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {st : OState D} (inv : StateInv Kt letters decs PM st) {pl : BBPlan D} (dat : BBCore st pl)

include dat in
/-- The vertex record of `x` is a vertex of the state. -/
theorem BBCore.memX : (⟨st.bbRx pl, pl.dsX ++ [pl.e₁, st.bbRe₂ pl, st.bbH₂ pl], pl.Tx⟩ : VRec D) ∈ st.verts :=
  dat.toXBig.memX

include dat in
/-- The vertex record of `y` is a vertex of the state. -/
theorem BBCore.memY : (⟨st.bbRy pl, pl.dsY ++ [st.bbE₂ pl, st.bbRe₁ pl, st.bbH₁ pl], pl.Ty⟩ : VRec D) ∈ st.verts :=
  dat.toYBig.memY

include dat in
/-- Every remaining vertex record is a vertex of the state. -/
theorem BBCore.memRest {v : VRec D} (hv : v ∈ pl.restV) : v ∈ st.verts := dat.toEnds.memRest hv

include dat in
/-- The bigon is a black face. -/
theorem BBCore.memB : [pl.e₁, st.bbE₂ pl] ∈ st.blacks := dat.toBase.memB

include dat in
/-- Every remaining black face is a black face. -/
theorem BBCore.memRestB {L : List D} (hL : L ∈ pl.restB) : L ∈ st.blacks := dat.toBase.memRestB hL

include inv dat in
/-- The bigon is a black face cycle. -/
theorem BBCore.bigonCycle : IsCycleList (facePerm st.S) [pl.e₁, st.bbE₂ pl] ∧
    st.C.faceColour pl.e₁ = true ∧ st.C.faceColour (st.bbE₂ pl) = true := dat.toBase.bigonCycle inv

include inv dat in
/-- The face permutation sends `e₂` to `e₁`. -/
theorem BBCore.phi_e₂ : facePerm st.S (st.bbE₂ pl) = pl.e₁ := dat.toBase.phi_e₂ inv

include inv dat in
/-- The left neighbour of `re₂` is `e₁`. -/
theorem BBCore.left_re₂ : st.S.left (st.bbRe₂ pl) = pl.e₁ := dat.toBase.left_re₂ inv

include inv dat in
/-- The second re-entry dart is black. -/
theorem BBCore.black_re₂ : st.black (st.bbRe₂ pl) = true := dat.toBase.black_re₂ inv

include inv dat in
/-- The first re-entry dart is black. -/
theorem BBCore.black_re₁ : st.black (st.bbRe₁ pl) = true := dat.toBase.black_re₁ inv

include inv dat in
/-- The second hinge is white. -/
theorem BBCore.white_h₂ : st.black (st.bbH₂ pl) = false := dat.toBase.white_h₂ inv

include inv dat in
/-- The first hinge is white. -/
theorem BBCore.white_h₁ : st.black (st.bbH₁ pl) = false := dat.toBase.white_h₁ inv

include inv dat in
/-- The second re-entry dart is on the left shore. -/
theorem BBCore.shore_re₂ : st.C.shore (st.bbRe₂ pl) = false := dat.toBase.shore_re₂ inv

include dat in
/-- The first re-entry dart is on the right shore. -/
theorem BBCore.shore_re₁ : st.C.shore (st.bbRe₁ pl) = true := dat.toBase.shore_re₁

include dat in
/-- The second bigon dart is on the right shore. -/
theorem BBCore.shore_e₂ : st.C.shore (st.bbE₂ pl) = true := dat.toBase.shore_e₂

include inv dat in
/-- The second hinge is on the left shore. -/
theorem BBCore.shore_h₂ : st.C.shore (st.bbH₂ pl) = false := dat.toBase.shore_h₂ inv

include dat in
/-- The first hinge is on the right shore. -/
theorem BBCore.shore_h₁ : st.C.shore (st.bbH₁ pl) = true := dat.toBase.shore_h₁

include inv dat in
/-- The root of `x` is on the left shore. -/
theorem BBCore.shore_rx : st.C.shore (st.bbRx pl) = false := dat.toBase.shore_rx inv

include dat in
/-- The root of `y` is on the right shore. -/
theorem BBCore.shore_ry : st.C.shore (st.bbRy pl) = true := dat.toBase.shore_ry

include inv dat in
/-- The darts of `x` form a cycle of the inverse left move. -/
theorem BBCore.cycX : IsCycleList st.S.left⁻¹ (st.bbRx pl :: (pl.dsX ++ [pl.e₁, st.bbRe₂ pl, st.bbH₂ pl])) :=
  dat.toXBig.cycX inv

include inv dat in
/-- The darts of `y` form a cycle of the inverse left move. -/
theorem BBCore.cycY :
    IsCycleList st.S.left⁻¹ (st.bbRy pl :: (pl.dsY ++ [st.bbE₂ pl, st.bbRe₁ pl, st.bbH₁ pl])) :=
  dat.toYBig.cycY inv

include inv dat in
/-- The face of the first re-entry dart is white. -/
theorem BBCore.white_re₁ : st.C.faceColour (st.bbRe₁ pl) = false := dat.toBase.white_re₁ inv

include inv dat in
/-- The face of the second re-entry dart is white. -/
theorem BBCore.white_re₂ : st.C.faceColour (st.bbRe₂ pl) = false := dat.toBase.white_re₂ inv

end GeoCore

section GeoInner

variable {st : OState D} {pl : BBPlan D} (dat : BBData st pl)

include dat in
/-- The first white face is a white face of the state. -/
theorem BBData.memW₁ : pl.w₁ :: pl.L₁ ++ [st.bbRe₁ pl] ∈ st.whites.map (·.ds) := by
  rw [dat.whites]; exact List.mem_cons_self

include dat in
/-- The second white face is a white face of the state. -/
theorem BBData.memW₂ : pl.w₂ :: pl.L₂ ++ [st.bbRe₂ pl] ∈ st.whites.map (·.ds) := by
  rw [dat.whites]; exact List.mem_cons_of_mem _ List.mem_cons_self

include dat in
/-- Every remaining white face is a white face of the state. -/
theorem BBData.memRestW {w : WRec D} (hw : w ∈ pl.restW) : w.ds ∈ st.whites.map (·.ds) := by
  rw [dat.whites]; exact List.mem_map.mpr ⟨w, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw), rfl⟩

end GeoInner

end SymPlGH.Decision.Even.Open
