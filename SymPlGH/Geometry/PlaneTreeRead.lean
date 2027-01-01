module

public import SymPlGH.Geometry.PlaneTreeWalkRun
public import SymPlGH.Geometry.ContourProgram
public import SymPlGH.Problem.ComputedRotationCutLift

/-!
# Reading plane tree data off a contour code

Lemmas 15.7 and 17.22 and Section 13.

The computed rotation map of a mixed code has the darts `0, …, 2m − 1`; dart `d` lies on the
edge occurrence `d / 2`, its mate is `d + 1` or `d − 1` (`mateN`) and its host is the source of
the edge for odd `d` and the target for even `d` (`hostN`). Given a correct contour code of the
map with one component, the walk of its component is read dart by dart (`readBack`): the root
vertex is the host of the root dart, a tree dart whose mate was already met is a step up, any
other tree dart a step down across its edge, an off-tree dart a leg; the cap order of the
off-tree darts is read as edges.

* `PlaneTreeCorrectOn`: the correctness of a plane tree code for any far-end function, list of
  vertices and leg table (`PlaneTreeCorrect g` is the two-sorted instance:
  `planeTreeCorrect_iff`).
* `planeTreeCorrectOn_readBack`: the read code is correct, for any injective naming `vc` of the
  vertices, far-end function and leg table matching the edge ends. Only the correctness of the
  contour code enters (spanning forest, one walk, closed and covering walk, tree caps, caps);
  planarity is used by the contour program, not here.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Geometry

open SymPlGH.Source PlanarHom.Complexity SymPlGH.Medial PlanarHom.RadialPotts.Assembly

/-- **Correctness of a plane tree code** for a far-end function `far`, the list of vertices
`verts`, `edgeCount` edges and the legs `edgeLegsOf e` of each edge. -/
structure PlaneTreeCorrectOn (far : ℕ → VertexCode → Option VertexCode) (verts : List VertexCode)
    (edgeCount : ℕ) (edgeLegsOf : ℕ → List (ℕ × VertexCode)) (code : PlaneTreeCode) : Prop where
  /-- The walk replays from the root. -/
  replays : (walkRunOn far (WalkState.init code.1) code.2.1).isSome
  /-- The walk returns to the root. -/
  returns : ∀ st, walkRunOn far (WalkState.init code.1) code.2.1 = some st → st.stack = [code.1]
  /-- Every vertex is entered exactly once. -/
  entered : ∀ st, walkRunOn far (WalkState.init code.1) code.2.1 = some st → st.entered.Perm verts
  /-- Each tree edge is crossed down once. -/
  downs_nodup : ∀ st, walkRunOn far (WalkState.init code.1) code.2.1 = some st → st.downs.Nodup
  /-- Each off-tree edge is met once at each end, and no tree edge is met as a leg. -/
  legs : ∀ st, walkRunOn far (WalkState.init code.1) code.2.1 = some st →
    st.legs.Perm (((List.range edgeCount).filter fun e => e ∉ st.downs).flatMap edgeLegsOf)
  /-- The cap order removes adjacent legs down to the empty word. -/
  caps : ∀ st, walkRunOn far (WalkState.init code.1) code.2.1 = some st →
    capRun st.legs code.2.2 = some []

/-- **The two-sorted correctness is the instance** with the far ends and legs of the graph. -/
theorem planeTreeCorrect_iff (g : SymPlGH.TwoSorted.GraphCode) (code : PlaneTreeCode) :
    PlaneTreeCorrect g code ↔
      PlaneTreeCorrectOn (farEnd g) (vertexCodes g) g.edges.length (edgeLegs g) code := by
  have e := walkRun_eq_walkRunOn g (WalkState.init code.1) code.2.1
  constructor
  · intro h
    exact ⟨e ▸ h.1, e ▸ h.2, e ▸ h.3, e ▸ h.4, e ▸ h.5, e ▸ h.6⟩
  · intro h
    exact ⟨e ▸ h.1, e ▸ h.2, e ▸ h.3, e ▸ h.4, e ▸ h.5, e ▸ h.6⟩

/-- Flat maps of entrywise permuted lists are permutations. -/
theorem perm_flatMap_of_perm {α β : Type} (l : List α) (f g : α → List β)
    (h : ∀ a ∈ l, (f a).Perm (g a)) : (l.flatMap f).Perm (l.flatMap g) := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons a l ih =>
    simp only [List.flatMap_cons]
    exact (h a List.mem_cons_self).append (ih fun b hb => h b (List.mem_cons_of_mem _ hb))

/-! ## Darts of the computed map as numbers -/

/-- The mate of a dart. -/
def mateN (d : ℕ) : ℕ := if d % 2 = 1 then d - 1 else d + 1

/-- The host of a dart: the source of its edge for odd darts, the target for even darts. -/
def hostN (edges : List (ℕ × ℕ × ℕ)) (d : ℕ) : ℕ :=
  if d % 2 = 1 then (edges.getD (d / 2) (0, 0, 0)).1 else (edges.getD (d / 2) (0, 0, 0)).2.1

/-- The tree flag of a dart. -/
def flagN (flags : List Bool) (d : ℕ) : Bool := flags.getD d false

/-- A dart and its mate have the same edge index. -/
theorem div_two_mateN (d : ℕ) : mateN d / 2 = d / 2 := by
  unfold mateN; split_ifs <;> omega

/-- Two darts of the same edge are equal or mates. -/
theorem eq_or_eq_mateN_of_div {x y : ℕ} (h : x / 2 = y / 2) : y = x ∨ y = mateN x := by
  unfold mateN; split_ifs <;> omega

/-- The mate of a dart is a dart. -/
theorem mateN_lt {d n : ℕ} (h : d < 2 * n) : mateN d < 2 * n := by
  unfold mateN; split_ifs <;> omega

/-- **The read plane tree code**: the root at the host of the root dart, the steps of the
walk, the cap order as edges. -/
def readBack (vc : ℕ → VertexCode) (edges : List (ℕ × ℕ × ℕ)) (code : ContourCode)
    (walk : List ℕ) : PlaneTreeCode :=
  let c := code.2.headD (0, 0, [], [])
  (vc (hostN edges c.1), TreeWalk.stepsAux mateN (flagN code.1) (· / 2) [] walk,
    c.2.2.1.map (· / 2))

section Map

variable (code : MixedCode) {bt ut : ℕ} (hv : code.Valid bt ut)

/-- The pairing of the computed rotation map sends each dart to its numeric mate. -/
theorem computed_pairing_val (d : Fin (computedRotationMap code hv).dartCount) :
    ((computedRotationMap code hv).pairing d).val = mateN d.val := by
  obtain ⟨⟨e, side⟩, rfl⟩ := (dartIndexEquiv code.edges.length).surjective d
  rw [computedRotationMap_pairing_apply]
  cases side <;>
    simp [dartIndexEquiv_val, dartIndex, PlanarHom.PlanarityLRRealization.reversePerm, mateN]

/-- The host of dart `d` of the computed rotation map is the vertex `hostN code.edges d`. -/
theorem computed_host_val (d : Fin (2 * code.edges.length)) :
    (computedRotationDartHost code hv d).val = hostN code.edges d.val := by
  obtain ⟨⟨e, side⟩, rfl⟩ := (dartIndexEquiv code.edges.length).surjective d
  have he : e.val < code.edges.length := e.isLt
  cases side
  · rw [computedRotationDartHost_first]
    have h1 : (dartIndexEquiv code.edges.length (e, false)).val = 2 * e.val := by
      simp [dartIndexEquiv_val, dartIndex]
    rw [h1, hostN]
    simp only [MixedCode.toMultiGraph, List.get_eq_getElem]
    rw [show 2 * e.val / 2 = e.val by omega, List.getD_eq_getElem _ _ he]
    simp only [show ¬ (2 * e.val % 2 = 1) by omega, ↓reduceIte]
  · rw [computedRotationDartHost_second]
    have h1 : (dartIndexEquiv code.edges.length (e, true)).val = 2 * e.val + 1 := by
      simp [dartIndexEquiv_val, dartIndex]
    rw [h1, hostN]
    simp only [MixedCode.toMultiGraph, List.get_eq_getElem]
    rw [show (2 * e.val + 1) / 2 = e.val by omega, List.getD_eq_getElem _ _ he]
    simp only [show (2 * e.val + 1) % 2 = 1 by omega, ↓reduceIte]

/-- The rotation of the computed rotation map keeps the host of every dart. -/
theorem computed_host_rotation (d : Fin (computedRotationMap code hv).dartCount) :
    hostN code.edges ((computedRotationMap code hv).rotation d).val = hostN code.edges d.val := by
  have h1 := computed_host_val code hv ((computedRotationMap code hv).rotation d)
  have h2 := computed_host_val code hv d
  exact h1.symm.trans ((congrArg Fin.val (computedRotationDartHost_rotation code hv d)).trans h2)

end Map

end SymPlGH.Geometry
