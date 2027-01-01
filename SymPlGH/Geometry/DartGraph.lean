module

public import SymPlGH.Geometry.ApexSublist
public import SymPlGH.Bridge.RotationRowsFromOrbits
public import SymPlGH.Source.Map.MapInvariantComponentPlanarity

/-!
# The multigraph of a map given by darts, and its ordered drawing

A map on a finite set of darts `D` is a permutation system `T`: `T.left`
the rotation at the vertices, `T.right` the fixed-point-free involution
exchanging the two darts of an edge, and a labelling `vtx` of the darts by
vertices whose fibres are the cycles of `T.left`. An orientation `o`
(`o (T.right z) = !o z`) picks one dart of every edge; the edges are the
darts with `o z = true` (`OEdge`), from `vtx z` to `vtx (T.right z)`
(`dartGraph`). The darts of this multigraph are the darts of `D`
(`dartEquiv`), its rotation rows read `T.left` (`dartRows`), and the rotation
system is isomorphic to `T`, so it is plane when `T` is (`dartRows_plane`).

When the vertex `none` (the apex) carries exactly the darts
`apexDart 0, …, apexDart (n-1)`, in this rotation order, ending at the ports
`some (inl i)`, the graph without the apex has an ordered-boundary drawing
with the ports in this order (`dartGraph_orderedBoundaryDrawing`), by
`orderedBoundaryDrawing_of_apexRows_sublist`. This is the step from the
plane threaded map of Theorem 29.2 to a drawing
with the four terminals on the outer face (the map redrawn with that face
as the outer face).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.DartGraph

open PlanarHom PlanarHom.MultiGraph PlanarHom.MultiGraph.Kasteleyn PlanarHom.PlanarityLRRealization
open SymPlGH.Source SymPlGH.Bridge.RotationContour

variable {D V : Type} [Fintype D] [DecidableEq D]

/-- The edges of a map: one chosen dart of every edge. -/
abbrev OEdge (o : D → Bool) : Type := {z : D // o z = true}

variable (T : PermutationSystem D) (o : D → Bool)

/-- **The multigraph of a map**: the edge of the dart `z` runs from the
vertex of `z` to the vertex of `T.right z`. -/
def dartGraph (vtx : D → V) : MultiGraph V (OEdge o) where
  src e := vtx e.1
  dst e := vtx (T.right e.1)

/-- The dart of `D` named by a dart of the multigraph. -/
def dartOf (a : Dart (OEdge o)) : D := if a.2 then a.1.1 else T.right a.1.1

variable {T o}

/-- **The darts of the multigraph are the darts of the map.** -/
def dartEquiv (inv : Function.Involutive T.right) (ho : ∀ z, o (T.right z) = !o z) :
    Dart (OEdge o) ≃ D where
  toFun := dartOf T o
  invFun z := if h : o z = true then (⟨z, h⟩, true)
    else (⟨T.right z, by rw [ho]; simpa using h⟩, false)
  left_inv a := by
    obtain ⟨⟨z, hz⟩, b⟩ := a
    cases b
    · have : ¬ o (T.right z) = true := by rw [ho, hz]; decide
      simp [dartOf, this, inv z]
    · simp [dartOf, hz]
  right_inv z := by
    by_cases h : o z = true
    · simp [dartOf, h]
    · simp [dartOf, h, inv z]

variable (inv : Function.Involutive T.right) (ho : ∀ z, o (T.right z) = !o z)

/-- The dart equivalence of the dart graph sends `a` to `dartOf T o a`. -/
theorem dartEquiv_apply (a : Dart (OEdge o)) : dartEquiv inv ho a = dartOf T o a := rfl

/-- The host of a dart is the vertex of its oriented edge. -/
theorem dartPair_fst (vtx : D → V) (a : Dart (OEdge o)) :
    ((dartGraph T o vtx).dartPair a).1 = vtx (dartEquiv inv ho a) := by
  obtain ⟨e, b⟩ := a
  cases b <;> simp [dartPair, dartGraph, dartEquiv_apply, dartOf]

/-- Reversing a dart corresponds to the right permutation. -/
theorem dartEquiv_reverse (a : Dart (OEdge o)) :
    dartEquiv inv ho (reversePerm (OEdge o) a) = T.right (dartEquiv inv ho a) := by
  obtain ⟨e, b⟩ := a
  cases b <;> simp [reversePerm, dartEquiv_apply, dartOf, inv e.1]

/-- The rotation of the map, read on the darts of the multigraph. -/
def turn : Equiv.Perm (Dart (OEdge o)) :=
  ((dartEquiv inv ho).trans T.left).trans (dartEquiv inv ho).symm

/-- Turning a dart corresponds to the left permutation. -/
theorem dartEquiv_turn (a : Dart (OEdge o)) :
    dartEquiv inv ho (turn inv ho a) = T.left (dartEquiv inv ho a) := by
  simp [turn]

/-- Powers of turning correspond to powers of the left permutation. -/
theorem dartEquiv_turn_pow (i : ℕ) (a : Dart (OEdge o)) :
    dartEquiv inv ho ((turn inv ho ^ i) a) = (T.left ^ i) (dartEquiv inv ho a) := by
  induction i with
  | zero => rfl
  | succ i ih => rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
      dartEquiv_turn, ih]

/-- Two darts lie in the same turn cycle exactly when they lie in the same left cycle. -/
theorem turn_sameCycle_iff (a b : Dart (OEdge o)) :
    (turn inv ho).SameCycle a b ↔ T.left.SameCycle (dartEquiv inv ho a) (dartEquiv inv ho b) := by
  constructor
  · intro h
    obtain ⟨i, hi⟩ := h.exists_nat_pow_eq
    exact ⟨i, by rw [zpow_natCast, ← dartEquiv_turn_pow, hi]⟩
  · intro h
    obtain ⟨i, hi⟩ := h.exists_nat_pow_eq
    exact ⟨i, (dartEquiv inv ho).injective (by rw [zpow_natCast, dartEquiv_turn_pow, hi])⟩

section Rows

variable {vtx : D → V} (host : ∀ a b, T.left.SameCycle a b ↔ vtx a = vtx b)

include host in
/-- Two darts lie in the same turn cycle exactly when they have the same host. -/
theorem host_orbit (a b : Dart (OEdge o)) :
    (turn inv ho).SameCycle a b ↔
      ((dartGraph T o vtx).dartPair a).1 = ((dartGraph T o vtx).dartPair b).1 := by
  rw [turn_sameCycle_iff, host, dartPair_fst inv ho, dartPair_fst inv ho]

/-- **The rotation rows of the map.** -/
def dartRows : RotationRows (dartGraph T o vtx) :=
  RotationRows.ofHostOrbits _ (turn inv ho) (host_orbit inv ho host)

/-- The rows of the dart graph have the turn rotation. -/
theorem dartRows_rotation : (dartRows inv ho host).rotation = turn inv ho :=
  RotationRows.ofHostOrbits_rotation _ _ _

end Rows

/-! ### The apex row -/

section Apex

variable {n : ℕ} [NeZero n] {W : Type} [Fintype W] {vtx : D → Option (Fin n ⊕ W)}
  (host : ∀ a b, T.left.SameCycle a b ↔ vtx a = vtx b)
  (apexDart : Fin n → D) (apex_rot : ∀ i, T.left (apexDart i) = apexDart (i + 1))
  (apex_vtx : ∀ z, vtx z = none ↔ ∃ i, z = apexDart i)
  (apex_dst : ∀ i, vtx (T.right (apexDart i)) = some (.inl i))
  (apex_o : ∀ i, o (apexDart i) = true)

include apex_dst in
/-- The apex dart map is injective. -/
theorem apexDart_injective : Function.Injective apexDart := by
  intro i j h
  have := apex_dst i
  rw [h, apex_dst j] at this
  simpa using this.symm

/-- The apex edges. -/
def apexEdge (i : Fin n) : OEdge o := ⟨apexDart i, apex_o i⟩

/-- The apex row. -/
def apexRow : List (Dart (OEdge o)) := List.ofFn fun i => (apexEdge apexDart apex_o i, true)

include apex_dst in
/-- The apex row has distinct entries. -/
theorem apexRow_nodup : (apexRow apexDart apex_o).Nodup := by
  rw [apexRow, List.nodup_ofFn]
  intro i j h
  apply apexDart_injective apexDart apex_dst
  have := congrArg (fun a : Dart (OEdge o) => a.1.1) h
  simpa [apexEdge] using this

/-- The rows with the apex row listed from `apexDart 0`. -/
def apexRows : RotationRows (dartGraph T o vtx) where
  row v := if v = none then apexRow apexDart apex_o else (dartRows inv ho host).row v
  nodup v := by
    split
    · exact apexRow_nodup apexDart apex_dst apex_o
    · exact (dartRows inv ho host).nodup v
  mem v a := by
    split
    · rename_i hv
      subst hv
      rw [dartPair_fst inv ho, apex_vtx]
      constructor
      · intro ha
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
        exact ⟨i, by simp [dartEquiv_apply, dartOf, apexEdge]⟩
      · rintro ⟨i, hi⟩
        apply List.mem_ofFn.mpr
        refine ⟨i, (dartEquiv inv ho).injective ?_⟩
        simp [dartEquiv_apply, dartOf, apexEdge, hi]
    · exact (dartRows inv ho host).mem v a

/-- The cyclic permutation of an injective tuple sends its `i`-th entry to its `(i + 1)`-th. -/
theorem formPerm_ofFn_apply {α : Type} [DecidableEq α] (g : Fin n → α) (hg : Function.Injective g)
    (i : Fin n) : (List.ofFn g).formPerm (g i) = g (i + 1) := by
  have hnd : (List.ofFn g).Nodup := List.nodup_ofFn.mpr hg
  have hi : (i : ℕ) < (List.ofFn g).length := by simp
  have := List.formPerm_apply_getElem (List.ofFn g) hnd i hi
  simp only [List.getElem_ofFn, List.length_ofFn] at this
  rw [this]
  congr 1
  ext
  simp [Fin.val_add]

include apex_rot in
/-- The rows with apex have the turn rotation. -/
theorem apexRows_rotation : (apexRows inv ho host apexDart apex_vtx apex_dst apex_o).rotation =
    turn inv ho := by
  ext1 a
  rw [RotationRows.rotation_apply]
  simp only [apexRows]
  by_cases ha : ((dartGraph T o vtx).dartPair a).1 = none
  · simp only [ha, ↓reduceIte]
    rw [dartPair_fst inv ho, apex_vtx] at ha
    obtain ⟨i, hi⟩ := ha
    have ea : a = (apexEdge apexDart apex_o i, true) :=
      (dartEquiv inv ho).injective (by simp [dartEquiv_apply, dartOf, apexEdge, hi])
    subst ea
    rw [apexRow, formPerm_ofFn_apply _ (fun i j h => by
      have := congrArg (fun a : Dart (OEdge o) => a.1.1) h
      exact apexDart_injective apexDart apex_dst (by simpa [apexEdge] using this))]
    apply (dartEquiv inv ho).injective
    rw [dartEquiv_turn]
    simp [dartEquiv_apply, dartOf, apexEdge, apex_rot]
  · simp only [ha, ↓reduceIte]
    rw [← RotationRows.rotation_apply, dartRows_rotation]

include apex_rot in
/-- The rotation system of the apex rows is the map. -/
def apexRowsIso :
    (rotationSystem (apexRows inv ho host apexDart apex_vtx apex_dst apex_o)).Isomorphism T where
  pointEquiv := dartEquiv inv ho
  left_commutes a := by
    change dartEquiv inv ho ((apexRows inv ho host apexDart apex_vtx apex_dst apex_o).rotation a) = _
    rw [apexRows_rotation inv ho host apexDart apex_rot, dartEquiv_turn]
  right_commutes a := dartEquiv_reverse inv ho a

include inv ho host apex_rot apex_vtx apex_dst apex_o in
/-- **A plane map with an apex is an ordered-boundary drawing** of its
graph without the apex, the ports `inl i` in the rotation order of the
apex. -/
theorem dartGraph_orderedBoundaryDrawing (plane : T.planarEulerMeasure = 0) :
    Nonempty (OrderedBoundaryDrawing (apexFreeGraph (dartGraph T o vtx))) := by
  let R := apexRows inv ho host apexDart apex_vtx apex_dst apex_o
  have hplane : (rotationSystem R).planarEulerMeasure = 0 := by
    rw [(apexRowsIso inv ho host apexDart apex_rot apex_vtx apex_dst apex_o).planarEulerMeasure_eq]
    convert plane using 1
  refine orderedBoundaryDrawing_of_apexRows_sublist (dartGraph T o vtx) R hplane
    (apexEdge apexDart apex_o) 0 ?_ ?_
  · rw [List.rotate_zero]
    exact List.Sublist.refl _
  · intro i
    exact apex_dst i

end Apex

end SymPlGH.DartGraph
