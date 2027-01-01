module

public import SymPlGH.Geometry.ApexCut
public import SymPlGH.Geometry.BoundaryRelabel
public import SymPlGH.Problem.Measured.MeasuredPlaneDrawing
public import SymPlGH.Problem.BoundaryPolygonalization
public import SymPlGH.Problem.AxisPreservingTreeQuotient
public import SymPlGH.Problem.Ordered.OrderedGraphDrawing

/-!
# Plane rotation rows with an apex are ordered-boundary drawings

Let `Γ` be a graph on `Option (Fin n ⊕ V)` whose vertex `none` (the apex)
carries exactly the edges `outerEdge i`, from the apex to the port
`some (inl i)`, listed in this order by the apex row of plane rotation rows
of `Γ`. Then the graph without the apex (`innerGraph`) has an
ordered-boundary drawing with the ports `inl i` on the axis in this order
(`orderedBoundaryDrawing_of_apexRows`).

The route: the rows are realized by a plane drawing with straight germs and
measured angles (`RotationWheel.exists_measuredPlaneDrawing`); the outer
edges are cut on a small circle about the apex and the circle is opened onto
the axis by a Möbius chart (`ApexCut.exists_cutDrawing`); the pendant pieces
of the outer edges are contracted into their cut points
(`PolygonalDrawing.exists_quotientDrawing_preserving_axis`); the measured
order of the apex row is the order of the cut points up to a rotation or a
reflection, which `BoundaryRelabel` removes.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH

open PlanarHom PlanarHom.MultiGraph PlanarHom.MultiGraph.Kasteleyn PlanarHom.PlanarityLRRealization
open PlanarHom.CirclePoleChart SymPlGH.Bridge.RotationContour SymPlGH.Bridge.RotationWheel
open SymPlGH.ApexCut SymPlGH.BoundaryRelabel

variable {n : ℕ} {V E : Type}

/-- The graph without its apex: the edges away from the apex, between the
other vertices. -/
def innerGraph (Γ : MultiGraph (Option (Fin n ⊕ V)) E) (outerEdge : Fin n → E)
    (srcNe : ∀ e : Inner outerEdge, Γ.src e.1 ≠ none) (dstNe : ∀ e : Inner outerEdge, Γ.dst e.1 ≠ none) :
    MultiGraph (Fin n ⊕ V) (Inner outerEdge) where
  src e := unwrap (srcNe e)
  dst e := unwrap (dstNe e)

/-! ### Dihedral form of a measured row -/

/-- A permutation commuting with the cyclic rotation is a right translation. -/
theorem eq_addRight_of_semiconj {m : ℕ} (f : Equiv.Perm (Fin (m + 1)))
    (h : Function.Semiconj f (finRotate (m + 1)) (finRotate (m + 1))) :
    f = Equiv.addRight (f 0) := by
  have key : ∀ k : ℕ, ∀ i : Fin (m + 1), i.val = k → f i = i + f 0 := by
    intro k
    induction k with
    | zero => intro i hi; rw [show i = 0 from Fin.ext hi, zero_add]
    | succ k ih =>
      intro i hi
      have hk : k < m + 1 := by have := i.isLt; omega
      let j : Fin (m + 1) := ⟨k, hk⟩
      have hj : j + 1 = i := Fin.ext (by
        rw [Fin.val_add_one_of_lt (by rw [Fin.lt_def, Fin.val_last]; have := i.isLt; simp [j]; omega)]
        simp [j, hi])
      have := h j
      rw [finRotate_apply, finRotate_apply, hj] at this
      rw [this, ih j rfl, ← hj]
      abel
  ext i
  simp [key i.val i rfl]

/-- A permutation conjugating the rotation to its inverse is a reflection. -/
theorem eq_subLeft_of_semiconj {m : ℕ} (f : Equiv.Perm (Fin (m + 1)))
    (h : Function.Semiconj f (finRotate (m + 1)) (finRotate (m + 1)).symm) :
    f = Equiv.subLeft (f 0) := by
  have key : ∀ k : ℕ, ∀ i : Fin (m + 1), i.val = k → f i = f 0 - i := by
    intro k
    induction k with
    | zero => intro i hi; rw [show i = 0 from Fin.ext hi, sub_zero]
    | succ k ih =>
      intro i hi
      have hk : k < m + 1 := by have := i.isLt; omega
      let j : Fin (m + 1) := ⟨k, hk⟩
      have hj : j + 1 = i := Fin.ext (by
        rw [Fin.val_add_one_of_lt (by rw [Fin.lt_def, Fin.val_last]; have := i.isLt; simp [j]; omega)]
        simp [j, hi])
      have := h j
      rw [finRotate_apply, hj] at this
      rw [this, ih j rfl, ← hj]
      have e : (finRotate (m + 1)).symm (f 0 - j) + 1 = f 0 - j := by
        rw [← finRotate_apply, Equiv.apply_symm_apply]
      calc (finRotate (m + 1)).symm (f 0 - j) = (finRotate (m + 1)).symm (f 0 - j) + 1 - 1 := by abel
        _ = f 0 - (j + 1) := by rw [e]; abel
  ext i
  simp [key i.val i rfl]

/-! ### The realization -/

/-- Casting commutes with the cyclic rotation. -/
theorem finCongr_finRotate {a b : ℕ} (h : a = b) (i : Fin a) :
    finCongr h (finRotate a i) = finRotate b (finCongr h i) := by
  subst h; rfl

/-- If `L = List.ofFn f`, the entry of `L` at `i` is `f i`. -/
theorem get_of_eq_ofFn {α : Type} {L : List α} {f : Fin n → α} (hL : L = List.ofFn f)
    (i : Fin n) : L.get (finCongr (by rw [hL, List.length_ofFn]) i) = f i := by
  subst hL
  simp

end SymPlGH
