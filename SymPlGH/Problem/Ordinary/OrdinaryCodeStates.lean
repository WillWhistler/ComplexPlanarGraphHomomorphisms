module

public import SymPlGH.Problem.Ordinary.OrdinaryRectangularValue
public import SymPlGH.Problem.Native.NativeCodePairInclusions
public import SymPlGH.Core.SplitExpectationCodeAtoms

/-!
# The unit and vacuum of the ordinary common atom code

The equality path supplies the host cup. The vacuum inputs two
isolated vertices to the actual common projection. Both retain the
normalization of the common atom rank in the original physical
two-slot order.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open SymPlGH Matrix
open PlanarHom.MultiGraph
open SymPlGH.TwoSorted (codePairInclusion codePairInclusion_one operatorContour)
open scoped Matrix Classical

variable {C K : Type} [Fintype C] [Field K]

/-- The ordered graph with just its exposed isolated vertices. -/
def isolatedBoundaryGraph (n : ℕ) : PlanarHom.MultiGraph (Fin n ⊕ Empty) Empty :=
  ⟨Empty.elim, Empty.elim⟩

/-- The isolated sites at their literal ordered boundary positions. -/
def isolatedBoundaryDrawing (n : ℕ) : OrderedBoundaryDrawing (isolatedBoundaryGraph n) := by
  let G := isolatedBoundaryGraph n
  let point : Fin n ⊕ Empty → Plane := Sum.elim (fun i => ((i.val : ℝ), 0)) Empty.elim
  let drawing : PlaneDrawing G := {
    point := point
    point_injective := by
      rintro (i|i) (j|j) same
      · apply congrArg Sum.inl
        apply Fin.ext
        have horizontal : (i.val : ℝ) = j.val := congrArg Prod.fst same
        exact_mod_cast horizontal
      · exact j.elim
      · exact i.elim
      · exact i.elim
    curve := Empty.elim
    curve_zero := fun e => e.elim
    curve_one := fun e => e.elim
    interior_injective := fun e => e.elim
    interior_avoids := fun e => e.elim }
  exact {
    drawing := drawing
    boundaryAxis := fun _ => rfl
    boundaryOrder := by
      intro a b h
      change (a.val : ℝ) < (b.val : ℝ)
      exact_mod_cast (show a.val < b.val from h)
    privateVertices := fun v => v.elim
    privateCurves := fun e => e.elim }

/-- The constant boundary tensor is the ordinary graph with just
its numbered isolated boundary vertices. -/
theorem ordinaryBoundaryGraphValue_one (tables : Set (Matrix C C K)) (n : ℕ) :
    (fun _ : Fin n → C => 1) ∈ orderedBoundaryGraphValues tables n := by
  refine ⟨Empty, Empty, inferInstance, inferInstance, isolatedBoundaryGraph n,
    ⟨isolatedBoundaryDrawing n⟩, Empty.elim, fun e => e.elim, ?_⟩
  funext p
  simp [boundaryGraphValue]

private def hostCup (T : Matrix (Fin 1 → C) (Fin 1 → C) K) :
    Matrix (Fin 2 → C) (Fin 0 → C) K :=
  ordinaryRectangularTable (a := 0) (b := 2) (ordinaryRectangularTensor (a := 1) (b := 1) T)

variable [DecidableEq C] {E : Matrix (C × C) (C × C) ℂ} (D : SplitExpectationModel C E)

local notation "Atom" => Fin D.blockCount

/-- The common atom length used by the normalized two-slot chart. -/
def ordinaryCodeAtomLength (a₀ : Atom) : ℂ := Real.sqrt (D.size a₀ : ℝ)

/-- Read the normalized atom columns in ordinary physical slot order. -/
def ordinaryCodeAtomChart (a₀ : Atom) : Matrix (Fin 2 → C) Atom ℂ :=
  Matrix.of fun x a => (ordinaryCodeAtomLength D a₀)⁻¹ * D.codeAtom a (x 0) (x 1)

variable [Nonempty C]

end SymPlGH
