module

public import SymPlGH.Problem.ProjectionSchurClasses
public import SymPlGH.Problem.Native.NativeCodePhysicalSchur

/-!
# All common atoms on the original support classes

The same native binary used for the squared entry read
supplies the width, diagonal and support of every atom.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH SymPlGH.Core SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Matrix Classical

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] {side : Bool}
  {colour : I ↪ (Fin l ⊕ Fin r)} {embed : P.field.K →+* ℂ}

local notation "host" => neutralChannelWord side

/-- A split expectation's atoms are flat on the classes of its
uniform atom, as read by one original native binary. -/
theorem flatSplitCodeAtoms_of_uniformClassAverage
    {T : Matrix (I × I) (I × I) ℂ}
    (member : T ∈ NativeAnchoredChannel.expectationFamily R host (physicalChannelNumbering colour) embed)
    (D : SplitExpectationModel I T)
    (one : ∀ a, D.multiplicity a = 1) (uniformSize : ∀ a b, D.size a = D.size b)
    (a₀ : Fin D.blockCount) (classes : Setoid I) (size : ℕ) (positive : 0 < size)
    (sizes : ∀ i, (matrixAverageClass classes i).card = size)
    (uniform : D.codeAtom a₀ = (matrixClassAverage classes).map Complex.ofReal)
    (finite : (ResidueBoundaryGadget.rays R host).Finite) :
    D.blockCount = size ∧
      (∀ a i, D.codeAtom a i i = (size : ℂ)⁻¹) ∧
      (∀ a i j, ¬ classes.r i j → D.codeAtom a i j = 0) ∧
      (∀ a i j, classes.r i j → ‖D.codeAtom a i j‖ = (size : ℝ)⁻¹) := by
  let A := D.codeAtom
  let Atom := Fin D.blockCount
  have traceEq (a : Atom) : (A a).trace = (A a₀).trace := by
    rw [D.codeAtom_trace,D.codeAtom_trace,one,one,
      uniformSize a a₀]
  obtain ⟨G,s,live,read⟩ := exists_nativeSplitPhysicalSchur member D one
  have flat (i j k m : I) (first : projectionSchurRead A i j ≠ 0)
      (second : projectionSchurRead A k m ≠ 0) :
      projectionSchurRead A i j = projectionSchurRead A k m := by
    let coeff (p : I × I) : ℂ := (projectionSchurRead A p.1 p.2 : ℝ)
    have nonnegative (x y : I) : 0 ≤ projectionSchurRead A x y :=
      Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    have h := G.norm_eq_of_finite_binary_read finite embed (physicalChannelNumbering colour) coeff s live
      (fun p => read p.1 p.2) (i := (i,j)) (j := (k,m)) (Complex.ofReal_ne_zero.mpr first)
      (Complex.ofReal_ne_zero.mpr second)
    simpa only [coeff,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (nonnegative i j),
      abs_of_nonneg (nonnegative k m)] using h
  simpa only [Fintype.card_fin] using
    flat_projection_atoms_of_physicalSchur A D.codeAtom_hermitian
      (fun a => (D.codeAtom_mul a a).trans (ite_eq_left rfl)) D.codeAtom_sum
      a₀ traceEq classes size positive sizes uniform flat

namespace NativeUniformCodeModel

/-- The common code's atoms are flat on its original support classes. -/
theorem flatCodeAtoms_of_uniformClassAverage (C : NativeUniformCodeModel R side colour embed)
    (a₀ : Fin C.split.blockCount) (classes : Setoid I) (size : ℕ) (positive : 0 < size)
    (sizes : ∀ i, (matrixAverageClass classes i).card = size)
    (uniform : C.split.codeAtom a₀ = (matrixClassAverage classes).map Complex.ofReal)
    (finite : (ResidueBoundaryGadget.rays R host).Finite) :
    C.split.blockCount = size ∧
      (∀ a i, C.split.codeAtom a i i = (size : ℂ)⁻¹) ∧
      (∀ a i j, ¬ classes.r i j → C.split.codeAtom a i j = 0) ∧
      (∀ a i j, classes.r i j → ‖C.split.codeAtom a i j‖ = (size : ℝ)⁻¹) :=
  flatSplitCodeAtoms_of_uniformClassAverage C.member C.split C.oneMultiplicity C.uniformSize
    a₀ classes size positive sizes uniform finite

end NativeUniformCodeModel
end SymPlGH.TwoSorted
