module

public import SymPlGH.Problem.Native.NativeReferenceTensorField
public import SymPlGH.Problem.Native.NativeCodeDiagramPlacement
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# The original occupied cut of a code word

The physical projector gives its exact field multiplier through
its trace. The identity on a nonempty code word is the same
original marked diagram when used as an occupied reference cut.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.SupportedNeutralOperator

open Matrix
open scoped Matrix

variable {l r n : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {emb : P.field.K →+* ℂ} {side : Bool} {X : Type} [Fintype X] [DecidableEq X] [Nonempty X]

variable {J : Matrix (Fin n → Fin l ⊕ Fin r) X ℂ}

/-- The trace of the physical identity is the multiplier times
the number of occupied coordinates. -/
def exactNativeProjectorScale (G : SupportedNeutralOperator (R := R) (side := side) emb J J (1 : Matrix X X ℂ)) :
    P.field.K :=
  Matrix.trace G.placed.table / (Fintype.card X : P.field.K)

/-- The recorded complex scale comes from this exact element of
the field of the original palette. -/
theorem exactNativeProjectorScale_read
    (G : SupportedNeutralOperator (R := R) (side := side) emb J J (1 : Matrix X X ℂ))
    (isometric : Jᴴ * J = 1) : emb (exactNativeProjectorScale G) = G.scale := by
  have traceRead := congrArg Matrix.trace G.read
  rw [Matrix.mul_one,Matrix.trace_smul,Matrix.trace_mul_comm, isometric,Matrix.trace_one] at traceRead
  have traceField : Matrix.trace (G.placed.table.map emb) = emb (Matrix.trace G.placed.table) := by
    simp only [Matrix.trace,Matrix.diag_apply,Matrix.map_apply,map_sum]
  rw [traceField,smul_eq_mul] at traceRead
  unfold exactNativeProjectorScale
  rw [map_div₀,map_natCast,traceRead]
  exact mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

/-- The occupied projector is the existing actual marked map.
Its original table and its nonzero field factor specify the cut. -/
def occupiedCut (G : SupportedNeutralOperator (R := R) (side := side) emb J J (1 : Matrix X X ℂ))
    (isometric : Jᴴ * J = 1) : NativePacketCut R emb (fun _ : Fin n => side) 0 X := by
  have scaleRead := exactNativeProjectorScale_read G isometric
  have live : (exactNativeProjectorScale G) ≠ 0 := by
    intro h
    rw [h,map_zero] at scaleRead
    exact G.nonzero scaleRead.symm
  refine ⟨J,isometric,1,G.placed,Units.mk0 (exactNativeProjectorScale G) live,?_⟩
  rw [Units.val_mk0,scaleRead]
  simpa only [Matrix.mul_one] using G.read

end SymPlGH.TwoSorted.SupportedNeutralOperator

namespace SymPlGH.TwoSorted.NativeCodeDiagramPlacement

open SymPlGH

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {emb : P.field.K →+* ℂ} {side : Bool} {X : Type} [Fintype X] [DecidableEq X] [Nonempty X]

variable {width : ℕ} {S : CodeDiagramSeed X} (D : NativeCodeDiagramPlacement R side width emb S)

/-- Use the logical code word in its original fine ordered chart. -/
def occupiedReference (k : ℕ) : NativeReferenceChart R emb where
  width := width * k
  shore := fun _ => side
  currents := 0
  Label := CodeWordIndex X k
  finite := inferInstance
  discrete := inferInstance
  cut := SupportedNeutralOperator.occupiedCut (D.identityWord k) (D.isometric k)

end SymPlGH.TwoSorted.NativeCodeDiagramPlacement
