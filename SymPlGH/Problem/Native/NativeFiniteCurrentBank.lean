module

public import SymPlGH.Problem.Native.NativeCarriedCurrentCharts
public import SymPlGH.Problem.Finite.FiniteMarkedCutIdempotents
public import SymPlGH.Problem.NeutralLevelProjector

/-!
# Finiteness of the placed current carriers on a shore

Each admitted current is the range of its normalized orthogonal
projection on one fixed physical cut. Finite raw type bounds those
projections and hence the current ranges.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeUniformCodeModel

open SymPlGH
open scoped Matrix

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {I : Type} [Fintype I] [DecidableEq I] {side : Bool}
  {colour : I ↪ (Fin l ⊕ Fin r)} {embed : P.field.K →+* ℂ}
  (C : NativeUniformCodeModel R side colour embed)

local notation "Atom" => Fin C.split.blockCount
local notation "H" => I × I
local notation "row" => MarkedRectangularOperator.neutralChannelWord side
local notation "pins" => physicalChannelNumbering colour

/-- Projectively actual carried current ranges form a finite set.
The certificate specifies their original placed projections. -/
theorem finite_placedCurrentRanges (root : Atom)
    (finite : (ResidueBoundaryGadget.rays R (operatorContour row row)).Finite) :
    {S : Submodule ℂ (H → ℂ) | ∃ W : Matrix I I ℂ,
      Wᴴ * W = 1 ∧ W * Wᴴ = 1 ∧
      S = LinearMap.range (C.carriedAtomProbeChart W root).mulVecLin ∧
      ∃ G : MarkedRectangularOperator R row row (fun _ => 0) (fun _ => 0),
        ∃ s : ℂ, s ≠ 0 ∧ (G.table.submatrix pins pins).map embed =
          s • (C.carriedAtomProbeChart W root * (C.carriedAtomProbeChart W root)ᴴ)}.Finite := by
  have projections := MarkedRectangularOperator.finite_markedCutIdempotents
    (current := fun _ => 0) pins embed finite
  refine (projections.image (fun A : Matrix H H ℂ => LinearMap.range A.mulVecLin)).subset ?_
  rintro S ⟨W, iso, coiso, read, G, s, live, placed⟩
  let J := C.carriedAtomProbeChart W root
  refine ⟨J * Jᴴ, ⟨?_, G, s, live, placed⟩, ?_⟩
  · change (J * Jᴴ) * (J * Jᴴ) = J * Jᴴ
    have isometry := C.carriedAtomProbeChart_isometry W iso coiso root
    change Jᴴ * J = 1 at isometry
    rw [← Matrix.mul_assoc (J * Jᴴ) J, Matrix.mul_assoc J Jᴴ J, isometry, Matrix.mul_one]
  · exact (complexRowGram_range_eq J).trans read.symm

end SymPlGH.TwoSorted.NativeUniformCodeModel
