module

public import SymPlGH.Evaluation.Odd.Fine.FineLetter
public import SymPlGH.Evaluation.Odd.Fine.PassingComponent

/-!
# A passing component of the fine reference and the opened strands on it (Section 15)

See Section 15. On a slot resolution of
the fine code family the carriers are the two fine strands. A passing component of the reference for
both strand carriers exists (`FineCodeData.exists_strandComponent`): a nonzero central projection
`z = V Vᴴ` passing both carriers, below which every passing projection is `0` or `z`, with orthonormal
coordinates `V` of its range. The opened fine strands at it are special dagger Frobenius algebras of
the balanced word category over the corner (`FineCodeData.strandFrobeniusAlgebra`), and the
passage of each strand carrier sends `zη ⊗ y` to `y ⊗ zη` (`FineCodeData.strand_seed`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
open SymPlGH.TwoSorted MarkedRectangularOperator
open scoped Kronecker

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)}
  {X : SupportFinePalette H S T}
  {CR : MaskedHadamardClassNumbering H S} {CL : MaskedHadamardClassNumbering Hᵀ T}

namespace FineCodeData

variable (d : FineCodeData X CR CL) {n : ℕ} {sort : Fin (n + 2) → Bool} {k : ℕ}
  (R : d.codeFamily.SlotResolution sort k)

/-- The passages of the two strand carriers. -/
abbrev strandPassages : ∀ p : Bool, Matrix (FineProbeLabel S T p × Fin k) (Fin k × FineProbeLabel S T p) ℂ :=
  fun p => d.codeFamily.compPass (d.strandCarrier p) sort R.ι

/-- **A passing component of the fine reference for both strands.** -/
theorem exists_strandComponent [NeZero k] :
    ∃ (r : ℕ) (V : Matrix (Fin k) (Fin r) ℂ) (_ : CornerData R.refAlg V) (_ : V * Vᴴ ∈ R.refAlg),
      V * Vᴴ ≠ 0 ∧
      PassingProj (d.codeFamily.compMulOf sort R.ι) R.unitCol R.specialDaggerFrobenius
        (d.strandPassages R) (V * Vᴴ) ∧
      (∀ z, PassingProj (d.codeFamily.compMulOf sort R.ι) R.unitCol R.specialDaggerFrobenius
        (d.strandPassages R) z → z * (V * Vᴴ) = V * Vᴴ ∨ z * (V * Vᴴ) = 0) := by
  obtain ⟨z, hz, hz0, hmin⟩ := exists_passingComponent (laws := R.specialDaggerFrobenius)
    (c := d.strandPassages R) (fun p => (R.compPass_unitary' _).1) (fun p => (R.compPass_unitary' _).2)
  obtain ⟨r, V, hV, hVz⟩ := exists_cornerData hz.idem hz.adj hz.central
  refine ⟨r, V, hV, hVz ▸ hz.mem, hVz ▸ hz0, hVz ▸ hz, fun z' hz' => hVz ▸ hmin z' hz'⟩

end FineCodeData

end SymPlGH.Evaluation.Odd.Fine
