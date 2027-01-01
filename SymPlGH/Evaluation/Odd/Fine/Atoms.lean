module

public import SymPlGH.Evaluation.Odd.Fine.CodeData
public import SymPlGH.Problem.NativeFine.NativeFineAtomSupport
public import SymPlGH.Problem.NativeFine.NativeFineFlatCode

/-!
# The atoms of the fine codes are flat (Lemma 15.16)

Lemma 15.16, at the maximal codes of a `FineCodeData`.

`SupportFinePalette.vacuumPartition` states these facts for some fine family; here
they are proved for the codes of a given `FineCodeData`, by the same library theorems
(`exists_flatFineAtomSupport`, `fineAtom_copyIdentities`): on each strand a partition of the fine
labels into classes of exactly `s` labels (`s` the number of atoms) such that the vacuum atom is the
class average, every atom has diagonal `1/s`, vanishes off the classes and has modulus `1/s` on
them; hence the exposed identities `μ (P_a ⊗ I) μ* = I/s`, `μ (P_0 ⊗ P_a) μ* = P_a/s` and
`Tr μ (P_a ⊗ P_b) μ* = size/s` (`FineCodeData.flatAtoms`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted MarkedRectangularOperator
open SymPlGH.Core
open SymPlGH.TwoSorted.FieldReaderCycle (controlEmbedding leftColourEmbedding)
open scoped Classical Matrix Kronecker

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)}
  {X : SupportFinePalette H S T}
  {CR : MaskedHadamardClassNumbering H S} {CL : MaskedHadamardClassNumbering Hᵀ T}

namespace FineCodeData

variable (d : FineCodeData X CR CL)

set_option maxHeartbeats 3000000 in
/-- **Lemma 15.16 at the fine codes**: the atoms of the maximal code of each strand are flat
on a partition of the strand into classes of `s` labels, the vacuum atom is the class average, and
the exposed identities of the COPY product hold. -/
theorem flatAtoms (i : Bool) :
    ∃ classes : Setoid (FineProbeLabel S T i), 0 < (d.D i).blockCount ∧
      (∀ x, (matrixAverageClass classes x).card = (d.D i).blockCount) ∧
      (d.D i).codeAtom (d.root i) = (matrixClassAverage classes).map Complex.ofReal ∧
      (∀ a j, (d.D i).codeAtom a j j = ((d.D i).blockCount : ℂ)⁻¹) ∧
      (∀ a j k, ¬ classes.r j k → (d.D i).codeAtom a j k = 0) ∧
      (∀ a j k, classes.r j k → ‖(d.D i).codeAtom a j k‖ = ((d.D i).blockCount : ℝ)⁻¹) ∧
      let μ := (coordinateCopy (C := FineProbeLabel S T i))ᴴ
      (∀ a, μ * ((d.D i).codeAtom a ⊗ₖ (1 : Matrix (FineProbeLabel S T i) (FineProbeLabel S T i) ℂ)) * μᴴ =
        ((d.D i).blockCount : ℂ)⁻¹ • (1 : Matrix (FineProbeLabel S T i) (FineProbeLabel S T i) ℂ)) ∧
      (∀ a, μ * ((d.D i).codeAtom (d.root i) ⊗ₖ (d.D i).codeAtom a) * μᴴ =
        ((d.D i).blockCount : ℂ)⁻¹ • (d.D i).codeAtom a) ∧
      ∀ a b, (μ * ((d.D i).codeAtom a ⊗ₖ (d.D i).codeAtom b) * μᴴ).trace =
        ((d.D i).blockCount : ℂ)⁻¹ * ((d.D i).size (d.root i) : ℂ) := by
  have schur := d.F.paid_fineCodeSchur i (d.native i) (d.D i) (d.one i) X.mirror X.conj X.keep X.edge
    X.left X.right
  have vacuum := d.vacuum i
  have line₀ : (d.D i).codeAtom (d.root i) *ᵥ (1 : FineProbeLabel S T i → ℂ) = 1 :=
    (d.line i (d.root i)).trans (ite_eq_left rfl)
  have uniform : ∀ a, (d.D i).size a = (d.D i).size (d.root i) := fun a => d.sizes i a (d.root i)
  cases i
  · have side : d.F.shore false = false := congrFun d.shore false
    rw [side, d.chartL] at vacuum schur
    obtain ⟨classes, pos, size, average, diagonal, off, modulus⟩ :=
      PlacedFineClassProjection.exists_flatFineAtomSupport CR (leftColourEmbedding q q) (d.D false)
        (d.root false) line₀ (d.one false) uniform vacuum schur (X.finite _)
    exact ⟨classes, pos, size, average, diagonal, off, modulus,
      PlacedFineClassProjection.fineAtom_copyIdentities (d.D false) (d.root false) (d.one false) uniform
        classes size average diagonal off⟩
  · have side : d.F.shore true = true := congrFun d.shore true
    rw [side, d.chartR] at vacuum schur
    obtain ⟨classes, pos, size, average, diagonal, off, modulus⟩ :=
      PlacedFineClassProjection.exists_flatFineAtomSupport CL (controlEmbedding q q) (d.D true)
        (d.root true) line₀ (d.one true) uniform vacuum schur (X.finite _)
    exact ⟨classes, pos, size, average, diagonal, off, modulus,
      PlacedFineClassProjection.fineAtom_copyIdentities (d.D true) (d.root true) (d.one true) uniform
        classes size average diagonal off⟩

end FineCodeData

end SymPlGH.Evaluation.Odd.Fine
