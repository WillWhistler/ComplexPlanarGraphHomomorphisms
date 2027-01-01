module

public import SymPlGH.Assembly.CellsJRightInclusion
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJRightRowsDiag
public import SymPlGH.Evaluation.Odd.Record.Cell.CellVacRowsPz
public import SymPlGH.Util.KernelTerms
public import SymPlGH.Assembly.Notation

/-!
# The copied-pin readings of the two inclusions of the centre at every cell (Lemma 15.17)

See Lemma 15.17.

At each fused letter of every cell, the rows of the comparison code at the copied pin contract against the host unit
in the second and in the first position to `V fᴴ` and `V gᴴ` with one `V = I₀ E₀` (the vacuum inclusion and the centre
rows at the copied pin) and the two push-forwards `fᴴ = cellJZCutPushD`, `gᴴ = cellJZCutPushRD`: the unit cuts move
the cut range through the legs onto the vacuum loop of the wire twins, whose copied-pin reading is `I₀ E₀ E₀ᴴ I₀ᴴ`
(`cellPzW_pinRead`), and the position maps read at the copied pin are `R D I₀ (E₀ E₀ᴴ)`
(`RNatCell.jCutPinRows_diag`). This is the input `hrow` of `cellsJRightInclusion_zero`, `cellsJRightInclusion_one`
(`cellsJRightInclusionRows`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedVariables false

namespace SymPlGH.Assembly.OuterJoin

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.Evaluation.Parity
open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator
  SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces
  SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair SymPlGH.Evaluation.Odd.Detectors
  SymPlGH.Evaluation.Odd.Codes SymPlGH.OrderedCoordinateMatrix SymPlGH.Evaluation.Odd.Record
open SymPlGH.Even.Record (pointReaders PassReaderNatural)
open ResolvedChargedData ResolvedChargedData.ExtendedReaders
open scoped Kronecker
open SymPlGH.Evaluation.Odd (OddSupportPair)

set_option quotPrecheck false
open scoped Notation.SCc Notation.DtD Notation.HWc Notation.JDc Notation.MDc_MRc_etc SymPlGH.Notation.KJ Notation.HJn
  Notation.ZC_ηC Notation.PassFN

/-- A product with a matrix is the product with its double conjugate transpose. -/
theorem eq_mul_conjTranspose_conjTranspose {A B C : Type} [Fintype B] {X : Matrix A C ℂ} {V : Matrix A B ℂ}
    {M : Matrix B C ℂ} (h : X = V * M) : X = V * Mᴴᴴ := by
  rw [Matrix.conjTranspose_conjTranspose]
  exact h

/-- **The copied-pin readings of the two inclusions of the centre at every cell** (Lemma 15.17): the
input `hrow` of `cellsJRightInclusion_zero` and `cellsJRightInclusion_one`. -/
theorem cellsJRightInclusionRows :
    ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
      (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType)
        (roots : D.ConjugationRoots)
        (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
          [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite)
          (L : CrossLaws DtD) (a : Fin 2),
        ∃ V : Matrix _ (ZC) ℂ,
          (ComplexRecordData.unitInSecond (ηC))ᴴ * RNatCell.cellRowE cell (DtD (RNatSort.comp a)).emb (HWc a) =
            V * (fC a)ᴴ ∧
          (ComplexRecordData.unitInFirst (ηC))ᴴ * RNatCell.cellRowE cell (DtD (RNatSort.comp a)).emb (HWc a) =
            V * (gC a)ᴴ := by
  intro q P Rp D s C hs finite roots pair _ _ S cell L a
  have hPv : RNatCell.pzRows cell = RNatCell.vacRowIncl cell *
      (RNatCell.centreRowE cell * (RNatCell.centreRowE cell)ᴴ) * (RNatCell.vacRowIncl cell)ᴴ :=
    Matrix.ext fun x x' => RNatCell.cellPzW_pinRead cell x x'
  have e := crossApp% (@RNatCell.jCutPinRows_diag)
    q P Rp D (2 ^ s) (inferInstance : NeZero (2 ^ s)) pair S C finite
    (inferInstance : Nonempty pair.rightSupport) (inferInstance : Nonempty pair.leftSupport) cell (JDc).Dm (JDc).n
    (JDc).h (JDc).hs (HWc a) (JDc).hE ((cellsJWholeDiag C hs finite roots pair S cell).1 a)
    ((cellsJWholeDiag C hs finite roots pair S cell).2.1 a) (cell.jFineCut.endCutPassW cell.jEndScale)
    (cell.jFineCut.cEndCutPass cell.jEndScale) cell.jEndCutPass_reads cell.jFineCut.vacuum_endCutPass_maps hPv
  refine ⟨RNatCell.vacRowIncl cell * RNatCell.centreRowE cell, ?_, ?_⟩
  · kernel_exact eq_mul_conjTranspose_conjTranspose e.1
  · kernel_exact eq_mul_conjTranspose_conjTranspose e.2

end SymPlGH.Assembly.OuterJoin
