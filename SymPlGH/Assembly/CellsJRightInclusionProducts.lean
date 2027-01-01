module

public import SymPlGH.Assembly.CellsJCentrePassG
public import SymPlGH.Evaluation.Odd.Record.Cell.CellJZCutPushRDiag
public import SymPlGH.Evaluation.Odd.Record.CellPin.CellPinLegForm
public import SymPlGH.Evaluation.Odd.Record.Cell.CellLegsMidSliceZero
public import SymPlGH.Evaluation.Odd.Record.Cell.CellJZCutProducts
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJCutProductAt
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJUnitCutAt
public import SymPlGH.Evaluation.Odd.Record.Cell.CellSortsLeftDiagMul
public import SymPlGH.Util.KernelRefl
public import SymPlGH.Util.KernelParts
public import SymPlGH.Util.KernelTerms
public import SymPlGH.Assembly.Notation

/-!
# The common product of the two inclusions of the centre at every cell (Lemma 15.17)

Section 15 (the two position maps at the end cut carry the product), Lemma 15.17.

At each fused letter `a` of a cell the two inclusions of the centre `f = (cellJZCutPushD)ᴴ`, `g = (cellJZCutPushRD)ᴴ`
on the sub-code of the whole bundle take the product of the comparison code to one product of the centre, and the
host product followed by `ι^* Z` moves `f` to `g` (`cellsJRightInclusionProducts`): the end cut through the passage of
the vacuum gives the two unit cuts (`jCutCode_firstUnitLeg`, `jCutCode_secondUnitLeg`) and the two centre products
(`jCutMulRaw_firstLeg`, `jCutMulRaw_secondLeg`), hence `cellJZCutPushD_mul`, `cellJZCutPushRD_mul` and
`cellJZCutPushD_transfer` on the whole range, and the product of the comparison code on its sub-code
(`sortsLeftD_comp_mul_of`).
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

/-- **The two inclusions of the centre take one common product, and the retraction moves the first to the second**
(Lemma 15.17): the input `hprod` of `cellsJRightInclusion_zero` and
`cellsJRightInclusion_one`. -/
theorem cellsJRightInclusionProducts : ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P}
    {D : FramedProductData P Rp} {s : ℕ}
      (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType)
        (roots : D.ConjugationRoots)
        (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
          [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite)
          (L : CrossLaws DtD) (a : Fin 2),
        ∃ (n : Matrix (ZC) ((ZC) × (ZC)) ℂ) (T₀ : Matrix (HJn a) (HJn a) ℂ),
          HMul.hMul (α := Matrix (HJn a) (HJn a) ℂ) (β := Matrix (HJn a) (ZC) ℂ) T₀ (fC a) = gC a ∧
            HMul.hMul (α := Matrix (HJn a) (HJn a × HJn a) ℂ) (β := Matrix (HJn a × HJn a) ((ZC) × (ZC)) ℂ)
              (KJ a).m (fC a ⊗ₖ fC a) =
              HMul.hMul (α := Matrix (HJn a) (ZC) ℂ) (β := Matrix (ZC) ((ZC) × (ZC)) ℂ) (fC a) n ∧
            HMul.hMul (α := Matrix (HJn a) (HJn a × HJn a) ℂ) (β := Matrix (HJn a × HJn a) ((ZC) × (ZC)) ℂ)
              (KJ a).m (gC a ⊗ₖ gC a) =
              HMul.hMul (α := Matrix (HJn a) (ZC) ℂ) (β := Matrix (ZC) ((ZC) × (ZC)) ℂ) (gC a) n := by
  intro q P Rp D s C hs finite roots pair _ _ S cell L a
  have hr : CellEndCutReadsOf cell.M cell.xfer cell.O (corner_one cell.O.res) (one_mem_refAlg' cell.O.res)
      (cpass_whole cell.O.res cell.M.DL) (cpass_whole cell.O.res cell.M.AR) (cpass_whole cell.O.res cell.M.L1)
      (cpass_whole cell.O.res cell.M.Lv) (cpass_whole cell.O.res cell.M.AL) (cpass_whole cell.O.res cell.M.R1)
      (cpass_whole cell.O.res cell.M.Rv) (cpass_whole cell.O.res cell.M.DR) cell.positive cell.conj cell.keep
      cell.roots cell.d cell.lastSlotL cell.lastSlotL_spec cell.lastSlotR cell.lastSlotR_spec cell.hw cell.jFineCut
      (JDc).Dm (cell.jFineCut.endCutPassW cell.jEndScale) (cell.jFineCut.cEndCutPass cell.jEndScale) := by
    kernel_exact cell.jEndCutPass_reads
  have hm := cell.jFineCut.vacuum_endCutPass_maps
  have hu₁ := RNatCell.jCutCode_firstUnitLeg cell (JDc).Dm (JDc).n (JDc).h hr hm
  have hu₂ := RNatCell.jCutCode_secondUnitLeg cell (JDc).Dm (JDc).n (JDc).h hr hm
  have hp₁ := RNatCell.jCutMulRaw_firstLeg cell (JDc).Dm hr hm
  have hp₂ := RNatCell.jCutMulRaw_secondLeg cell (JDc).Dm hr hm
  have hk : (cellsJWholeDiag C hs finite roots pair S cell).1 a =
      (RNatCell.jCutWordCode cell (JDc).Dm (JDc).n (JDc).h (JDc).hs).code.P.rank := by
    kernel_refl
  have mf := crossApp% (@RNatCell.cellJZCutPushD_mul)
      q P Rp D (2 ^ s) (inferInstance : NeZero (2 ^ s)) pair S C finite
      (inferInstance : Nonempty pair.rightSupport) (inferInstance : Nonempty pair.leftSupport) cell (JDc).Dm (JDc).n
      (JDc).h (JDc).hs (JDc).hE ((cellsJWholeDiag C hs finite roots pair S cell).1 a)
      ((cellsJWholeDiag C hs finite roots pair S cell).2.1 a) hk hu₁ hp₁
  have mg := crossApp% (@RNatCell.cellJZCutPushRD_mul)
      q P Rp D (2 ^ s) (inferInstance : NeZero (2 ^ s)) pair S C finite
      (inferInstance : Nonempty pair.rightSupport) (inferInstance : Nonempty pair.leftSupport) cell (JDc).Dm (JDc).n
      (JDc).h (JDc).hs (JDc).hE ((cellsJWholeDiag C hs finite roots pair S cell).1 a)
      ((cellsJWholeDiag C hs finite roots pair S cell).2.1 a) hk hu₂ hp₂
  have hT := crossApp% (@RNatCell.cellJZCutPushD_transfer)
      q P Rp D (2 ^ s) (inferInstance : NeZero (2 ^ s)) pair S C finite
      (inferInstance : Nonempty pair.rightSupport) (inferInstance : Nonempty pair.leftSupport) cell (JDc).Dm (JDc).n
      (JDc).h (JDc).hs (JDc).hE ((cellsJWholeDiag C hs finite roots pair S cell).1 a)
      ((cellsJWholeDiag C hs finite roots pair S cell).2.1 a) hk hu₁
  have mf' := crossApp% (@RNatCell.sortsLeftD_comp_mul_of) q P Rp D (2 ^ s) (inferInstance : NeZero (2 ^ s)) pair S C
      finite (inferInstance : Nonempty pair.rightSupport) (inferInstance : Nonempty pair.leftSupport) cell
      (two_lt_two_pow hs) SCc (cellsJWholeDiag C hs finite roots pair S cell).1
      (cellsJWholeDiag C hs finite roots pair S cell).2.1 L a (ZC) (inferInstance : Fintype (ZC)) (fC a)
      (crossApp% (@RNatCell.jzCutCentreMul)
        q P Rp D (2 ^ s) (inferInstance : NeZero (2 ^ s)) pair S C finite
      (inferInstance : Nonempty pair.rightSupport) (inferInstance : Nonempty pair.leftSupport) cell (JDc).Dm (JDc).n
      (JDc).h (JDc).hs (JDc).hE ((cellsJWholeDiag C hs finite roots pair S cell).1 a)
        ((cellsJWholeDiag C hs finite roots pair S cell).2.1 a)) mf
  have mg' := crossApp% (@RNatCell.sortsLeftD_comp_mul_of) q P Rp D (2 ^ s) (inferInstance : NeZero (2 ^ s)) pair S C
      finite (inferInstance : Nonempty pair.rightSupport) (inferInstance : Nonempty pair.leftSupport) cell
      (two_lt_two_pow hs) SCc (cellsJWholeDiag C hs finite roots pair S cell).1
      (cellsJWholeDiag C hs finite roots pair S cell).2.1 L a (ZC) (inferInstance : Fintype (ZC)) (gC a)
      (crossApp% (@RNatCell.jzCutCentreMul)
        q P Rp D (2 ^ s) (inferInstance : NeZero (2 ^ s)) pair S C finite
      (inferInstance : Nonempty pair.rightSupport) (inferInstance : Nonempty pair.leftSupport) cell (JDc).Dm (JDc).n
      (JDc).h (JDc).hs (JDc).hE ((cellsJWholeDiag C hs finite roots pair S cell).1 a)
        ((cellsJWholeDiag C hs finite roots pair S cell).2.1 a)) mg
  exact kex% (crossApp% (@RNatCell.jzCutCentreMul)
        q P Rp D (2 ^ s) (inferInstance : NeZero (2 ^ s)) pair S C finite
      (inferInstance : Nonempty pair.rightSupport) (inferInstance : Nonempty pair.leftSupport) cell (JDc).Dm (JDc).n
      (JDc).h (JDc).hs (JDc).hE ((cellsJWholeDiag C hs finite roots pair S cell).1 a)
        ((cellsJWholeDiag C hs finite roots pair S cell).2.1 a))
    (typed% (Matrix (HJn a) (HJn a) ℂ) (crossApp% (@RNatCell.jzCutTransfer)
        q P Rp D (2 ^ s) (inferInstance : NeZero (2 ^ s)) pair S C finite
      (inferInstance : Nonempty pair.rightSupport) (inferInstance : Nonempty pair.leftSupport) cell (JDc).Dm (JDc).n
      (JDc).h (JDc).hs (JDc).hE ((cellsJWholeDiag C hs finite roots pair S cell).1 a)
        ((cellsJWholeDiag C hs finite roots pair S cell).2.1 a))) hT mf' mg'

end SymPlGH.Assembly.OuterJoin
