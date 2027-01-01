module

public import SymPlGH.Evaluation.Odd.Record.Bent.BentC2CrossInputs
public import SymPlGH.Evaluation.Odd.Record.Cell.CellCrossSortsAll
public import SymPlGH.Evaluation.Odd.Record.R.RNatCellCodesJ
public import SymPlGH.Util.KernelRefl
public import SymPlGH.Util.KernelTerms

/-!
# The cut of the lists of codes at every cell from the host comparisons of the grade code and the centre
(Section 15)

See Section 15.

* `RNatBentHostCables`: at every cell, the host comparisons (`CellHostCable`) of the grade code with its lift data and
  of the code of the centre with its lift data;
* `rnatBentCrossInputs_of_hostCables`: **the comparison inputs at every cell** (`crossCompare_sorts`, the comparison
  codes on the cut range by `CutComp`);
* `rnatBentCopyCutsHL_of_hostCables`: **the cut of the lists of codes at every cell** (`rnatBentCopyCutsHL_of_cross`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedVariables false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Evaluation.Odd.Codes
open SymPlGH.Even.Record (pointReaders)
open PlanarCounting.Statement (ExactFieldPresentation)

/-- **The host comparisons of the grade code and of the centre at every cell** (Lemma 15.17). -/
structure RNatBentHostCables : Prop where
  intro ::
  h :
    ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
    (C : FramedCyclicPresentation D (2 ^ s)), 1 < s → ∀ finite : C.HasFiniteRawType, D.ConjugationRoots →
    ∀ (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
    [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (Y : RNatCell S C finite)
    (Hg : RNatCell.CellLetterData Y Y.gradeWordCode Y.gradeLetterPasses) (Hz : RNatCell.CentreLetterData Y),
    Y.CellHostCable (Y.gradeSortCode Hg) (Y.gradeLiftData Hg) ∧
      Y.CellHostCable (kapp% (RNatCell.centreSortCode Y) Hz) (kapp% (RNatCell.centreLiftData Y) Hz)

/-- **The comparison inputs at every cell from the host comparisons** (Section 15). -/
theorem rnatBentCrossInputs_of_hostCables (h : RNatBentHostCables) : RNatBentCrossInputs := by
  refine ⟨?_⟩
  intro q P Rp D s C hs finite roots pair inR inL S Y hper Hg Hz comp kc Dd _ hJ L J Cd k' R' X hmem H HL LR _ _ _ _ _
    _ x
  obtain ⟨Dm, n, hl, hsc, hE, -, hc⟩ := hJ
  have hgz := kapp% (@h.h) q P Rp D s C hs finite roots pair inR inL S Y Hg Hz
  kernel_exact RNatCell.crossCompare_sorts Y Hg Hz comp Dm n hl hsc hE hc hgz.1 hgz.2 _ L x

/-- **The cut of the lists of codes at every cell from the host comparisons** (Section 15). -/
theorem rnatBentCopyCutsHL_of_hostCables (h : RNatBentHostCables) : RNatBentCopyCutsHL :=
  rnatBentCopyCutsHL_of_cross (rnatBentCrossInputs_of_hostCables h)

end SymPlGH.Evaluation.Odd.Record
