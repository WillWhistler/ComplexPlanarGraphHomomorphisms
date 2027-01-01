module

public import SymPlGH.Evaluation.Odd.Record.Bent.BentC2HostCables
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostCableGradeE
public import SymPlGH.Util.KernelTerms

/-!
# The cut of the lists of codes at every cell from the host comparison of the centre (Section 15)

See Section 15.

* `RNatBentCentreCables`: at every cell, the host comparison (`CellHostCable`) of the code of the centre with its lift
  data;
* `rnatBentHostCables_of_centre`: **the host comparisons of the grade code and of the centre at every cell**, the
  grade code by `gradeHostCable`;
* `rnatBentCopyCutsHL_of_centre`: **the cut of the lists of codes at every cell** (`rnatBentCopyCutsHL_of_hostCables`).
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

/-- **The host comparison of the code of the centre at every cell** (Lemma 15.17). -/
structure RNatBentCentreCables : Prop where
  intro ::
  h :
    ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
    (C : FramedCyclicPresentation D (2 ^ s)), 1 < s → ∀ finite : C.HasFiniteRawType, D.ConjugationRoots →
    ∀ (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
    [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (Y : RNatCell S C finite)
    (Hz : RNatCell.CentreLetterData Y),
    Y.CellHostCable (kapp% (RNatCell.centreSortCode Y) Hz) (kapp% (RNatCell.centreLiftData Y) Hz)

/-- **The host comparisons of the grade code and of the centre at every cell from that of the centre**: the grade
code by `gradeHostCable` (Lemma 15.17). -/
theorem rnatBentHostCables_of_centre (h : RNatBentCentreCables) : RNatBentHostCables :=
  ⟨fun C hs finite roots pair _ _ S Y Hg Hz =>
    ⟨Y.gradeHostCable Hg, h.h C hs finite roots pair S Y Hz⟩⟩

/-- **The cut of the lists of codes at every cell from the host comparison of the centre** (Section 15). -/
theorem rnatBentCopyCutsHL_of_centre (h : RNatBentCentreCables) : RNatBentCopyCutsHL :=
  rnatBentCopyCutsHL_of_hostCables (rnatBentHostCables_of_centre h)

end SymPlGH.Evaluation.Odd.Record
