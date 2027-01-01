module

public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedCode
public import SymPlGH.Evaluation.Odd.Record.OuterCodeLocal
public import SymPlGH.Evaluation.Odd.Record.Notation

/-!
# The unit of the one-slot algebra at the opened empty word

Section 15 (the model `A := O_L ⊗ O_R` with one slot of each sort; the unit of a bundle is composed from the
old unit; the opened carrier `F(X) := K ⊗ X`), Section 13 (the unit of a COPY code at its class chart).

The unit of the one-slot algebra `A = O_L ⊗ O_R`, the all-ones column on the pairs of outer points, is a member at the
opening `O_L ⊗ O_R ⊗ ∅` of the empty word (`openedUnit_mem`): the units of the two outer codes at their class charts
(`outerCode_unit`) side by side, beside the identity of the empty word, read on the cuts of the opened word. The same
holds at every word of charged letters equal to the empty one (`openedUnit_mem_of_eq`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.Evaluation.Odd
  SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces Word
open SymPlGH.Record.Direct (emptyChart unitColumn)
open scoped Kronecker

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  (S : ChargedSupportInputs D period pair)

open scoped Notation.Lp

/-- **The unit of the one-slot algebra is a member at the opened empty word** (for Lemma 15.17): the
all-ones column on the pairs of outer points, from the empty word to `O_L ⊗ O_R ⊗ ∅`, is the tensor product of the
units of the two outer codes at their class charts and of the identity of the empty word. -/
theorem openedUnit_mem (C : FramedCyclicPresentation D period) (positive : 0 < q)
    {X : SupportFinePalette (core D.presentation) pair.rightSupport pair.leftSupport}
    {hl : (Lp).leftOrder ∣ X.palette.leftOrder} {hr : (Lp).rightOrder ∣ X.palette.rightOrder}
    (xfer : FineToLocal D period X hl hr)
    (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
      D.presentation.field.complexEmbedding root = SymPlGH.CopyPartition.balancedCopyScale n) :
    (Matrix.of fun _ _ => (1 : ℂ) : Matrix (openedIdx S ([] : List (Fin (Charged.dLetters period)))) Unit ℂ) ∈
      (Lp).currentCodeMapBank (shores (.empty : Word (Letter Lp))) (shores (openedKeptWord D period []))
        (currents (.empty : Word (Letter Lp))) (currents (openedKeptWord D period [])) (emptyChart q)
        (openedKeptChart S []) := by
  rw [shores_tensor (oneSlotWord D period) (keptPalWord D period []),
    currents_tensor (oneSlotWord D period) (keptPalWord D period []),
    shores_tensor (outerCodeWord D period false) (outerCodeWord D period true),
    currents_tensor (outerCodeWord D period false) (outerCodeWord D period true)]
  have hU := (Lp).currentCodeMapBank_parallel (outerCode_unit xfer S.charts roots false)
    (outerCode_unit xfer S.charts roots true)
  have hW := chargedWordChart_wire C positive ([] : List (Fin (Charged.dLetters period)))
  have hP := (Lp).currentCodeMapBank_parallel hU hW
  refine Set.mem_of_eq_of_mem ?_ ((Lp).currentCodeMapBank_recastCuts
    (u' := shores (.empty : Word (Letter Lp)))
    (v' := Fin.append (Fin.append (shores (outerCodeWord D period false)) (shores (outerCodeWord D period true)))
      (shores (keptPalWord D period [])))
    (p' := currents (.empty : Word (Letter Lp)))
    (q' := Fin.append (Fin.append (currents (outerCodeWord D period false)) (currents (outerCodeWord D period true)))
      (currents (keptPalWord D period [])))
    (A' := emptyChart q) (B' := openedKeptChart S []) hP rfl rfl (funext fun j => j.elim0) rfl
    (funext fun j => j.elim0) rfl
    ((Equiv.prodUnique Unit Unit).symm.trans (Equiv.prodUnique (Unit × Unit) Unit).symm) (Equiv.refl _) ?_ rfl)
  · ext i j
    simp [unitColumn]
  · ext z u
    show (1 : ℂ) * 1 * 1 = 1
    rw [mul_one, mul_one]

end SymPlGH.Evaluation.Odd.Record
