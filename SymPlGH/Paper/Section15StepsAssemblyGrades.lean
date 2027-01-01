module

public import SymPlGH.Paper.Section15StepsAssemblyConcreteRealisations
public import SymPlGH.Paper.Section15StepsLiftsProjectionRuleShore

/-!
# Section 15.11: Lemma 15.16(d) and clause (LI) at the passages of Lemma 15.39

At every place `p_c` of a list of numbers of both kinds, with the passages `bothSidesFP` of the fine classes of both
sides through the strings returning to the place (Lemma 15.39):

* `lemma15_12d_lists`: **Lemma 15.16(d) with the lists adjoined**: the passage `R_{X,T}` of the lift of an object of
  grade zero through a string of legs commutes with every realisable idempotent of the string that commutes with the
  two actions of the list algebra (the rule (L4) of Lemma 15.43);
* `lifts_LI_bothSides`: **clause (LI)** for the objects of grade zero (Lemma 15.43): every object of grade zero has a
  lift at the place, and every lift has the rules (L1), (L2) and (L4).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (lxfer : LocalToFine D period M.X hl hr) (xfer : FineToLocal D period M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (positive : 0 < q) (d : FineCodeData M.X S.charts.right S.charts.left)

namespace Corner

include lxfer in
/-- **Lemma 15.16(d) with the lists adjoined**, at the passages of Lemma 15.39: at every place `p_c`, the passage
`R_{X,T}` of the lift of every object of grade zero through every string `T` of legs commutes with every realisable
idempotent `E` of `𝒩 ⊗ T` that commutes with the two actions of the list algebra `𝒩`:
`R_{X,T} (1 ⊗ E) = (E ⊗ 1) R_{X,T}` (the rule (L4), (15.relrule)). -/
theorem lemma15_12d_lists {N : ℕ} (sort : Fin (N + 1) → Bool) :
    ∀ (pc : (shoreFamily M).Tup sort → ℂ) (hpc : IsPlace M sort pc)
      (X : GradeZeroRange M d sort pc (fun T => bothSidesFP M xfer roots conj keep positive d sort hpc (padded T)))
      (Y : Lifted X), rule_L4 Y :=
  fun _ hpc _ Y => rule_L4_shore lxfer xfer roots conj keep positive hpc Y

include lxfer in
/-- **Clause (LI) for the objects of grade zero** (Lemma 15.43), at the passages of Lemma 15.39: at every place
`p_c`, every object of grade zero has a lift with its passages through every string of legs; the passages of every
lift through a concatenation are made letter by letter (L1); every map of `𝔉₀` between two lifted objects has
exactly one lift, commuting with the passages (L2); and the passages commute with the realisable idempotents that
commute with the two actions (L4). -/
theorem lifts_LI_bothSides
    (hR : CapConcatPasses M (shoreKindCharts M) (listR 1)
      (placeOne (shoreFamily M) (listR 1) 0 S.charts.right.referenceClass) (stringPass M 1 0))
    (hC : CapConcatPasses M (shoreKindCharts M) (listL 1) (p1C M) (colCut M))
    {N : ℕ} (sort : Fin (N + 1) → Bool) :
    ∀ (pc : (shoreFamily M).Tup sort → ℂ) (hpc : IsPlace M sort pc),
      (∀ X : GradeZeroRange M d sort pc
          (fun T => bothSidesFP M xfer roots conj keep positive d sort hpc (padded T)), Nonempty (Lifted X)) ∧
      ∀ (X X' : GradeZeroRange M d sort pc
          (fun T => bothSidesFP M xfer roots conj keep positive d sort hpc (padded T)))
        (Y : Lifted X) (Y' : Lifted X'), rule_L1 Y ∧ rule_L2 Y Y' ∧ rule_L4 Y :=
  fun _ hpc =>
    ⟨(bothSides_lifts_exist M xfer roots conj keep positive d hR hC hpc).1, fun _ _ Y Y' =>
      ⟨bothSides_rule_L1 M xfer roots conj keep positive d hR hC hpc Y,
        bothSides_rule_L2 M xfer roots conj keep positive d hR hC hpc Y Y',
        rule_L4_shore lxfer xfer roots conj keep positive hpc Y⟩⟩

end Corner

end SymPlGH.Paper.Section15Steps
