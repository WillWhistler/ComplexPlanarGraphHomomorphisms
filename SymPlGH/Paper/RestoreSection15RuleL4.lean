module

public import SymPlGH.Paper.Section15StepsAssemblyConcrete
public import SymPlGH.Paper.Section15StepsLiftsProjectionRuleShore

/-!
# Section 15.11: the rule (L4) of lifts at the passages of Lemma 15.39

At a place `p_c` of a list of numbers of both kinds, for the passages `bothSidesFP` of the fine classes through the
strings returning to the place (Lemma 15.39), the lifts of the objects of grade zero satisfy the projection rule (L4)
(Lemma 15.43, (15.relrule)): `bothSides_rule_L4`.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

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

variable {N : ℕ} {sort : Fin (N + 1) → Bool} {pc : (shoreFamily M).Tup sort → ℂ} (hpc : IsPlace M sort pc)

include lxfer in
/-- **Rule (L4), the projection rule** (Lemma 15.43, (15.relrule)), at the passages of Lemma 15.39: for every
realisable idempotent `E` of `𝒩 ⊗ T` that commutes with the two actions, `R_{X,T} (1 ⊗ E) = (E ⊗ 1) R_{X,T}`. -/
theorem bothSides_rule_L4
    {X : GradeZeroRange M d sort pc (fun T => bothSidesFP M xfer roots conj keep positive d sort hpc (padded T))}
    (Y : Lifted X) : rule_L4 Y :=
  rule_L4_shore (S := S) (M := M) lxfer xfer roots conj keep positive (d := d) (N := N + 1) (sort := sort)
    (pc := pc) hpc (FP := fun T => bothSidesFP M xfer roots conj keep positive d sort hpc (padded T)) (X := X) Y

end Corner

end SymPlGH.Paper.Section15Steps
