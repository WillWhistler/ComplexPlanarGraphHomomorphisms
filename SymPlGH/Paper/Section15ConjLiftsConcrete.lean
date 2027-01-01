module

public import SymPlGH.Paper.Section15ConjLiftsNatural
public import SymPlGH.Paper.Section15ConjPassNatural
public import SymPlGH.Paper.Section15StepsAssemblyConcrete

/-!
# Section 15.11, Lemmas 15.43 and 15.66: the maps with the conjugate passages at the passages of Lemma 15.39

At a place `p_c`, for the passages of Lemma 15.39 (`bothSidesFP`), where the conjugate passages `ū` of Step 1
satisfy (15.passingnat):

* `bothSides_stringNaturalC`, `bothSides_F0MapC_pass_naturalC`: the maps of `FineMapC` and of `F0MapC` commute with
  the passages (15.passingnat);
* `bothSides_rule_L2C`: rule (L2) for the maps of `F0MapC`.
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
  (xfer : FineToLocal D period M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (positive : 0 < q) (d : FineCodeData M.X S.charts.right S.charts.left)

namespace Corner

variable (hR : CapConcatPasses M (shoreKindCharts M) (listR 1)
    (placeOne (shoreFamily M) (listR 1) 0 S.charts.right.referenceClass) (stringPass M 1 0))
  (hC : CapConcatPasses M (shoreKindCharts M) (listL 1) (p1C M) (colCut M))
  {N : ℕ} {sort : Fin (N + 1) → Bool} {pc : (shoreFamily M).Tup sort → ℂ} (hpc : IsPlace M sort pc)

include hR hC in
/-- **A map of `𝔉₁` with the conjugate passages commutes with the passages through every padded string**
(15.passingnat), at the passages of Lemma 15.39 (the conjugate passages `ū` commute with them). -/
theorem bothSides_stringNaturalC
    {L L' : List FineLetter} {g : Matrix (stringWire d L') (stringWire d L) ℂ}
    (hg : FineMapC M d sort pc (fun T => bothSidesFP M xfer roots conj keep positive d sort hpc (padded T)) L L' g) :
    StringNatural M d sort pc (fun T => bothSidesFP M xfer roots conj keep positive d sort hpc (padded T)) L L' g :=
  FineMapC.stringNaturalC (finePasses39_bothSides M xfer roots conj keep positive d hR hC sort hpc)
    (fun i j => stringNatural_passConj_bothSides M xfer roots conj keep positive d sort hpc i j) hg

include hR hC in
/-- **A map of `𝔉₀` with the conjugate passages commutes with the passages through every padded string**
(15.passingnat), at the passages of Lemma 15.39 (the conjugate passages `ū` commute with them). -/
theorem bothSides_F0MapC_pass_naturalC
    {X X' : GradeZeroRange M d sort pc (fun T => bothSidesFP M xfer roots conj keep positive d sort hpc (padded T))}
    (hk : X.KeepsAll) {f : Matrix X'.Xo X.Xo ℂ} (hf : F0MapC X X' f) (T : List Bool) :
    X'.pass T * (f ⊗ₖ (1 : Matrix ((shoreFamily M).Tup sort × strType q (padded T))
        ((shoreFamily M).Tup sort × strType q (padded T)) ℂ)) =
      ((1 : Matrix ((shoreFamily M).Tup sort × strType q (padded T))
        ((shoreFamily M).Tup sort × strType q (padded T)) ℂ) ⊗ₖ f) * X.pass T :=
  F0MapC.pass_naturalC (finePasses39_bothSides M xfer roots conj keep positive d hR hC sort hpc)
    (fun i j => stringNatural_passConj_bothSides M xfer roots conj keep positive d sort hpc i j) hk hf T

include hR hC in
/-- **Rule (L2) with the conjugate passages** (Lemmas 15.43, 15.66) at the passages of Lemma 15.39: every map of
`F0MapC` between two lifted objects of grade zero has exactly one lift, the adjoint of a lift is the lift of the
adjoint, and the lifts commute with the passages through every string of legs. -/
theorem bothSides_rule_L2C
    {X X' : GradeZeroRange M d sort pc (fun T => bothSidesFP M xfer roots conj keep positive d sort hpc (padded T))}
    (Y : Lifted X) (Y' : Lifted X') : rule_L2C Y Y' :=
  rule_L2_shoreC xfer conj keep hpc (finePasses39_bothSides M xfer roots conj keep positive d hR hC sort hpc)
    (fun i j => stringNatural_passConj_bothSides M xfer roots conj keep positive d sort hpc i j)
    Y Y'

end Corner

end SymPlGH.Paper.Section15Steps
