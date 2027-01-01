module

public import SymPlGH.Evaluation.Odd.Record.Shore.ShoreHostActual
public import SymPlGH.Evaluation.Odd.Record.Shore.ShoreUnitSeed

/-!
# The seed of the wire of the left shore is actual (Section 15 and Lemma 15.16)

Section 15 (the seed v : K → W is the opening of the state U w / |U w| of V), Lemma 15.16.

At the matrices `M` of the left shore whose seed is a member at the pin chart of `V` (for instance
`ShoreMatrices.unitSeed`), on the joint old opening of the two shores, the seed of the wire is the opening of the seed
state, an actual map over every actual class with the base memberships (`JointBase.rangeActual_seed`): the seed input of the left shore of the generic chain of a shore
(`leftSideInputs`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed
open scoped Kronecker

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr) (cR1 cRv : ChargedBase S) (fR : FineBase S)
  (O : OuterOpening S.outer) {r : ℕ} {V : Matrix (Fin O.k) (Fin r) ℂ}
  (hV : CornerData O.res.refAlg V) (hp : V * Vᴴ ∈ O.res.refAlg)
  (pDL : CPass O.res V M.DL) (pAR : CPass O.res V M.AR) (pL1 : CPass O.res V M.L1)
  (pLv : CPass O.res V M.Lv) (pAL : CPass O.res V M.AL) (pR1 : CPass O.res V cR1.car)
  (pRv : CPass O.res V cRv.car) (pDR : CPass O.res V fR.car) (positive : 0 < q)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (hw : M.w ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (shores (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (shores (leftWord D period 1))
      (currents (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (currents (leftWord D period 1)) (SymPlGH.Record.Direct.emptyChart q) (wordPinChart (leftWord D period 1)))

open OddSupportPair.ShoreMatrices

section SeedBase

variable {M xfer cR1 cRv fR O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots}
  {act : ActualClass (ReadWords.dagger (jointRead M xfer cR1 cRv fR O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR)
    BimCat.bimMonoidalDagger)}

include hw in
/-- **The seed of the wire is actual** (Section 15): the opening of the seed state. -/
theorem JointBase.rangeActual_seed
    (hb : JointBase M xfer cR1 cRv fR O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots act) :
    RangeActual act (rangeUnit _) (rangeBase _ (.letter (Sum.inl ShoreCharged.V))) (M.shoreSeed O hV hp pL1) := by
  have h := hb.wordHom (u := .empty) (v := .letter (Sum.inl ShoreCharged.V))
    (OuterOpening.hom_unitC_of_literal M.L1 M.w_literal) hw
  have e : M.shoreSeed O hV hp pL1 =
      (unitCarrierIso O.res hV hp (passesCarrier_unitC O.res hV hp)).hom ≫
        carrierHom O.res hV hp (OuterOpening.hom_unitC_of_literal M.L1 M.w_literal)
          (passesCarrier_unitC O.res hV hp) pL1 ≫ 𝟙 _ := by
    rw [Category.comp_id]
    exact seed_eq_unitState O.res hV hp M.L1 pL1 (passesCarrier_unitC O.res hV hp) _ _
  exact RangeActual.ofBase (by rw [e]; exact h)

end SeedBase

include hw in
/-- The seed of the wire is actual at the joint actual class. -/
theorem rangeActual_seed :
    RangeActual (jointAct M xfer cR1 cRv fR O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR C positive conj keep roots finite)
      (rangeUnit _) (rangeBase _ (.letter (Sum.inl ShoreCharged.V))) (M.shoreSeed O hV hp pL1) :=
  (jointBase_jointAct M xfer cR1 cRv fR O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots).rangeActual_seed
    hw

end SymPlGH.Evaluation.Odd.Record
