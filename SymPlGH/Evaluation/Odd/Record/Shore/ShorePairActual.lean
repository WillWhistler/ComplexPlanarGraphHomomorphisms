module

public import SymPlGH.Evaluation.Odd.Record.Shore.ShoreMirrorInputs
public import SymPlGH.Evaluation.Odd.Structure.ShorePairAt

/-!
# The one-shore chains at the support pair over the joint opening (Section 44)

Section 15 (a supported actual map is the restriction of an actual map to the ranges of actual
orthogonal projections at its two ends; one wire `W`, with the same seed and duality at both shores),
Lemma 15.16.

At the inputs of Lemma 15.16 of the support pair (`ShoreMatrices.pairPre`: the packages of the left shore on
`W = F(V_(L,1))` at the right position of a slot `i` and of the mirror shore on `W' = F(V_(R,-1))` at the left position
of a slot `i'`, read on `W` along the source identification `u = q^(-1/2) F(H)`), over the actual class `pairAct` of the
joint opening of the two shores:

* `pairRangeM`: the letters of the support pair as range letters, from the inputs of the two shores
  (`leftSideInputs`, `rightSideInputs`) through the generic chain of a shore (`ShoreSideInputs`);
* `pairLeftActual`, `pairRightActual`: **the inputs of the two shores are supported actual maps**
  (`ReadWords.ShoreActual`); at the mirror shore the splitting of the wire is read along `u^*`, actual as the opening
  of the adjoint of the scaled source (`rangeActual_srcAdj`; for every class with the base memberships,
  `JointBase.rangeActual_srcAdj`);
* `exists_chainData_shores`: **the one-shore chains at the support pair** in the word category of its letters, with the
  full support of the wires (`ShoreMatrices.exists_chainData_pair`), given the seed of the wire as a member at the pin
  chart of `V`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed
open SymPlGH.TwoSorted.MarkedRectangularOperator (orderedProductChart)
open scoped Kronecker

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (O : OuterOpening S.outer) {r : ℕ} {V : Matrix (Fin O.k) (Fin r) ℂ}
  (hV : CornerData O.res.refAlg V) (hp : V * Vᴴ ∈ O.res.refAlg)
  (pDL : CPass O.res V M.DL) (pAR : CPass O.res V M.AR) (pL1 : CPass O.res V M.L1)
  (pLv : CPass O.res V M.Lv) (pAL : CPass O.res V M.AL) (pR1 : CPass O.res V M.R1)
  (pRv : CPass O.res V M.Rv) (pDR : CPass O.res V M.DR) (positive : 0 < q)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)

section SrcBase

variable {M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots}
  {act : ActualClass (ReadWords.dagger (jointRead M xfer (mirrorR1 M) (mirrorRv M) (rightFine M xfer) O hV hp pDL pAR
    pL1 pLv pAL pR1 pRv pDR) BimCat.bimMonoidalDagger)}

/-- **The adjoint of the source identification is actual** for a class with the base memberships (Lemma 15.16):
`u^* = q^(-1/2) F(H)^*` from `F(V)` to `F(V_(R,-1))`, the opening of the adjoint of the scaled source. -/
theorem JointBase.rangeActual_srcAdj
    (hb : JointBase M xfer (mirrorR1 M) (mirrorRv M) (rightFine M xfer) O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR
      positive conj keep roots act) :
    RangeActual act
      (rangeBase _ (.letter (Sum.inl ShoreCharged.V))) (rangeBase _ (.letter (Sum.inl ShoreCharged.R1)))
      ((BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)).adjoint (M.srcWire O hV hp pR1 pL1)) := by
  obtain ⟨t, ht, rt⟩ := exists_root_sqrt roots (n := q) le_rfl positive
  have hs := currentCodeMapBank_read_smul (inv_ne_zero ht) (mirrorSource_mem D period)
  have hm := local_adjoint C conj keep hs
  have e : D.presentation.field.complexEmbedding t⁻¹ • core D.presentation =
      hadamardClassScale (Fin q) • core D.presentation := by
    rw [map_inv₀, rt]
    unfold hadamardClassScale
    rw [Fintype.card_fin, Complex.ofReal_inv]
  rw [e] at hm
  have h := hb.wordHom (u := .letter (Sum.inl ShoreCharged.V)) (v := .letter (Sum.inl ShoreCharged.R1))
    (M.srcR1_hom.smul (hadamardClassScale (Fin q))).adjoint hm
  refine RangeActual.ofBase (baseHom_mem_of_eq _ ?_ h)
  show (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)).adjoint
      (carrierHom O.res hV hp (M.srcR1_hom.smul (hadamardClassScale (Fin q))) pR1 pL1) =
    𝟙 _ ≫ carrierHom O.res hV hp (M.srcR1_hom.smul (hadamardClassScale (Fin q))).adjoint pL1 pR1 ≫ 𝟙 _
  rw [adj_carrierHom, Category.id_comp, Category.comp_id]

end SrcBase

/-- **The adjoint of the source identification is actual** (Lemma 15.16): `u^* = q^(-1/2) F(H)^*` from `F(V)` to
`F(V_(R,-1))`, the opening of the adjoint of the scaled source. -/
theorem rangeActual_srcAdj :
    RangeActual (pairAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots C finite)
      (rangeBase _ (.letter (Sum.inl ShoreCharged.V))) (rangeBase _ (.letter (Sum.inl ShoreCharged.R1)))
      ((BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)).adjoint (M.srcWire O hV hp pR1 pL1)) :=
  (jointBase_jointAct M xfer (mirrorR1 M) (mirrorRv M) (rightFine M xfer) O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR
    positive conj keep roots).rangeActual_srcAdj

variable (hw : M.w ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (shores (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (shores (leftWord D period 1))
      (currents (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (currents (leftWord D period 1)) (SymPlGH.Record.Direct.emptyChart q) (wordPinChart (leftWord D period 1)))
  (i i' : Fin (O.n + 2)) (hi : O.sort i = true) (hi' : O.sort i' = false)

/-- **The inputs of Lemma 15.16 at the support pair** with the left shore at the slot `i` and the mirror shore at the
slot `i'` (`ShoreMatrices.pairPre`). -/
abbrev pairPreM : ReadWords.SupportPairPre (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)) BimCat.allMaps :=
  M.pairPre O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv i i' hi hi'

/-- **The letters of the support pair as range letters** (Section 15): those of the left shore and of the mirror shore
from the inputs of the two shores. -/
def pairRangeM : ∀ a, ReadWords.RangeLetterData
      (pairAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots C finite)
      (ReadWords.r195Read (pairPreM M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR i i' hi hi') a)
  | .W => (leftSideInputs M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw i hi).rW
  | .Wd => (leftSideInputs M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw i hi).rangeWd
  | .M false =>
    (leftSideInputs M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw i hi).rangeM
  | .Md false =>
    (leftSideInputs M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw i hi).rangeMd
  | .D false =>
    (leftSideInputs M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw i hi).rangeD
  | .P false =>
    (leftSideInputs M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw i hi).rangeP
  | .N false => (leftSideInputs M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw i hi).rN
  | .M true =>
    (rightSideInputs M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw i' hi').rangeM
  | .Md true =>
    (rightSideInputs M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw i' hi').rangeMd
  | .D true =>
    (rightSideInputs M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw i' hi').rangeD
  | .P true =>
    (rightSideInputs M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw i' hi').rangeP
  | .N true => (rightSideInputs M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw i' hi').rN

/-- **The inputs of the left shore are supported actual maps** (Section 15 and Lemma 15.16). -/
theorem pairLeftActual :
    ReadWords.ShoreActual (pairPreM M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR i i' hi hi') false (ReadWords.r195Act _ (pairAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots C finite) (pairRangeM M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw i i' hi hi')) where
  c := mem_rangeLetterAct_of_transport _ (leftSideInputs M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw i hi).hostCorner
  ev := mem_rangeLetterAct_of_transport _ (leftSideInputs M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw i hi).endEv
  ι := mem_rangeLetterAct_of_transport _ (leftSideInputs M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw i hi).probeι
  Dmul := mem_rangeLetterAct_of_transport _ (leftSideInputs M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw i hi).Dmul
  Dunit := mem_rangeLetterAct_of_transport _ (leftSideInputs M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw i hi).Dunit
  v := mem_rangeLetterAct_of_transport _ (leftSideInputs M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw i hi).cutSeed
  r := mem_rangeLetterAct_of_transport _ (leftSideInputs M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw i hi).cutAct
  φ := mem_rangeLetterAct_of_transport _ (leftSideInputs M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw i hi).phi
  Nunit := mem_rangeLetterAct_of_transport _ (leftSideInputs M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw i hi).Nunit
  W := mem_rangeLetterAct_of_transport _ (leftSideInputs M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw i hi).wireSplit

/-- **The inputs of the mirror shore are supported actual maps** (Section 15 and Lemma 15.16): its splitting of
the wire read along the source identification `u^*`. -/
theorem pairRightActual :
    ReadWords.ShoreActual (pairPreM M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR i i' hi hi') true (ReadWords.r195Act _ (pairAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots C finite) (pairRangeM M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw i i' hi hi')) where
  c := mem_rangeLetterAct_of_transport _ (rightSideInputs M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw i' hi').hostCorner
  ev := mem_rangeLetterAct_of_transport _ (rightSideInputs M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw i' hi').endEv
  ι := mem_rangeLetterAct_of_transport _ (rightSideInputs M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw i' hi').probeι
  Dmul := mem_rangeLetterAct_of_transport _ (rightSideInputs M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw i' hi').Dmul
  Dunit := mem_rangeLetterAct_of_transport _ (rightSideInputs M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw i' hi').Dunit
  v := mem_rangeLetterAct_of_transport _ (rightSideInputs M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw i' hi').cutSeed
  r := mem_rangeLetterAct_of_transport _ (rightSideInputs M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw i' hi').cutAct
  φ := mem_rangeLetterAct_of_transport _ (rightSideInputs M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw i' hi').phi
  Nunit := mem_rangeLetterAct_of_transport _ (rightSideInputs M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw i' hi').Nunit
  W := mem_rangeLetterAct_of_transport _
    ((rangeActual_srcAdj M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots).comp
      (rightSideInputs M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw i' hi').wireSplit)

end SymPlGH.Evaluation.Odd.Record
