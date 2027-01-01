module

public import SymPlGH.Evaluation.Odd.Record.Shore.ShorePairActual
public import SymPlGH.Evaluation.Odd.Structure.ShorePairFam
public import SymPlGH.Evaluation.Odd.Detectors.ProjLetters

/-!
# The chains of all the shores of the support pair over the joint opening (Section 44)

Section 44 (for every old position, on each shore, the full chain of Lemma 15.16 at that
position is fixed), Section 15 (a supported actual map is the restriction of an actual map to the ranges of
actual orthogonal projections at its two ends; one wire `W`, with the same seed and duality at both shores),
Lemma 15.16.

At the inputs of Lemma 15.16 at every cell (`ShoreMatrices.pairFam`: a left shore at the right position of every slot of
sort `true`, a mirror shore at the left position of every slot of sort `false`), over the actual class `pairAct` of
the joint opening of the two shores:

* `famRangeM`: **the letters of all the shores as range letters**: the wire and its genuine dual as for one pair, and
  the letters of each shore from the inputs of the shore at its slot (`leftSideInputs`, `rightSideInputs`);
* `famLeftActual`, `famRightActual`, `fam_shore_actual`: **the inputs of every shore are supported actual maps**
  (`ReadWords.Shores.ShoreActual`);
* `famCup_actual`, `famCap_actual`, `famSeed_actual`, `famZL_actual`, `famZR_actual`, `famAct_finite`: the wire, the
  positions and the whole finite type of the supported actual maps;
* `famCellInputs`, `famCell_fullSupport`: **the chains of all the shores on the chain datum of a cell**, with the full
  support of the wires (Section 44);
* `famExt`, `famExt_fullSupport`: the same chains on the words with the letters of the actual orthogonal projections
  (`ChainData.ext`).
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
  (hw : M.w ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (shores (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (shores (leftWord D period 1))
      (currents (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (currents (leftWord D period 1)) (SymPlGH.Record.Direct.emptyChart q) (wordPinChart (leftWord D period 1)))

local notation "Fm" => M.pairFam O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv

local notation "Act" => pairAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots C finite

/-- The inputs of the left shore at the right position of the slot `j` of sort `true`. -/
abbrev famLeft (j : Fin (M.outerFamily.slotCount O.sort true)) :=
  leftSideInputs M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw
    (M.outerFamily.slotAt O.sort true j) (M.outerFamily.sort_slotAt true j)

/-- The inputs of the mirror shore at the left position of the slot `l` of sort `false`. -/
abbrev famRight (l : Fin (M.outerFamily.slotCount O.sort false)) :=
  rightSideInputs M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw
    (M.outerFamily.slotAt O.sort false l) (M.outerFamily.sort_slotAt false l)

/-- **The letters of all the shores as range letters** (Section 15): the wire `W = F(V)` and its genuine dual through
the unitary comparison with `F(Vᵛ)`, and the letters of each shore from the inputs of the shore at its slot. -/
def famRangeM : ∀ a, ReadWords.RangeLetterData (Act) ((Fm).toShores.read a)
  | .W => rangeBase _ (.letter (Sum.inl ShoreCharged.V))
  | .Wd => rangeLetterOfUnitaryInto (rangeBase _ (.letter (Sum.inl ShoreCharged.Vd)))
      (sideDualW M.leftSide O hV hp pL1 pLv)
      (dualCarrierHom_iso _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)
      (dualCarrierHom_coiso _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)
  | .M (.inl j) => (famLeft M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw j).rangeM
  | .Md (.inl j) => (famLeft M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw j).rangeMd
  | .D (.inl j) => (famLeft M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw j).rangeD
  | .P (.inl j) => (famLeft M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw j).rangeP
  | .N (.inl j) => (famLeft M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw j).rN
  | .M (.inr l) => (famRight M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw l).rangeM
  | .Md (.inr l) => (famRight M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw l).rangeMd
  | .D (.inr l) => (famRight M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw l).rangeD
  | .P (.inr l) => (famRight M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw l).rangeP
  | .N (.inr l) => (famRight M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw l).rN

/-- The supported actual maps of the words in the letters of all the shores. -/
abbrev famAct := (Fm).toShores.rangeAct (Act)
  (famRangeM M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw)

local notation "FAct" => famAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw

/-- **The inputs of the left shore at the slot `j` are supported actual maps** (Section 15 and Lemma 15.16). -/
theorem famLeftActual (j : Fin (M.outerFamily.slotCount O.sort true)) :
    (Fm).toShores.ShoreActual (.inl j) (FAct) where
  c := mem_rangeLetterAct_of_transport _
    (famLeft M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw j).hostCorner
  ev := mem_rangeLetterAct_of_transport _
    (famLeft M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw j).endEv
  ι := mem_rangeLetterAct_of_transport _
    (famLeft M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw j).probeι
  Dmul := mem_rangeLetterAct_of_transport _
    (famLeft M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw j).Dmul
  Dunit := mem_rangeLetterAct_of_transport _
    (famLeft M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw j).Dunit
  v := mem_rangeLetterAct_of_transport _
    (famLeft M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw j).cutSeed
  r := mem_rangeLetterAct_of_transport _
    (famLeft M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw j).cutAct
  φ := mem_rangeLetterAct_of_transport _
    (famLeft M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw j).phi
  Nunit := mem_rangeLetterAct_of_transport _
    (famLeft M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw j).Nunit
  W := mem_rangeLetterAct_of_transport _
    (famLeft M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw j).wireSplit

/-- **The inputs of the mirror shore at the slot `l` are supported actual maps** (Section 15 and Lemma 15.16):
its splitting of the wire read along the source identification `u^*`. -/
theorem famRightActual (l : Fin (M.outerFamily.slotCount O.sort false)) :
    (Fm).toShores.ShoreActual (.inr l) (FAct) where
  c := mem_rangeLetterAct_of_transport _
    (famRight M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw l).hostCorner
  ev := mem_rangeLetterAct_of_transport _
    (famRight M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw l).endEv
  ι := mem_rangeLetterAct_of_transport _
    (famRight M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw l).probeι
  Dmul := mem_rangeLetterAct_of_transport _
    (famRight M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw l).Dmul
  Dunit := mem_rangeLetterAct_of_transport _
    (famRight M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw l).Dunit
  v := mem_rangeLetterAct_of_transport _
    (famRight M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw l).cutSeed
  r := mem_rangeLetterAct_of_transport _
    (famRight M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw l).cutAct
  φ := mem_rangeLetterAct_of_transport _
    (famRight M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw l).phi
  Nunit := mem_rangeLetterAct_of_transport _
    (famRight M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw l).Nunit
  W := mem_rangeLetterAct_of_transport _
    ((rangeActual_srcAdj M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots).comp
      (famRight M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw l).wireSplit)

/-- **The inputs of every shore of the family are supported actual maps.** -/
theorem fam_shore_actual : ∀ k, (Fm).toShores.ShoreActual k (FAct)
  | .inl j => famLeftActual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw j
  | .inr l => famRightActual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw l

/-- The genuine cup of the wire is actual. -/
theorem famCup_actual (j₀ : Fin (M.outerFamily.slotCount O.sort true)) :
    (Fm).toShores.liftWire.cup ∈ (FAct).actual :=
  mem_rangeLetterAct_of_transport _
    (famLeft M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw j₀).wire_cup

/-- The genuine cap of the wire is actual. -/
theorem famCap_actual (j₀ : Fin (M.outerFamily.slotCount O.sort true)) :
    (Fm).toShores.liftWire.cap ∈ (FAct).actual :=
  mem_rangeLetterAct_of_transport _
    (famLeft M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw j₀).wire_cap

/-- The seed of the wire is actual. -/
theorem famSeed_actual (j₀ : Fin (M.outerFamily.slotCount O.sort true)) :
    (Fm).toShores.liftWire.seed ∈ (FAct).actual :=
  mem_rangeLetterAct_of_transport _
    (famLeft M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw j₀).seed

/-- The left positions are actual. -/
theorem famZL_actual (l : Fin (Fm).hL) : (Fm).toShores.hmU ((Fm).zL l) ∈ (FAct).actual :=
  mem_rangeLetterAct_of_transport _ (RangeActual.ofBase (b := .empty) (b' := .empty)
    (jointAct_leftPosS M xfer (mirrorR1 M) (mirrorRv M) (rightFine M xfer) O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR
      positive conj keep roots l))

/-- The right positions are actual. -/
theorem famZR_actual (j : Fin (Fm).hR) : (Fm).toShores.hmU ((Fm).zR j) ∈ (FAct).actual :=
  mem_rangeLetterAct_of_transport _ (RangeActual.ofBase (b := .empty) (b' := .empty)
    (jointAct_rightPosS M xfer (mirrorR1 M) (mirrorRv M) (rightFine M xfer) O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR
      positive conj keep roots j))

/-- The actual class of the joint opening has whole finite type. -/
theorem pairAct_finite : ActualFiniteRays (Act) :=
  baseAct_finite (shoreCharged M (mirrorR1 M) (mirrorRv M)) (shoreFine M xfer (rightFine M xfer)) xfer C positive
    conj keep roots O.res hV hp
    (jointPass M xfer (mirrorR1 M) (mirrorRv M) (rightFine M xfer) O pDL pAR pL1 pLv pAL pR1 pRv pDR) finite

/-- The supported actual maps of the words of all the shores have whole finite type. -/
theorem famAct_finite : ActualFiniteRays (FAct) :=
  (Fm).toShores.rangeAct_finite _ _ (pairAct_finite M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep
    roots)

/-- **The inputs of Lemma 15.16 at the cell `c` in the words of all the shores** (Sections 44 and 15): the wire and the
positions of the family with the left shore at the right position of `c` and the mirror shore at its left position,
over the supported actual maps of the joint opening. -/
abbrev famCellInputs (c : Fin (Fm).hL × Fin (Fm).hR) :=
  (Fm).cellInputs (FAct)
    (famCup_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c.2)
    (famCap_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c.2)
    (famSeed_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c.2)
    (famZL_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw)
    (famZR_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw)
    (fam_shore_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw)
    (famAct_finite M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw) c

/-- **The chains of all the shores on the chain datum of a cell have full support of the wires** (Theorem 15.11). -/
theorem famCell_fullSupport (c : Fin (Fm).hL × Fin (Fm).hR) :
    (famCellInputs M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw
      c).chainData.FullSupport :=
  (Fm).toShores.inputs_fullSupport (FAct) _ _ _ (Fm).zL_idem (Fm).zR_idem (Fm).zL_sum (Fm).zR_sum _ _ _ _ _
    (M.pairPre_wireSupport O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv (M.outerFamily.slotAt O.sort true c.2)
      (M.outerFamily.slotAt O.sort false c.1) (M.outerFamily.sort_slotAt true c.2)
      (M.outerFamily.sort_slotAt false c.1)).W
    (M.pairPre_wireSupport O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv (M.outerFamily.slotAt O.sort true c.2)
      (M.outerFamily.slotAt O.sort false c.1) (M.outerFamily.sort_slotAt true c.2)
      (M.outerFamily.sort_slotAt false c.1)).Wd

/-- **The chains of all the shores on the words with the letters of the actual orthogonal projections** (Section 15), on
the chain datum of the cell `c₀`. -/
abbrev famExt (c₀ : Fin (Fm).hL × Fin (Fm).hR) :=
  (famCellInputs M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀).chainData.ext
    (famRangeM M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw)
    (pairAct_finite M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots)

/-- The chains of all the shores on the words with the projection letters have full support of the wires. -/
theorem famExt_fullSupport (c₀ : Fin (Fm).hL × Fin (Fm).hR) :
    (famExt M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀).FullSupport :=
  ChainData.fullSupport_inl _ _ (fun f hf => ReadWords.extAct_inl _ _ _ _ _ f hf)
    (ReadWords.extAct_finite _ _ _ _ _
      (pairAct_finite M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots))
    (famCell_fullSupport M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀)

end SymPlGH.Evaluation.Odd.Record
