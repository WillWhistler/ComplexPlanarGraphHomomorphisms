module

public import SymPlGH.Evaluation.Odd.Record.Shore.ShoreMirrorInputs
public import SymPlGH.Evaluation.Odd.Record.Shore.ShoreFamUnits
public import SymPlGH.Evaluation.Odd.Fine.SlotOpenedBank

/-!
# The maps of a shore read only the slot of the shore (Section 15 and Lemma 15.16)

Section 15 (the actual maps), Lemma 15.16 (the chain of a shore at the position of its slot: every map
of the shore is built from openings of members, the position of the slot, the coherence maps and adjoints),
Lemma 15.16 (the probe is realized through the wire cut by the position of the slot of its own code).

At the joint old opening `O` of the two shores and a set `I` of slots of every sort:

* `baseSlotAct`: the maps of the opened words in the base letters whose transports are compressions of members of the
  bank lying in the span of the readings of `I`; inside the actual class `baseAct` (`baseSlotAct_le`);
* `baseSlotAct_unitPos`: **the position of a point at a slot of `I` is such a map**;
* `jointBase_slotAct`: the class has the base memberships, so the inputs of the left and the mirror shore at a slot of
  `I` exist over it (`leftSideInputsSlot`, `rightSideInputsSlot`);
* `leftSideInputsSlot_rangeP_proj`, `rightSideInputsSlot_rangeP_proj`: **the range projection of the descended probe
  of a shore at a slot of `I` has its transport in the span of the readings of `I`**.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {O : OuterOpening F}
  {I : ∀ s : σ, Set (Fin (F.slotCount O.sort s))}

/-- **The position of a point with point flips at a slot of `I` lies in the algebra of the readings of `I`**: a central
left multiplication is the right multiplication by the same element. -/
theorem position_mem_slotAlg {s : σ} {x : F.X s} (flips : F.PointFlips s x) {i : Fin (O.n + 2)}
    {j : Fin (F.slotCount O.sort s)} (hj : j ∈ I s) (hi : F.slotAt O.sort s j = i) :
    frobeniusLeftAction O.mul (F.compSlotImage O.sort O.res ⟨s, x⟩ i) ∈ slotAlg O I := by
  subst hi
  have e := Fine.eq_frobRight_of_comm O.laws
    (frobeniusLeftAction O.mul (F.compSlotImage O.sort O.res ⟨s, x⟩ (F.slotAt O.sort s j)))
    (fun a => O.position_central flips _ _ (frobeniusLeftAction_intertwines O.mul a O.laws.assoc))
  rw [Fine.leftAction_unit O.laws] at e
  rw [e]
  exact reading_mem_slotAlg hj x

end SymPlGH.Evaluation.Odd

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed
open scoped Kronecker

section Base

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  (S : ChargedSupportInputs D period pair)
  {X : SupportFinePalette (core D.presentation) pair.rightSupport pair.leftSupport}
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ X.palette.rightOrder}
  (xfer : FineToLocal D period X hl hr) (C : FramedCyclicPresentation D period) (positive : 0 < q)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  {A B : Type} (cb : A → ChargedBase S) (fb : B → FineBase S)
  (O : OuterOpening S.outer) {r : ℕ} {V : Matrix (Fin O.k) (Fin r) ℂ}
  (hV : Fine.CornerData O.res.refAlg V) (hp : V * Vᴴ ∈ O.res.refAlg)
  (passL : ∀ x, Fine.CPass O.res V (baseCar cb fb x))
  (I : ∀ s : Bool, Set (Fin (S.outer.slotCount O.sort s)))

/-- **The maps of the opened words in the base letters that read only the slots `I`**: the transports are
compressions of members of the bank in the span of the readings of `I`. -/
abbrev baseSlotAct (finite : C.HasFiniteRawType) :=
  Fine.slotAct O hV hp (baseCar cb fb) (Fine.passesCarrier_word O.res hV hp _ passL) I
    (FrameBank.compress O.res hV hp _ _ (baseFrameBank cb fb xfer C positive conj keep roots finite O.sort))

variable {S xfer C positive conj keep roots cb fb O hV hp passL I}

variable (S xfer C positive conj keep roots cb fb O hV hp passL I)

include xfer roots in
/-- **The position of a point at a slot of `I` reads only the slots `I`** (Section 15 and Theorem 15.11). -/
theorem baseSlotAct_unitPos (finite : C.HasFiniteRawType) {s : Bool} {x : S.outer.X s}
    (flips : S.outer.PointFlips s x) (i : Fin (O.n + 2)) (hi : O.sort i = s)
    (hI : ∃ j ∈ I s, S.outer.slotAt O.sort s j = i)
    (point : (Matrix.of fun (y : S.outer.X s) (_ : Unit) => if y = x then (1 : ℂ) else 0) ∈
      (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (shores (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (shores (outerCodeWord D period s))
      (currents (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (currents (outerCodeWord D period s)) (SymPlGH.Record.Direct.emptyChart q) (outerCodeChart S.charts s)) :
    (InducedCategory.homMk (O.unitPos hV flips i) :
        @Quiver.Hom (Chains.ReadWords.Words (Fine.letterRead O.res hV hp (baseCar cb fb)
          (Fine.passesCarrier_word O.res hV hp _ passL))) _ .empty .empty) ∈
      (baseSlotAct S xfer C positive conj keep roots cb fb O hV hp passL I finite).actual := by
  obtain ⟨j, hj, hji⟩ := hI
  have hI0 := position_mem_slotAlg (O := O) (I := I) flips hj hji
  subst hi
  have hw := outerSlotPoint_mem S xfer roots O.sort i x point
  have mem := frameLeft_mem_bank (baseFrameData cb fb xfer C positive conj keep roots) O.sort
    (outerFrame_mul S xfer roots O.sort) hw
  have central := O.position_central flips i
  rw [Fine.compSlotImage_literal] at central hI0
  have hcz : ((O.cornerPos hV x i : Fine.cornerAlg hV) : Matrix (Fin r) (Fin r) ℂ) =
      Vᴴ * frobeniusLeftAction (S.outer.compMulOf O.sort O.res.ι)
        (O.res.ιᴴ * (S.outer.slotColumn O.sort i (O.sort i)).submatrix id (fun _ : Unit => x)) * V := by
    change Fine.cornerHom hV (O.position x i) = _
    rw [Fine.cornerHom_apply]
    change Vᴴ * frobeniusLeftAction O.mul (S.outer.compSlotImage O.sort O.res ⟨O.sort i, x⟩ i) * V = _
    rw [Fine.compSlotImage_literal]
  exact Fine.frameSlotAct_centralUnit _ _ mem central hI0 _ _ hcz

end Base

section Joint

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
  (I : ∀ s : Bool, Set (Fin (S.outer.slotCount O.sort s)))

/-- **The maps of the joint opening of the two shores that read only the slots `I`.** -/
abbrev pairSlotAct (C : FramedCyclicPresentation D period) (finite : C.HasFiniteRawType) :=
  baseSlotAct S xfer C positive conj keep roots (shoreCharged M (mirrorR1 M) (mirrorRv M))
    (shoreFine M xfer (rightFine M xfer)) O hV hp
    (jointPass M xfer (mirrorR1 M) (mirrorRv M) (rightFine M xfer) O pDL pAR pL1 pLv pAL pR1 pRv pDR) I finite

/-- **The maps reading only the slots `I` have the base memberships.** -/
theorem jointBase_pairSlotAct :
    JointBase M xfer (mirrorR1 M) (mirrorRv M) (rightFine M xfer) O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive
      conj keep roots (pairSlotAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots I C
          finite) :=
  ⟨fun hg mem => Fine.frameSlotAct_wordHom _ hg
      ((jointFrameData M xfer (mirrorR1 M) (mirrorRv M) (rightFine M xfer) positive conj keep roots).bank_opening
        O.sort mem),
    fun {_} ht {_ _ _} hf => Fine.frameSlotAct_smul_mem _ (fun hM => currentCodeMapBank_read_smul ht hM) hf⟩

/-- **The position of the copied point of `O_R` at a slot of `I` of sort `true` reads only the slots `I`.** -/
theorem pairSlotAct_posUnit (i : Fin (O.n + 2)) (hi : O.sort i = true)
    (hI : ∃ j ∈ I true, S.outer.slotAt O.sort true j = i) :
    (InducedCategory.homMk (M.leftSide.posUnit O hV i) :
        @Quiver.Hom (Chains.ReadWords.Words (jointRead M xfer (mirrorR1 M) (mirrorRv M) (rightFine M xfer) O hV hp
          pDL pAR pL1 pLv pAL pR1 pRv pDR)) _ .empty .empty) ∈
      (pairSlotAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots I C finite).actual :=
  baseSlotAct_unitPos S xfer C positive conj keep roots (shoreCharged M (mirrorR1 M) (mirrorRv M))
    (shoreFine M xfer (rightFine M xfer)) O hV hp
    (jointPass M xfer (mirrorR1 M) (mirrorRv M) (rightFine M xfer) O pDL pAR pL1 pLv pAL pR1 pRv pDR) I finite
    M.flipsR i hi hI (outerCode_pointRight xfer S.charts C finite roots)

/-- **The position of the copied point of `O_L` at a slot of `I` of sort `false` reads only the slots `I`.** -/
theorem pairSlotAct_posUnitL (i : Fin (O.n + 2)) (hi : O.sort i = false)
    (hI : ∃ j ∈ I false, S.outer.slotAt O.sort false j = i) :
    (InducedCategory.homMk (M.rightSide.posUnit O hV i) :
        @Quiver.Hom (Chains.ReadWords.Words (jointRead M xfer (mirrorR1 M) (mirrorRv M) (rightFine M xfer) O hV hp
          pDL pAR pL1 pLv pAL pR1 pRv pDR)) _ .empty .empty) ∈
      (pairSlotAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots I C finite).actual :=
  baseSlotAct_unitPos S xfer C positive conj keep roots (shoreCharged M (mirrorR1 M) (mirrorRv M))
    (shoreFine M xfer (rightFine M xfer)) O hV hp
    (jointPass M xfer (mirrorR1 M) (mirrorRv M) (rightFine M xfer) O pDL pAR pL1 pLv pAL pR1 pRv pDR) I finite
    M.flipsL i hi hI (outerCode_pointLeft xfer S.charts C finite roots)

section Inputs

variable (hw : M.w ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (shores (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (shores (leftWord D period 1))
      (currents (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (currents (leftWord D period 1)) (SymPlGH.Record.Direct.emptyChart q) (wordPinChart (leftWord D period 1)))

/-- **The inputs of the left shore at a slot of `I`, over the maps reading only the slots `I`.** -/
def leftSideInputsSlot (i : Fin (O.n + 2)) (hi : O.sort i = true)
    (hI : ∃ j ∈ I true, S.outer.slotAt O.sort true j = i) :
    ShoreSideInputs M.leftSide O hV hp i pDL pAR pL1 pLv pAL
      (pairSlotAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots I C finite) hi :=
  (jointBase_pairSlotAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots I).leftSideInputs
    hw i hi (pairSlotAct_posUnit M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots I i hi hI)

/-- **The inputs of the mirror shore at a slot of `I`, over the maps reading only the slots `I`.** -/
def rightSideInputsSlot (i : Fin (O.n + 2)) (hi : O.sort i = false)
    (hI : ∃ j ∈ I false, S.outer.slotAt O.sort false j = i) :
    ShoreSideInputs M.rightSide O hV hp i pDR pAL pR1 pRv pAR
      (pairSlotAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots I C finite) hi :=
  (jointBase_pairSlotAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots I).rightSideInputs
    hw i hi (pairSlotAct_posUnitL M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots I i hi hI)

/-- **The realization of the probe of the left shore at a slot of `I` reads only the slots `I`** (Section 15), over the
inputs of the shore reading only `I`. -/
theorem leftSideInputsSlot_sideRealize (j : Fin (M.outerFamily.slotCount O.sort true)) (hj : j ∈ I true) :
    RangeActual (pairSlotAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots I C finite)
      (leftSideInputsSlot M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots I hw
      (M.outerFamily.slotAt O.sort true j) (M.outerFamily.sort_slotAt true j) ⟨j, hj, rfl⟩).rangeP
      (rangeTensor _ (rangeTensor _ (leftSideInputsSlot M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj
          keep roots I hw
      (M.outerFamily.slotAt O.sort true j) (M.outerFamily.sort_slotAt true j) ⟨j, hj, rfl⟩).rangeWd
          (leftSideInputsSlot M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots I hw
      (M.outerFamily.slotAt O.sort true j) (M.outerFamily.sort_slotAt true j) ⟨j, hj, rfl⟩).rW) (rangeTensor _
          (leftSideInputsSlot M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots I hw
      (M.outerFamily.slotAt O.sort true j) (M.outerFamily.sort_slotAt true j) ⟨j, hj, rfl⟩).rangeWd
          (leftSideInputsSlot M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots I hw
      (M.outerFamily.slotAt O.sort true j) (M.outerFamily.sort_slotAt true j) ⟨j, hj, rfl⟩).rW))
      (M.leftSide.sideRealize O hV hp (M.outerFamily.slotAt O.sort true j) pDL pAR pL1 pLv pAL
        (M.outerFamily.sort_slotAt true j) (M.shore_hcpi O hV hp _ pDL pAR pL1 pLv pAL _) (𝟙 _)) :=
  (leftSideInputsSlot M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots I hw
      (M.outerFamily.slotAt O.sort true j) (M.outerFamily.sort_slotAt true j) ⟨j, hj, rfl⟩).sideRealize_actual
    (M.shore_hcpi O hV hp _ pDL pAR pL1 pLv pAL _) (𝟙 _) (RangeActual.id _)
    ((leftSideInputsSlot M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots I hw
      (M.outerFamily.slotAt O.sort true j) (M.outerFamily.sort_slotAt true j) ⟨j, hj, rfl⟩).conjCut.congr
        (by exact congrArg BimCat.conjHom (Category.comp_id _).symm))
    (jointBase_pairSlotAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots I).rangeActual_unitAR
    (jointBase_pairSlotAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots
        I).scalarClosed_qScale

/-- **The realization of the probe of the mirror shore at a slot of `I` reads only the slots `I`** (Lemma 15.16): along
the source identification of its wire with the wire, the conjugate carried through a slot `j₀` of `I` of sort `true`. -/
theorem rightSideInputsSlot_sideRealize (l : Fin (M.outerFamily.slotCount O.sort false)) (hl : l ∈ I false)
    (j₀ : Fin (M.outerFamily.slotCount O.sort true)) (hj₀ : j₀ ∈ I true) :
    RangeActual (pairSlotAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots I C finite)
      (rightSideInputsSlot M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots I hw
      (M.outerFamily.slotAt O.sort false l) (M.outerFamily.sort_slotAt false l) ⟨l, hl, rfl⟩).rangeP
      (rangeTensor _ (rangeTensor _ (leftSideInputsSlot M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj
          keep roots I hw
      (M.outerFamily.slotAt O.sort true j₀) (M.outerFamily.sort_slotAt true j₀) ⟨j₀, hj₀, rfl⟩).rangeWd (rangeBase _
          (.letter (Sum.inl ShoreCharged.V))))
        (rangeTensor _ (leftSideInputsSlot M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots I hw
      (M.outerFamily.slotAt O.sort true j₀) (M.outerFamily.sort_slotAt true j₀) ⟨j₀, hj₀, rfl⟩).rangeWd (rangeBase _
          (.letter (Sum.inl ShoreCharged.V)))))
      (M.rightSide.sideRealize O hV hp (M.outerFamily.slotAt O.sort false l) pDR pAL pR1 pRv pAR
        (M.outerFamily.sort_slotAt false l) (M.shore_hcpiR O hV hp _ pDR pAL pR1 pRv pAR _)
        (M.srcWire O hV hp pR1 pL1)) :=
  (rightSideInputsSlot M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots I hw
      (M.outerFamily.slotAt O.sort false l) (M.outerFamily.sort_slotAt false l) ⟨l, hl, rfl⟩).sideRealize_actual
    (M.shore_hcpiR O hV hp _ pDR pAL pR1 pRv pAR _) (M.srcWire O hV hp pR1 pL1) (jointBase_pairSlotAct M xfer O hV hp
        pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots I).rangeActual_srcWire
    ((jointBase_pairSlotAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots
        I).rangeActual_conjCarryR hw (M.outerFamily.slotAt O.sort true j₀) (M.outerFamily.sort_slotAt true j₀)
      (pairSlotAct_posUnit M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots I _
          (M.outerFamily.sort_slotAt true j₀) ⟨j₀, hj₀, rfl⟩)
      (M.outerFamily.slotAt O.sort false l) (M.outerFamily.sort_slotAt false l)
      (pairSlotAct_posUnitL M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots I _
          (M.outerFamily.sort_slotAt false l) ⟨l, hl, rfl⟩))
    (jointBase_pairSlotAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots
        I).rangeActual_unitAL (jointBase_pairSlotAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep
            roots I).scalarClosed_qScale

end Inputs

end Joint

end SymPlGH.Evaluation.Odd.Record
