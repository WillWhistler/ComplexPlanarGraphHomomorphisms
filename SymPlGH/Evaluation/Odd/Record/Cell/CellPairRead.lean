module

public import SymPlGH.Evaluation.Odd.Fine.PalettePairWords
public import SymPlGH.Evaluation.Odd.Record.Shore.ShoreCellAct
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedBundles
public import SymPlGH.Evaluation.Odd.Record.ActualOverField
public import SymPlGH.Evaluation.Odd.Record.ChargedInputsExist

/-!
# The reading at the cell placed on the opening of a palette word (Lemma 15.17 of the base change)

Lemma 15.17 (in its proof the realisation of a lift `X` at the first pair of slots of `K` is
`X^1 := F_B(U X)`; (d): `F_R(X_)` is the direct sum over the position pairs `c` of the transported `X^c`), Lemma 15.16
(a supported actual map is the restriction of an actual map to the ranges of actual orthogonal projections at
its two ends), Lemma 13.28.

The frame of one slot of each outer code is the one-slot algebra `A = O_L ⊗ O_R`: its tuples are the pairs of outer
points (`pairTupEquiv`), its word is `oneSlotWord` and its chart the chart `oneSlotChart` of the pairs read on the
tuples (`frameChart_pair`). So a member of the bank of the outer codes and the base letters at the frame of two slots of
the sorts `false`, `true` is, read on the pairs of outer points, a member between the openings `O_L ⊗ O_R ⊗ T` of the
palette words of the two words at the opened charts (`bank_pair_opened`). At a joint old opening whose last two slots
carry the cell, the reading at the last two slots of a map actual over the members opened by the slots before them is
such a member (`pairRead_opened`): the bundles of the lifts at the cell are placed on the openings of palette words.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces Word
open SymPlGH.TwoSorted.MarkedRectangularOperator (orderedProductChart orderedProductChart_isometry)
open scoped Kronecker

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}

section Tuples

variable (S : ChargedSupportInputs D period pair)

/-- **The tuples of the frame of one slot of each outer code are the pairs of outer points.** -/
def pairTupEquiv : S.outer.Tup ![false, true] ≃ oneSlotPt S :=
  (Fin.consEquiv fun i => S.outer.X (![false, true] i)).symm.trans
    ((Equiv.refl _).prodCongr (SymPlGH.Record.Direct.oneSlotEquiv _))

variable {S} in
/-- The pairs of outer points as the tuples of two slots of the sorts `false`, `true`. -/
def pairTupEquivAt {t : Fin 2 → Bool} (ht : t = ![false, true]) : oneSlotPt S ≃ S.outer.Tup t :=
  (pairTupEquiv S).symm.trans (Equiv.cast (congrArg S.outer.Tup ht.symm))

/-- The tuple identification of a pair undoes the identification at the pair. -/
theorem pairTupEquiv_pairTupEquivAt (a : oneSlotPt S) : pairTupEquiv S (pairTupEquivAt rfl a) = a := by
  simp [pairTupEquivAt]

end Tuples

section Bridge

variable {S : ChargedSupportInputs D period pair} {A B : Type} (cb : A → ChargedBase S) (fb : B → FineBase S)
  {X : SupportFinePalette (core D.presentation) pair.rightSupport pair.leftSupport}
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ X.palette.rightOrder}
  (xfer : FineToLocal D period X hl hr) (C : FramedCyclicPresentation D period) (positive : 0 < q)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)

/-- **The chart of the frame of one slot of each outer code** is the chart of the pairs of outer points read on the
tuples. -/
theorem frameChart_pair :
    (baseFrameData cb fb xfer C positive conj keep roots).frameChart ![false, true] =
      (oneSlotChart S).submatrix id (pairTupEquiv S) :=
  rfl

set_option hygiene false in
local notation "Dc" => baseFrameData cb fb xfer C positive conj keep roots

/-- The opened chart of a word read on the tuples of the frame of one slot of each outer code. -/
theorem openedChart_pairTup (w : Word (A ⊕ B)) :
    (orderedProductChart ((Dc).frameChart ![false, true]) ((Dc).palWordChart w)).submatrix
        (fun pins => pins ∘ Fin.cast rfl) ((pairTupEquivAt (S := S) rfl).prodCongr (Equiv.refl _)) =
      openedChart S ((Dc).palWord w) ((Dc).palWordChart w) := by
  rw [frameChart_pair]
  ext pins ⟨a, y⟩
  simp only [Matrix.submatrix_apply, Equiv.prodCongr_apply, Prod.map, Equiv.coe_refl, id, orderedProductChart,
    openedChart]
  rfl

/-- **A member at the frame of one slot of each outer code is a member between the openings of the palette
words** (Lemma 15.17 of the base change: the realization at a pair of slots), read on the pairs of outer points. -/
theorem bank_pair_opened {t : Fin 2 → Bool} (ht : t = ![false, true]) {u v : Word (A ⊕ B)}
    {M : Matrix (S.outer.Tup t × Fine.wordTy (baseY A fb) v) (S.outer.Tup t × Fine.wordTy (baseY A fb) u) ℂ}
    (hM : M ∈ (Dc).bank t u v) :
    M.submatrix ((pairTupEquivAt ht).prodCongr (Equiv.refl _)) ((pairTupEquivAt ht).prodCongr (Equiv.refl _)) ∈
      (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
        (shores (openedWord D period ((Dc).palWord u))) (shores (openedWord D period ((Dc).palWord v)))
        (currents (openedWord D period ((Dc).palWord u))) (currents (openedWord D period ((Dc).palWord v)))
        (openedChart S ((Dc).palWord u) ((Dc).palWordChart u))
        (openedChart S ((Dc).palWord v) ((Dc).palWordChart v)) := by
  subst ht
  have h := (Dc).bank_palWord ![false, true] hM
  exact (FramedCyclicPresentation.localPalette D period).currentCodeMapBank_recastCuts h rfl rfl rfl rfl rfl rfl
    _ _ (openedChart_pairTup cb fb xfer C positive conj keep roots u)
    (openedChart_pairTup cb fb xfer C positive conj keep roots v)

/-- The charts of the base letters vanish off the typed tuples of their pins. -/
theorem baseChart_typed : ∀ (x : A ⊕ B) (z : Fin (len (baseWord cb fb x)) → Fin q ⊕ Fin q),
    ¬ (∀ j, shoreSide (z j) = shores (baseWord cb fb x) j) → ∀ y, baseChart cb fb x z y = 0
  | .inl a, z, hz, y => wordPinChart_typed (cb a).word z hz y
  | .inr b, z, hz, y => rangeChart_typed (fb b).host.word (fb b).J (wordPinChart_typed (fb b).host.word) z hz y

end Bridge

section Cell

variable {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period}
  {finite : C.HasFiniteRawType} [Nonempty pair.rightSupport] [Nonempty pair.leftSupport]
  (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (O : OuterOpening S.outer) {r : ℕ} {V : Matrix (Fin O.k) (Fin r) ℂ}
  (hV : Fine.CornerData O.res.refAlg V) (hp : V * Vᴴ ∈ O.res.refAlg)
  (pDL : Fine.CPass O.res V M.DL) (pAR : Fine.CPass O.res V M.AR) (pL1 : Fine.CPass O.res V M.L1)
  (pLv : Fine.CPass O.res V M.Lv) (pAL : Fine.CPass O.res V M.AL) (pR1 : Fine.CPass O.res V M.R1)
  (pRv : Fine.CPass O.res V M.Rv) (pDR : Fine.CPass O.res V M.DR) (positive : 0 < q)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)

/-- **The reading at the cell of a map actual over the members opened by the slots before the last two is a member
between the openings of the palette words** (Lemma 15.17 of the base change and (d)), read on the pairs of outer
points: the bundle of a lift at the cell is placed on the opening of a palette word. -/
theorem pairRead_opened (hcell : Fine.lastTwo O.sort = ![false, true]) {u v : Word _}
    {φ : @Quiver.Hom (Chains.ReadWords.Words (Fine.letterRead O.res hV hp
      (baseCar (shoreCharged M (mirrorR1 M) (mirrorRv M)) (shoreFine M xfer (rightFine M xfer)))
      (Fine.passesCarrier_word O.res hV hp _
        (jointPass M xfer (mirrorR1 M) (mirrorRv M) (rightFine M xfer) O pDL pAR pL1 pLv pAL pR1 pRv pDR)))) _ u v}
    (hφ : φ ∈ (cellOpenedAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots C
      finite).actual) :
    (Fine.pairRead O.res hV hp _ _
        (baseFrameBank (shoreCharged M (mirrorR1 M) (mirrorRv M)) (shoreFine M xfer (rightFine M xfer)) xfer C
          positive conj keep roots finite O.sort) φ).submatrix
        ((pairTupEquivAt hcell).prodCongr (Equiv.refl _)) ((pairTupEquivAt hcell).prodCongr (Equiv.refl _)) ∈
      (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
        (shores (openedWord D period ((baseFrameData (shoreCharged M (mirrorR1 M) (mirrorRv M))
          (shoreFine M xfer (rightFine M xfer)) xfer C positive conj keep roots).palWord u)))
        (shores (openedWord D period ((baseFrameData (shoreCharged M (mirrorR1 M) (mirrorRv M))
          (shoreFine M xfer (rightFine M xfer)) xfer C positive conj keep roots).palWord v)))
        (currents (openedWord D period ((baseFrameData (shoreCharged M (mirrorR1 M) (mirrorRv M))
          (shoreFine M xfer (rightFine M xfer)) xfer C positive conj keep roots).palWord u)))
        (currents (openedWord D period ((baseFrameData (shoreCharged M (mirrorR1 M) (mirrorRv M))
          (shoreFine M xfer (rightFine M xfer)) xfer C positive conj keep roots).palWord v)))
        (openedChart S ((baseFrameData (shoreCharged M (mirrorR1 M) (mirrorRv M))
          (shoreFine M xfer (rightFine M xfer)) xfer C positive conj keep roots).palWord u)
          ((baseFrameData (shoreCharged M (mirrorR1 M) (mirrorRv M))
            (shoreFine M xfer (rightFine M xfer)) xfer C positive conj keep roots).palWordChart u))
        (openedChart S ((baseFrameData (shoreCharged M (mirrorR1 M) (mirrorRv M))
          (shoreFine M xfer (rightFine M xfer)) xfer C positive conj keep roots).palWord v)
          ((baseFrameData (shoreCharged M (mirrorR1 M) (mirrorRv M))
            (shoreFine M xfer (rightFine M xfer)) xfer C positive conj keep roots).palWordChart v)) := by
  have hmem := Fine.pairRead_mem
    (baseFrameData (shoreCharged M (mirrorR1 M) (mirrorRv M)) (shoreFine M xfer (rightFine M xfer)) xfer C positive
      conj keep roots)
    (fun h => local_adjoint C conj keep h)
    (baseFrameData_slotPasses (shoreCharged M (mirrorR1 M) (mirrorRv M)) (shoreFine M xfer (rightFine M xfer)) xfer
      C positive conj keep roots)
    ((baseFrameData (shoreCharged M (mirrorR1 M) (mirrorRv M)) (shoreFine M xfer (rightFine M xfer)) xfer C positive
      conj keep roots).raysFinite O.sort (fun word => C.finite_markedRays_of_rawType finite word))
    (fun s => match s with
      | false => S.charts.left.referenceClass
      | true => S.charts.right.referenceClass)
    (fun s => match s with
      | false => outerCode_pointLeft xfer S.charts C finite roots
      | true => outerCode_pointRight xfer S.charts C finite roots)
    hφ
  exact bank_pair_opened (shoreCharged M (mirrorR1 M) (mirrorRv M)) (shoreFine M xfer (rightFine M xfer)) xfer C
    positive conj keep roots hcell hmem

end Cell

end SymPlGH.Evaluation.Odd.Record
