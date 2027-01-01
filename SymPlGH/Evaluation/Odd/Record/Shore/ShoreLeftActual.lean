module

public import SymPlGH.Evaluation.Odd.Record.Shore.ShoreMembers
public import SymPlGH.Evaluation.Odd.Structure.CornerActRestrict

/-!
# The actuality of the maps of the left shore (Section 15 and Lemma 15.16)

Section 15 (an opened map is actual when it is a composite of openings of actual maps of the
palette that are natural for the passages of the reference, Lemma 13.19, with their adjoints; a supported actual map is
the restriction of an actual map to the ranges of actual orthogonal projections at its two ends), Lemma 15.16.

On the joint old opening of the two shores, with the actual class `jointAct` of the opened words in the base letters,
the maps of the left shore are range-actual for the ranges of its letters (`leftRange_W`, …):

* `jointAct_wordHom`, `jointAct_read_smul`: the opening of a natural member is actual, and the actual class is closed
  under the nonzero scalars of the field; `JointBase act`: these two base memberships for an actual class `act` of the
  opened words (`jointBase_jointAct`), from which the maps below are range-actual over `act`;
* the coordinate maps of the charged letters at the pin charts: the products `V ⊗ A_L → V`, `A_L ⊗ V → V`
  (`leftRightAct_mem`, `leftLeftAct_mem`), the unit of `A_L` (`leftUnit_mem`), the cap and the cup of `V`
  (`leftCap_mem`, `leftCup_mem`);
* the unit of `N = F(A_L)` (`rangeActual_Nunit`), the actions of `N` on the wire (`rangeActual_rW`,
  `rangeActual_lamW`), the cap and the cup of the wire (`rangeActual_carrierEv`, `rangeActual_carrierCoev`), the unit
  and the product of `calA = F(D_L)` (`rangeActual_cAunit`, `rangeActual_cAmul`): the inputs of the left shore of the
  generic chain of a shore (`leftSideInputs`).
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

section WordIsos

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} (Rs : F.SlotResolution sort k) {r' : ℕ} {V' : Matrix (Fin k) (Fin r') ℂ}
  (hV' : CornerData Rs.refAlg V') (hp' : V' * V'ᴴ ∈ Rs.refAlg)
  {L : Type} {Y : L → Type} [∀ a, Fintype (Y a)] [∀ a, DecidableEq (Y a)] (Pc : ∀ a, F.Carrier (Y a))
  (pass : ∀ w : Word L, PassesCarrier (F.compMulOf sort Rs.ι) Rs.unitCol
    (F.compPass (wordCar Pc w) sort Rs.ι) (V' * V'ᴴ))

/-- The word isomorphism of two letters is the tensor of the letter isomorphisms. -/
theorem wordIso_letters_hom (a b : L) :
    (wordIso Rs hV' hp' Pc pass (.tensor (.letter a) (.letter b))).hom =
      (wordTensorIso Rs hV' hp' Pc pass (.letter a) (.letter b)).hom := by
  change ((MonoidalCategory.tensorIso (Iso.refl _) (Iso.refl _)) ≪≫
    wordTensorIso Rs hV' hp' Pc pass (.letter a) (.letter b)).hom = _
  rw [Iso.trans_hom, MonoidalCategory.tensorIso_hom, Iso.refl_hom, Iso.refl_hom,
    MonoidalCategory.id_tensorHom_id, Category.id_comp]

/-- The inverse word isomorphism of two letters is the tensor of the inverse letter isomorphisms. -/
theorem wordIso_letters_inv (a b : L) :
    (wordIso Rs hV' hp' Pc pass (.tensor (.letter a) (.letter b))).inv =
      (wordTensorIso Rs hV' hp' Pc pass (.letter a) (.letter b)).inv := by
  change ((MonoidalCategory.tensorIso (Iso.refl _) (Iso.refl _)) ≪≫
    wordTensorIso Rs hV' hp' Pc pass (.letter a) (.letter b)).inv = _
  rw [Iso.trans_inv, MonoidalCategory.tensorIso_inv, Iso.refl_inv, Iso.refl_inv,
    MonoidalCategory.id_tensorHom_id, Category.comp_id]

/-- The inverse word isomorphism of one letter is the identity. -/
theorem wordIso_letter_inv (a : L) : (wordIso Rs hV' hp' Pc pass (.letter a)).inv = 𝟙 _ := rfl

end WordIsos

/-- The palette frame data of the base letters of the two shores. -/
abbrev jointFrameData :=
  baseFrameData (shoreCharged M cR1 cRv) (shoreFine M xfer fR) xfer C positive conj keep roots

/-- The passes of the words in the base letters of the two shores. -/
abbrev jointWordPass :=
  passesCarrier_word O.res hV hp (baseCar (shoreCharged M cR1 cRv) (shoreFine M xfer fR))
    (jointPass M xfer cR1 cRv fR O pDL pAR pL1 pLv pAL pR1 pRv pDR)

/-- **The opening of a natural map of word carriers**, read on the words in the base letters of the two shores. -/
abbrev jointMap {u v : Word (ShoreCharged ⊕ Bool)}
    {g : Matrix (wordTy (baseY ShoreCharged (shoreFine M xfer fR)) v)
      (wordTy (baseY ShoreCharged (shoreFine M xfer fR)) u) ℂ}
    (hg : CodeFamily.Carrier.Hom (wordCar (baseCar (shoreCharged M cR1 cRv) (shoreFine M xfer fR)) u)
      (wordCar (baseCar (shoreCharged M cR1 cRv) (shoreFine M xfer fR)) v) g) :
    Words.real (jointRead M xfer cR1 cRv fR O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR) u ⟶
      Words.real (jointRead M xfer cR1 cRv fR O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR) v :=
  (wordIso O.res hV hp _ (jointWordPass M xfer cR1 cRv fR O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR) u).hom ≫
    wordHom O.res hV hp _ (jointWordPass M xfer cR1 cRv fR O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR) hg ≫
    (wordIso O.res hV hp _ (jointWordPass M xfer cR1 cRv fR O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR) v).inv

/-- **The opening of a natural member is actual** in the joint actual class (Section 15 and Lemma 13.19). -/
theorem jointAct_wordHom {u v : Word (ShoreCharged ⊕ Bool)}
    {g : Matrix (wordTy (baseY ShoreCharged (shoreFine M xfer fR)) v)
      (wordTy (baseY ShoreCharged (shoreFine M xfer fR)) u) ℂ}
    (hg : CodeFamily.Carrier.Hom (wordCar (baseCar (shoreCharged M cR1 cRv) (shoreFine M xfer fR)) u)
      (wordCar (baseCar (shoreCharged M cR1 cRv) (shoreFine M xfer fR)) v) g)
    (mem : g ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      ((jointFrameData M xfer cR1 cRv fR positive conj keep roots).palShores u)
      ((jointFrameData M xfer cR1 cRv fR positive conj keep roots).palShores v)
      ((jointFrameData M xfer cR1 cRv fR positive conj keep roots).palCurrents u)
      ((jointFrameData M xfer cR1 cRv fR positive conj keep roots).palCurrents v)
      ((jointFrameData M xfer cR1 cRv fR positive conj keep roots).palChart u)
      ((jointFrameData M xfer cR1 cRv fR positive conj keep roots).palChart v)) :
    baseHom (jointMap M xfer cR1 cRv fR O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR hg) ∈
      (jointAct M xfer cR1 cRv fR O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR C positive conj keep roots finite).actual :=
  frameAct_wordHom_bank O.res hV hp _ (jointFrameData M xfer cR1 cRv fR positive conj keep roots)
    (fun h => local_adjoint C conj keep h) (baseFrameData_slotPasses _ _ xfer C positive conj keep roots)
    ((jointFrameData M xfer cR1 cRv fR positive conj keep roots).raysFinite O.sort
      (fun word => C.finite_markedRays_of_rawType finite word)) hg mem

section JointMaps

variable {a b c d : ShoreCharged ⊕ Bool}

/-- The joint map from two letters to one letter, in terms of the word isomorphisms. -/
theorem jointMap_letters_letter {g : Matrix (wordTy (baseY ShoreCharged (shoreFine M xfer fR)) (.letter c))
      (wordTy (baseY ShoreCharged (shoreFine M xfer fR)) (.tensor (.letter a) (.letter b))) ℂ}
    (hg : CodeFamily.Carrier.Hom (wordCar (baseCar (shoreCharged M cR1 cRv) (shoreFine M xfer fR))
      (.tensor (.letter a) (.letter b))) (wordCar (baseCar (shoreCharged M cR1 cRv) (shoreFine M xfer fR))
      (.letter c)) g) :
    jointMap M xfer cR1 cRv fR O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR hg =
      (wordTensorIso O.res hV hp _ (jointWordPass M xfer cR1 cRv fR O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR)
        (.letter a) (.letter b)).hom ≫
      wordHom O.res hV hp _ (jointWordPass M xfer cR1 cRv fR O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR) hg := by
  unfold jointMap
  rw [wordIso_letters_hom, wordIso_letter_inv]
  exact congrArg (fun t => _ ≫ t) (Category.comp_id _)

/-- The joint map from the empty word to one letter, in terms of the word isomorphisms. -/
theorem jointMap_empty_letter {g : Matrix (wordTy (baseY ShoreCharged (shoreFine M xfer fR)) (.letter c)) (wordTy (baseY ShoreCharged (shoreFine M xfer fR)) .empty) ℂ}
    (hg : CodeFamily.Carrier.Hom (wordCar (baseCar (shoreCharged M cR1 cRv) (shoreFine M xfer fR)) .empty)
      (wordCar (baseCar (shoreCharged M cR1 cRv) (shoreFine M xfer fR)) (.letter c)) g) :
    jointMap M xfer cR1 cRv fR O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR hg =
      (unitCarrierIso O.res hV hp (passesCarrier_unitC O.res hV hp)).hom ≫
      wordHom O.res hV hp _ (jointWordPass M xfer cR1 cRv fR O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR) hg := by
  unfold jointMap
  rw [wordIso_letter_inv]
  exact congrArg (fun t => _ ≫ t) (Category.comp_id _)

/-- The joint map from two letters to the empty word, in terms of the word isomorphisms. -/
theorem jointMap_letters_empty {g : Matrix (wordTy (baseY ShoreCharged (shoreFine M xfer fR)) .empty)
      (wordTy (baseY ShoreCharged (shoreFine M xfer fR)) (.tensor (.letter a) (.letter b))) ℂ}
    (hg : CodeFamily.Carrier.Hom (wordCar (baseCar (shoreCharged M cR1 cRv) (shoreFine M xfer fR))
      (.tensor (.letter a) (.letter b))) (wordCar (baseCar (shoreCharged M cR1 cRv) (shoreFine M xfer fR)) .empty) g) :
    jointMap M xfer cR1 cRv fR O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR hg =
      (wordTensorIso O.res hV hp _ (jointWordPass M xfer cR1 cRv fR O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR)
        (.letter a) (.letter b)).hom ≫
      wordHom O.res hV hp _ (jointWordPass M xfer cR1 cRv fR O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR) hg ≫
      (unitCarrierIso O.res hV hp (passesCarrier_unitC O.res hV hp)).inv := by
  unfold jointMap
  rw [wordIso_letters_hom]
  rfl

/-- The joint map from the empty word to two letters, in terms of the word isomorphisms. -/
theorem jointMap_empty_letters {g : Matrix
      (wordTy (baseY ShoreCharged (shoreFine M xfer fR)) (.tensor (.letter a) (.letter b))) (wordTy (baseY ShoreCharged (shoreFine M xfer fR)) .empty) ℂ}
    (hg : CodeFamily.Carrier.Hom (wordCar (baseCar (shoreCharged M cR1 cRv) (shoreFine M xfer fR)) .empty)
      (wordCar (baseCar (shoreCharged M cR1 cRv) (shoreFine M xfer fR)) (.tensor (.letter a) (.letter b))) g) :
    jointMap M xfer cR1 cRv fR O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR hg =
      (unitCarrierIso O.res hV hp (passesCarrier_unitC O.res hV hp)).hom ≫
      wordHom O.res hV hp _ (jointWordPass M xfer cR1 cRv fR O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR) hg ≫
      (wordTensorIso O.res hV hp _ (jointWordPass M xfer cR1 cRv fR O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR)
        (.letter a) (.letter b)).inv := by
  unfold jointMap
  rw [wordIso_letters_inv]
  rfl

/-- The joint map between two-letter words, in terms of the word isomorphisms. -/
theorem jointMap_letters_letters {g : Matrix
      (wordTy (baseY ShoreCharged (shoreFine M xfer fR)) (.tensor (.letter c) (.letter d)))
      (wordTy (baseY ShoreCharged (shoreFine M xfer fR)) (.tensor (.letter a) (.letter b))) ℂ}
    (hg : CodeFamily.Carrier.Hom (wordCar (baseCar (shoreCharged M cR1 cRv) (shoreFine M xfer fR))
      (.tensor (.letter a) (.letter b))) (wordCar (baseCar (shoreCharged M cR1 cRv) (shoreFine M xfer fR))
      (.tensor (.letter c) (.letter d))) g) :
    jointMap M xfer cR1 cRv fR O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR hg =
      (wordTensorIso O.res hV hp _ (jointWordPass M xfer cR1 cRv fR O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR)
        (.letter a) (.letter b)).hom ≫
      wordHom O.res hV hp _ (jointWordPass M xfer cR1 cRv fR O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR) hg ≫
      (wordTensorIso O.res hV hp _ (jointWordPass M xfer cR1 cRv fR O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR)
        (.letter c) (.letter d)).inv := by
  unfold jointMap
  rw [wordIso_letters_hom, wordIso_letters_inv]
  rfl

end JointMaps

/-- **The joint actual class is closed under the nonzero scalars of the field.** -/
theorem jointAct_read_smul {t : D.presentation.field.K} (ht : t ≠ 0) {u v : Word (ShoreCharged ⊕ Bool)}
    {f : @Quiver.Hom (ReadWords.Words (jointRead M xfer cR1 cRv fR O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR)) _ u v}
    (hf : f ∈ (jointAct M xfer cR1 cRv fR O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR C positive conj keep roots
      finite).actual) :
    D.presentation.field.complexEmbedding t • f ∈
      (jointAct M xfer cR1 cRv fR O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR C positive conj keep roots finite).actual :=
  frameAct_smul_mem O.res hV hp _ _ _ (fun hM => currentCodeMapBank_read_smul ht hM) hf

/-- **The base memberships of an actual class of the opened words in the base letters of the two shores** (Section 15
and Lemma 13.19): the opening of every natural member of the palette at the charts of two words is actual, and the class
is closed under the nonzero scalars of the field. -/
structure JointBase (act : ActualClass (ReadWords.dagger (jointRead M xfer cR1 cRv fR O hV hp pDL pAR pL1 pLv pAL pR1
    pRv pDR) BimCat.bimMonoidalDagger)) : Prop where
  wordHom : ∀ {u v : Word (ShoreCharged ⊕ Bool)}
    {g : Matrix (wordTy (baseY ShoreCharged (shoreFine M xfer fR)) v)
      (wordTy (baseY ShoreCharged (shoreFine M xfer fR)) u) ℂ}
    (hg : CodeFamily.Carrier.Hom (wordCar (baseCar (shoreCharged M cR1 cRv) (shoreFine M xfer fR)) u)
      (wordCar (baseCar (shoreCharged M cR1 cRv) (shoreFine M xfer fR)) v) g),
    g ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      ((jointFrameData M xfer cR1 cRv fR positive conj keep roots).palShores u)
      ((jointFrameData M xfer cR1 cRv fR positive conj keep roots).palShores v)
      ((jointFrameData M xfer cR1 cRv fR positive conj keep roots).palCurrents u)
      ((jointFrameData M xfer cR1 cRv fR positive conj keep roots).palCurrents v)
      ((jointFrameData M xfer cR1 cRv fR positive conj keep roots).palChart u)
      ((jointFrameData M xfer cR1 cRv fR positive conj keep roots).palChart v) →
    baseHom (jointMap M xfer cR1 cRv fR O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR hg) ∈ act.actual
  smul : ∀ {t : D.presentation.field.K}, t ≠ 0 → ∀ {u v : Word (ShoreCharged ⊕ Bool)}
    {f : @Quiver.Hom (ReadWords.Words (jointRead M xfer cR1 cRv fR O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR)) _ u v},
    f ∈ act.actual → D.presentation.field.complexEmbedding t • f ∈ act.actual

/-- **The joint actual class has the base memberships.** -/
theorem jointBase_jointAct :
    JointBase M xfer cR1 cRv fR O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots
      (jointAct M xfer cR1 cRv fR O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR C positive conj keep roots finite) :=
  ⟨fun hg mem => jointAct_wordHom M xfer cR1 cRv fR O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots
    hg mem, fun ht => fun hf =>
    jointAct_read_smul M xfer cR1 cRv fR O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots ht hf⟩

section Members

variable (D period)

/-- The word of a left charged letter. -/
abbrev leftWord (n : ℕ) : Word (Letter (FramedCyclicPresentation.localPalette D period)) :=
  .letter (false, baseCurrent D period false n)

/-- The left base currents are additive in the grade. -/
theorem baseCurrent_left_add (a b : ℕ) :
    baseCurrent D period false a + baseCurrent D period false b = baseCurrent D period false (a + b) := by
  simp only [baseCurrent, PlacedMaskedHadamardForm.leftCyclicCharge, Prod.mk_add_mk, Nat.cast_add, add_zero]

/-- The left base current of grade `period - 1` is the negative of that of grade one. -/
theorem baseCurrent_left_pred_neg :
    baseCurrent D period false (period - 1) = -baseCurrent D period false 1 := by
  have hdvd := localPalette_leftOrder_dvd D period
  have hpos : 1 ≤ period := Nat.one_le_iff_ne_zero.mpr (NeZero.ne period)
  simp only [baseCurrent, PlacedMaskedHadamardForm.leftCyclicCharge, Prod.neg_mk, neg_zero, Nat.cast_one]
  congr 1
  rw [Nat.cast_sub hpos, Nat.cast_one, (ZMod.natCast_eq_zero_iff period _).mpr hdvd, zero_sub]

/-- The left base current of grade zero is neutral. -/
theorem baseCurrent_left_zero_neutral :
    (FramedCyclicPresentation.localPalette D period).CurrentNeutral false (baseCurrent D period false 0) := by
  show (baseCurrent D period false 0).1 = 0
  simp [baseCurrent, PlacedMaskedHadamardForm.leftCyclicCharge]

/-- **The coordinate product of two left charged letters** is a member at their pin charts (Theorem 15.11). -/
theorem leftCopy_mem (C : FramedCyclicPresentation D period) (positive : 0 < q) (a b c : ℕ) (hc : a + b = c) :
    (coordinateCopy (C := Fin q))ᴴ ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (Fin.append (shores (leftWord D period a)) (shores (leftWord D period b))) (shores (leftWord D period c))
      (Fin.append (currents (leftWord D period a)) (currents (leftWord D period b))) (currents (leftWord D period c))
      (orderedProductChart (wordPinChart (leftWord D period a)) (wordPinChart (leftWord D period b)))
      (wordPinChart (leftWord D period c)) := by
  have h := productMat_mem_pin (thetaData C positive) false (baseCurrent D period false a)
    (baseCurrent D period false b)
  rw [baseCurrent_left_add, hc, shores_tensor, currents_tensor] at h
  have e : (coordinateCopy (C := Fin q))ᴴ = (Matrix.of fun z xy => if xy.1 = z ∧ xy.2 = z then (1 : ℂ) else 0 :
      Matrix (Fin q) (Fin q × Fin q) ℂ) := by
    refine Matrix.ext fun z xy => ?_
    obtain ⟨x, y⟩ := xy
    simp only [Matrix.conjTranspose_apply, coordinateCopy, Matrix.of_apply]
    by_cases hx : x = z
    · subst hx
      by_cases hy : y = x
      · subst hy; simp
      · simp [hy]
    · simp [hx]
  rw [e]
  exact h

/-- **The unit of a left charged letter of grade zero** is a member at its pin chart. -/
theorem leftUnit_mem :
    onesCol (Fin q) ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (shores (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period)))) (shores (leftWord D period 0))
      (currents (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (currents (leftWord D period 0)) (SymPlGH.Record.Direct.emptyChart q) (wordPinChart (leftWord D period 0)) := by
  have h := unitState_mem_pin (R := FramedCyclicPresentation.localPalette D period) false
    (baseCurrent_left_zero_neutral D period)
  exact h

/-- **The cup of the wire** `𝟙 → V ⊗ Vᵛ` is a member at the pin charts. -/
theorem leftCup_mem (C : FramedCyclicPresentation D period) (positive : 0 < q) :
    (coordinateCopy (C := Fin q) * (CodeFamily.Carrier.onesRow (Fin q))ᴴ) ∈
      (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (shores (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (Fin.append (shores (leftWord D period 1)) (shores (leftWord D period (period - 1))))
      (currents (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (Fin.append (currents (leftWord D period 1)) (currents (leftWord D period (period - 1))))
      (SymPlGH.Record.Direct.emptyChart q)
      (orderedProductChart (wordPinChart (leftWord D period 1)) (wordPinChart (leftWord D period (period - 1)))) := by
  have h := cupMat_mem_pin (thetaData C positive) false (baseCurrent D period false 1)
  rw [← baseCurrent_left_pred_neg, shores_tensor, currents_tensor] at h
  have e : coordinateCopy (C := Fin q) * (CodeFamily.Carrier.onesRow (Fin q))ᴴ =
      (Matrix.of fun yy (_ : Unit) => if yy.1 = yy.2 then (1 : ℂ) else 0 : Matrix (Fin q × Fin q) Unit ℂ) := by
    refine Matrix.ext fun xy u => ?_
    obtain ⟨x, y⟩ := xy
    simp only [Matrix.mul_apply, coordinateCopy, CodeFamily.Carrier.onesRow, Matrix.conjTranspose_apply,
      Matrix.of_apply, star_one, mul_one]
    by_cases hxy : x = y
    · subst hxy
      rw [Finset.sum_eq_single x (fun z _ hz => by simp [Ne.symm hz]) (by simp)]
      simp
    · rw [Finset.sum_eq_zero (fun z _ => by
        by_cases hz : x = z
        · subst hz; simp [Ne.symm hxy]
        · simp [hz])]
      simp [hxy]
  rw [e]
  exact h

/-- **The cap of the wire** `Vᵛ ⊗ V → 𝟙` is a member at the pin charts. -/
theorem leftCap_mem (C : FramedCyclicPresentation D period) (positive : 0 < q)
    (conj : D.presentation.field.K →+* D.presentation.field.K)
    (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a)) :
    (CodeFamily.Carrier.onesRow (Fin q) * (coordinateCopy (C := Fin q))ᴴ) ∈
      (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (Fin.append (shores (leftWord D period (period - 1))) (shores (leftWord D period 1)))
      (shores (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (Fin.append (currents (leftWord D period (period - 1))) (currents (leftWord D period 1)))
      (currents (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (orderedProductChart (wordPinChart (leftWord D period (period - 1))) (wordPinChart (leftWord D period 1)))
      (SymPlGH.Record.Direct.emptyChart q) := by
  have h := local_adjoint C conj keep (cupMat_mem_pin (thetaData C positive) false
    (baseCurrent D period false (period - 1)))
  have hneg : -baseCurrent D period false (period - 1) = baseCurrent D period false 1 := by
    rw [baseCurrent_left_pred_neg, neg_neg]
  rw [hneg, shores_tensor, currents_tensor] at h
  have e : CodeFamily.Carrier.onesRow (Fin q) * (coordinateCopy (C := Fin q))ᴴ =
      ((Matrix.of fun yy (_ : Unit) => if yy.1 = yy.2 then (1 : ℂ) else 0 : Matrix (Fin q × Fin q) Unit ℂ))ᴴ := by
    refine Matrix.ext fun u xy => ?_
    obtain ⟨x, y⟩ := xy
    simp only [Matrix.mul_apply, coordinateCopy, CodeFamily.Carrier.onesRow, Matrix.conjTranspose_apply,
      Matrix.of_apply, one_mul]
    by_cases hxy : x = y
    · subst hxy
      rw [Finset.sum_eq_single x (fun z _ hz => by simp [Ne.symm hz]) (by simp)]
      simp
    · rw [Finset.sum_eq_zero (fun z _ => by
        by_cases hz : x = z
        · subst hz; simp [Ne.symm hxy]
        · simp [hz])]
      simp [hxy]
  rw [e]
  exact h

end Members

section Scalars

include roots in
/-- **A square root of a positive integer at most `q` is read by a nonzero element of the field.** -/
theorem exists_root_sqrt {n : ℕ} (hn : n ≤ q) (hpos : 0 < n) :
    ∃ t : D.presentation.field.K, t ≠ 0 ∧ D.presentation.field.complexEmbedding t = ((Real.sqrt n : ℝ) : ℂ) := by
  obtain ⟨t, ht⟩ := roots n hn
  refine ⟨t, fun h0 => ?_, ht⟩
  rw [h0, map_zero] at ht
  have hs : (0 : ℝ) < Real.sqrt n := Real.sqrt_pos.mpr (by exact_mod_cast hpos)
  have : ((Real.sqrt n : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  exact this ht.symm

include M roots in
/-- **The scale `c = |S|^(1/2)` of the chart unit is read by a nonzero element of the field.** -/
theorem exists_root_chartUnitScale :
    ∃ t : D.presentation.field.K, t ≠ 0 ∧
      D.presentation.field.complexEmbedding t = chartUnitScale (Fin q) pair.rightSupport := by
  rw [chartUnitScale_eq S.charts.right]
  refine exists_root_sqrt roots ?_ (Finset.card_pos.mpr (Finset.nonempty_coe_sort.mp ‹_›))
  have h := Finset.card_le_univ pair.rightSupport
  rwa [Fintype.card_fin] at h

include M roots in
/-- **The square root `h_R^(1/2)` of the number of right classes is read by a nonzero element of the field.** -/
theorem exists_root_shoreCW :
    ∃ t : D.presentation.field.K, t ≠ 0 ∧
      D.presentation.field.complexEmbedding t = OddSupportPair.ShoreMatrices.shoreCW (pair := pair) := by
  refine exists_root_sqrt roots ?_ (Fintype.card_pos_iff.mpr ⟨S.charts.right.referenceClass⟩)
  rw [Fintype.card_fin, Fintype.card_fin]
  exact Nat.div_le_self _ _

end Scalars

section FineMembers

include xfer conj keep in
/-- **The coordinate product of `D_L`** is a member at the fine chart (Theorem 15.11 and Lemma 15.16): the
adjoint of the copy of the fine family, transferred to the local palette. -/
theorem leftFineCopy_mem :
    (coordinateCopy (C := pair.rightSupport))ᴴ ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (Fin.append (shores (leftHostAL M).word) (shores (leftHostAL M).word)) (shores (leftHostAL M).word)
      (Fin.append (currents (leftHostAL M).word) (currents (leftHostAL M).word)) (currents (leftHostAL M).word)
      (orderedProductChart (wordPinChart (leftHostAL M).word * fineIncidence S.charts.right)
        (wordPinChart (leftHostAL M).word * fineIncidence S.charts.right))
      (wordPinChart (leftHostAL M).word * fineIncidence S.charts.right) := by
  have h := M.family.copy false
  rw [M.family_chart, M.family_shore, append_zero_currents'] at h
  have h' := local_adjoint C conj keep (fineToLocal_zero xfer h)
  have hc2 : Fin.append (currents (leftHostAL M).word) (currents (leftHostAL M).word) =
      (0 : Fin 2 → (FramedCyclicPresentation.localPalette D period).PortCurrent) := by
    rw [leftHostAL_currents M]
    exact append_zero_currents' 1 1
  rw [hc2, leftHostAL_currents M]
  exact h'

include roots in
/-- **The unit of `D_L`** is a member at the fine chart: the unit of `A_L` read through the fine incidence, with the
scale `h_R^(-1/2)` of the classes. -/
theorem leftFineUnit_mem :
    onesCol pair.rightSupport ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (shores (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period)))) (shores (leftHostAL M).word)
      (currents (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (currents (leftHostAL M).word) (SymPlGH.Record.Direct.emptyChart q)
      (wordPinChart (leftHostAL M).word * fineIncidence S.charts.right) := by
  obtain ⟨t, ht, rt⟩ := exists_root_shoreCW M roots
  have hs := currentCodeMapBank_read_smul (inv_ne_zero ht) (leftUnit_mem D period)
  have e : fineIncidence S.charts.right * onesCol pair.rightSupport * (1 : Matrix Unit Unit ℂ)ᴴ =
      D.presentation.field.complexEmbedding t⁻¹ • onesCol (Fin q) := by
    rw [Matrix.conjTranspose_one, Matrix.mul_one, map_inv₀, rt]
    ext x u
    simp only [Matrix.mul_apply, fineIncidence_apply, onesCol, Matrix.of_apply, mul_one, Matrix.smul_apply,
      smul_eq_mul]
    rw [Finset.sum_ite_eq]
    simp only [Finset.mem_univ, ite_true, hadamardClassScale, OddSupportPair.ShoreMatrices.shoreCW]
    push_cast
    ring
  have h2 := ((FramedCyclicPresentation.localPalette D period).currentCodeMapBank_rechart
    (SymPlGH.Record.Direct.emptyChart q) (wordPinChart (leftHostAL M).word) 1 (fineIncidence S.charts.right)
    (onesCol pair.rightSupport)).mpr (by rw [e]; exact hs)
  rwa [Matrix.mul_one] at h2

end FineMembers


section FieldsBase

open OddSupportPair.ShoreMatrices

variable {M xfer cR1 cRv fR O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots}
  {act : ActualClass (ReadWords.dagger (jointRead M xfer cR1 cRv fR O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR) BimCat.bimMonoidalDagger)}

/-- **The unit of `N = F(A_L)` is actual** (Lemma 15.16): the opened unit of ones. -/
theorem JointBase.rangeActual_Nunit (hb : JointBase M xfer cR1 cRv fR O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots act) :
    RangeActual act
      (rangeUnit _) (rangeBase _ (.letter (Sum.inl ShoreCharged.AL))) (M.shoreN O hV hp pAL).unit := by
  have h := hb.wordHom (u := .empty) (v := .letter (Sum.inl ShoreCharged.AL)) (hom_onesCol M.AL M.AL_rowUnit) (leftUnit_mem D period)
  have e : (M.shoreN O hV hp pAL).unit =
      (unitCarrierIso O.res hV hp (passesCarrier_unitC O.res hV hp)).hom ≫
        carrierHom O.res hV hp (hom_onesCol M.AL M.AL_rowUnit) (passesCarrier_unitC O.res hV hp) pAL :=
    letterUnit_eq O.res M.AL coordinateCopy_specialDaggerFrobenius hV hp
      (Carrier.hom_copy_of_carrierMagic M.AL M.AL_magic) (hom_onesCol M.AL M.AL_rowUnit) pAL
      (passesCarrier_unitC O.res hV hp)
  exact RangeActual.ofBase (baseHom_mem_of_eq _ (e.trans (jointMap_empty_letter M xfer cR1 cRv fR O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR
    (c := Sum.inl ShoreCharged.AL) (hom_onesCol M.AL M.AL_rowUnit)).symm) h)

/-- **The right action of `N` on the wire is actual**: the opening of the pointwise product `V ⊗ A_L → V`. -/
theorem JointBase.rangeActual_rW (hb : JointBase M xfer cR1 cRv fR O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots act) :
    RangeActual act
      (rangeTensor _ (rangeBase _ (.letter (Sum.inl ShoreCharged.V))) (rangeBase _ (.letter (Sum.inl ShoreCharged.AL))))
      (rangeBase _ (.letter (Sum.inl ShoreCharged.V))) (M.shoreRW O hV hp pL1 pAL) := by
  refine RangeActual.ofBase_tensor ?_
  have h := hb.wordHom (u := .tensor (.letter (Sum.inl ShoreCharged.V)) (.letter (Sum.inl ShoreCharged.AL)))
    (v := .letter (Sum.inl ShoreCharged.V)) M.rightAct_hom (leftCopy_mem D period C positive 1 0 1 rfl)
  exact baseHom_mem_of_eq _ (jointMap_letters_letter M xfer cR1 cRv fR O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (a := Sum.inl ShoreCharged.V)
    (b := Sum.inl ShoreCharged.AL) (c := Sum.inl ShoreCharged.V) M.rightAct_hom).symm h

/-- **The left action of `N` on the wire is actual**: the opening of the pointwise product `A_L ⊗ V → V`. -/
theorem JointBase.rangeActual_lamW (hb : JointBase M xfer cR1 cRv fR O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots act) :
    RangeActual act
      (rangeTensor _ (rangeBase _ (.letter (Sum.inl ShoreCharged.AL))) (rangeBase _ (.letter (Sum.inl ShoreCharged.V))))
      (rangeBase _ (.letter (Sum.inl ShoreCharged.V))) (M.shoreLamW O hV hp pL1 pAL) := by
  refine RangeActual.ofBase_tensor ?_
  have h := hb.wordHom (u := .tensor (.letter (Sum.inl ShoreCharged.AL)) (.letter (Sum.inl ShoreCharged.V)))
    (v := .letter (Sum.inl ShoreCharged.V)) M.leftAct_hom (leftCopy_mem D period C positive 0 1 1 rfl)
  exact baseHom_mem_of_eq _ (jointMap_letters_letter M xfer cR1 cRv fR O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (a := Sum.inl ShoreCharged.AL)
    (b := Sum.inl ShoreCharged.V) (c := Sum.inl ShoreCharged.V) M.leftAct_hom).symm h

/-- **The opened cap of the wire is actual** (Lemma 15.16). -/
theorem JointBase.rangeActual_carrierEv (hb : JointBase M xfer cR1 cRv fR O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots act) :
    RangeActual act
      (rangeTensor _ (rangeBase _ (.letter (Sum.inl ShoreCharged.Vd))) (rangeBase _ (.letter (Sum.inl ShoreCharged.V))))
      (rangeUnit _)
      (carrierEv O.res hV hp M.L1 M.Lv M.cap_hom pL1 pLv (passesCarrier_unitC O.res hV hp)
        (passesCarrier_tensor O.res hV hp _ _ pLv pL1)) := by
  refine RangeActual.ofBase_tensor ?_
  have h := hb.wordHom (u := .tensor (.letter (Sum.inl ShoreCharged.Vd)) (.letter (Sum.inl ShoreCharged.V))) (v := .empty)
    M.cap_hom (leftCap_mem D period C positive conj keep)
  exact baseHom_mem_of_eq _ (jointMap_letters_empty M xfer cR1 cRv fR O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (a := Sum.inl ShoreCharged.Vd)
    (b := Sum.inl ShoreCharged.V) M.cap_hom).symm h

/-- **The opened cup of the wire is actual** (Lemma 15.16). -/
theorem JointBase.rangeActual_carrierCoev (hb : JointBase M xfer cR1 cRv fR O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots act) :
    RangeActual act
      (rangeUnit _)
      (rangeTensor _ (rangeBase _ (.letter (Sum.inl ShoreCharged.V))) (rangeBase _ (.letter (Sum.inl ShoreCharged.Vd))))
      (carrierCoev O.res hV hp M.L1 M.Lv M.cup_hom pL1 pLv (passesCarrier_unitC O.res hV hp)
        (passesCarrier_tensor O.res hV hp _ _ pL1 pLv)) := by
  refine RangeActual.toBase_tensor ?_
  have h := hb.wordHom (u := .empty) (v := .tensor (.letter (Sum.inl ShoreCharged.V)) (.letter (Sum.inl ShoreCharged.Vd)))
    M.cup_hom (leftCup_mem D period C positive)
  exact baseHom_mem_of_eq _ (jointMap_empty_letters M xfer cR1 cRv fR O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (a := Sum.inl ShoreCharged.V)
    (b := Sum.inl ShoreCharged.Vd) M.cup_hom).symm h


variable (i : Fin (O.n + 2)) (hi : O.sort i = true)

/-- **The unit of `calA = F(D_L)` is actual**: the opened unit of ones. -/
theorem JointBase.rangeActual_cAunit (hb : JointBase M xfer cR1 cRv fR O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots act) :
    RangeActual act
      (rangeUnit _) (rangeBase _ (.letter (Sum.inr false))) (M.shoreHost O hV hp i pDL pAR pL1 pLv hi).cA.unit := by
  have h := hb.wordHom (u := .empty) (v := .letter (Sum.inr false)) (hom_onesCol M.DL M.DL_rowUnit) (leftFineUnit_mem M roots)
  have e : (M.shoreHost O hV hp i pDL pAR pL1 pLv hi).cA.unit =
      (unitCarrierIso O.res hV hp (passesCarrier_unitC O.res hV hp)).hom ≫
        carrierHom O.res hV hp (hom_onesCol M.DL M.DL_rowUnit) (passesCarrier_unitC O.res hV hp) pDL :=
    letterUnit_eq O.res M.DL coordinateCopy_specialDaggerFrobenius hV hp
      (Carrier.hom_copy_of_carrierMagic M.DL M.DL_magic) (hom_onesCol M.DL M.DL_rowUnit) pDL
      (passesCarrier_unitC O.res hV hp)
  exact RangeActual.ofBase (baseHom_mem_of_eq _ (e.trans (jointMap_empty_letter M xfer cR1 cRv fR O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR
    (c := Sum.inr false) (hom_onesCol M.DL M.DL_rowUnit)).symm) h)

/-- **The product of `calA = F(D_L)` is actual**: the opened coordinate product. -/
theorem JointBase.rangeActual_cAmul (hb : JointBase M xfer cR1 cRv fR O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots act) :
    RangeActual act
      (rangeTensor _ (rangeBase _ (.letter (Sum.inr false))) (rangeBase _ (.letter (Sum.inr false))))
      (rangeBase _ (.letter (Sum.inr false))) (M.shoreHost O hV hp i pDL pAR pL1 pLv hi).cA.mul := by
  refine RangeActual.ofBase_tensor ?_
  have h := hb.wordHom (u := .tensor (.letter (Sum.inr false)) (.letter (Sum.inr false))) (v := .letter (Sum.inr false))
    (Carrier.hom_copy_of_carrierMagic M.DL M.DL_magic) (leftFineCopy_mem M xfer conj keep)
  have e : (M.shoreHost O hV hp i pDL pAR pL1 pLv hi).cA.mul =
      (carrierTensorIso O.res M.DL M.DL hV hp pDL pDL (passesCarrier_tensor O.res hV hp _ _ pDL pDL)).hom ≫
        carrierHom O.res hV hp (Carrier.hom_copy_of_carrierMagic M.DL M.DL_magic)
          (passesCarrier_tensor O.res hV hp _ _ pDL pDL) pDL :=
    letterMul_eq O.res M.DL coordinateCopy_specialDaggerFrobenius hV hp
      (Carrier.hom_copy_of_carrierMagic M.DL M.DL_magic) (hom_onesCol M.DL M.DL_rowUnit) pDL
      (passesCarrier_tensor O.res hV hp _ _ pDL pDL)
  exact baseHom_mem_of_eq _ (e.trans (jointMap_letters_letter M xfer cR1 cRv fR O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (a := Sum.inr false) (b := Sum.inr false)
    (c := Sum.inr false) (Carrier.hom_copy_of_carrierMagic M.DL M.DL_magic)).symm) h


end FieldsBase

section Fields

open OddSupportPair.ShoreMatrices

/-- Nunit at the joint actual class. -/
theorem rangeActual_Nunit :
    RangeActual (jointAct M xfer cR1 cRv fR O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR C positive conj keep roots finite)
      (rangeUnit _) (rangeBase _ (.letter (Sum.inl ShoreCharged.AL))) (M.shoreN O hV hp pAL).unit :=
  (jointBase_jointAct M xfer cR1 cRv fR O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots).rangeActual_Nunit

/-- rW at the joint actual class. -/
theorem rangeActual_rW :
    RangeActual (jointAct M xfer cR1 cRv fR O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR C positive conj keep roots finite)
      (rangeTensor _ (rangeBase _ (.letter (Sum.inl ShoreCharged.V))) (rangeBase _ (.letter (Sum.inl ShoreCharged.AL))))
      (rangeBase _ (.letter (Sum.inl ShoreCharged.V))) (M.shoreRW O hV hp pL1 pAL) :=
  (jointBase_jointAct M xfer cR1 cRv fR O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots).rangeActual_rW

/-- lamW at the joint actual class. -/
theorem rangeActual_lamW :
    RangeActual (jointAct M xfer cR1 cRv fR O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR C positive conj keep roots finite)
      (rangeTensor _ (rangeBase _ (.letter (Sum.inl ShoreCharged.AL))) (rangeBase _ (.letter (Sum.inl ShoreCharged.V))))
      (rangeBase _ (.letter (Sum.inl ShoreCharged.V))) (M.shoreLamW O hV hp pL1 pAL) :=
  (jointBase_jointAct M xfer cR1 cRv fR O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots).rangeActual_lamW

/-- carrierEv at the joint actual class. -/
theorem rangeActual_carrierEv :
    RangeActual (jointAct M xfer cR1 cRv fR O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR C positive conj keep roots finite)
      (rangeTensor _ (rangeBase _ (.letter (Sum.inl ShoreCharged.Vd))) (rangeBase _ (.letter (Sum.inl ShoreCharged.V))))
      (rangeUnit _)
      (carrierEv O.res hV hp M.L1 M.Lv M.cap_hom pL1 pLv (passesCarrier_unitC O.res hV hp)
        (passesCarrier_tensor O.res hV hp _ _ pLv pL1)) :=
  (jointBase_jointAct M xfer cR1 cRv fR O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots).rangeActual_carrierEv

/-- carrierCoev at the joint actual class. -/
theorem rangeActual_carrierCoev :
    RangeActual (jointAct M xfer cR1 cRv fR O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR C positive conj keep roots finite)
      (rangeUnit _)
      (rangeTensor _ (rangeBase _ (.letter (Sum.inl ShoreCharged.V))) (rangeBase _ (.letter (Sum.inl ShoreCharged.Vd))))
      (carrierCoev O.res hV hp M.L1 M.Lv M.cup_hom pL1 pLv (passesCarrier_unitC O.res hV hp)
        (passesCarrier_tensor O.res hV hp _ _ pL1 pLv)) :=
  (jointBase_jointAct M xfer cR1 cRv fR O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots).rangeActual_carrierCoev


variable (i : Fin (O.n + 2)) (hi : O.sort i = true)

/-- cAunit at the joint actual class. -/
theorem rangeActual_cAunit :
    RangeActual (jointAct M xfer cR1 cRv fR O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR C positive conj keep roots finite)
      (rangeUnit _) (rangeBase _ (.letter (Sum.inr false))) (M.shoreHost O hV hp i pDL pAR pL1 pLv hi).cA.unit :=
  (jointBase_jointAct M xfer cR1 cRv fR O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots).rangeActual_cAunit i hi

/-- cAmul at the joint actual class. -/
theorem rangeActual_cAmul :
    RangeActual (jointAct M xfer cR1 cRv fR O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR C positive conj keep roots finite)
      (rangeTensor _ (rangeBase _ (.letter (Sum.inr false))) (rangeBase _ (.letter (Sum.inr false))))
      (rangeBase _ (.letter (Sum.inr false))) (M.shoreHost O hV hp i pDL pAR pL1 pLv hi).cA.mul :=
  (jointBase_jointAct M xfer cR1 cRv fR O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots).rangeActual_cAmul i hi
end Fields

end SymPlGH.Evaluation.Odd.Record
