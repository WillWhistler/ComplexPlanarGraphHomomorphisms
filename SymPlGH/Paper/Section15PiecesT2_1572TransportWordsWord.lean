module

public import SymPlGH.Paper.Section15PiecesT2_1572TransportWordsData

/-!
# Lemma 15.75 (T2): the lift of a word with its passages, and the maps of the lifts of words

* `LiftDatum.ofWord U`: **the product over `𝒩` of the lifts of a word `U` with its passages, passed by the lifts**
  (`PassDatum.ofWord` with its passages through the bundles, letter by letter);
* `wordPassed_iff_datumPassed`: the passage field of a map of the lifts of words (`IsWordLiftMap`) is the passage
  field of `IsDatumLiftMap` at the lifts of the words;
* `isDatumLiftMap_of_isWordLiftMap`, `isWordLiftMap_of_isDatumLiftMap`: a map of the lifts of words is a map of the lifts
  with their passages, and conversely for a realisable one.

Paper: Lemma 15.75, the proof (maps of the lifts between products over `𝒩` of lifts); Lemmas 15.67, 15.71.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure SymPlGH.Even.Record
open SymPlGH.Evaluation.Odd.Codes (placeSlice)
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
  (lxfer : LocalToFine D period M.X hl hr)
  {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Fp" => jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "ZA" => zeroAlgPairBundle M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "V₀" => doubledCarrier M xfer roots conj keep positive d lxfer hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "bc" => bundleJointCarrier lxfer (partCFamily M xfer roots conj keep positive d hpc)

local notation "DW" => strType q [false, true]

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

open SymPlGH.Paper.Section15Steps.StrandPass

set_option quotPrecheck false in
set_option hygiene false in
local notation "ρD" Z:max => bundlePassB M xfer roots conj keep positive d Z [false, true]

/-- **The lift of a word of bundles with its passages, passed by the lifts** (Lemma 15.75, the proof: the products
over `𝒩` of lifts pass the doubled wire and the lifts letter by letter). -/
def LiftDatum.ofWord (U : List (LiftObj M xfer roots conj keep positive d hpc)) :
    LiftDatum M xfer roots conj keep positive d lxfer hpc R where
  toPassDatum := PassDatum.ofWord M xfer roots conj keep positive d lxfer hpc R U
  hom := by
    change SymPlGH.Evaluation.Odd.Codes.FrobCodeFamily.Carrier.Hom
      ((liftWordCarrier M xfer roots conj keep positive d lxfer hpc U).tensor (V₀))
      ((V₀).tensor (liftWordCarrier M xfer roots conj keep positive d lxfer hpc U)) (wordDWPass U)
    rw [wordDWPass_eq_liftWordPassDW]
    exact liftWordPassDW_jointHom M xfer roots conj keep positive d lxfer hpc U
  cross Z := wordZCross M xfer roots conj keep positive d hpc U Z
  cross_iso Z := (wordZCross_unitary M xfer roots conj keep positive d lxfer hpc U Z).1
  cross_coiso Z := (wordZCross_unitary M xfer roots conj keep positive d lxfer hpc U Z).2
  nat := word_chartNatural M xfer roots conj keep positive d lxfer hpc U
  crossHom Z := frobHom_conjTranspose_of_unitary (wordZCross_unitary M xfer roots conj keep positive d lxfer hpc U Z)
    (wordZCross_jointHom M xfer roots conj keep positive d lxfer hpc U Z)
  yb Z := (yb_iff_passed (wordDWPass U) (wordZCross_unitary M xfer roots conj keep positive d lxfer hpc U Z)
    (bundlePassB_unitary M xfer roots conj keep positive d Z [false, true])).mpr
    (word_dwPassed M xfer roots conj keep positive d lxfer hpc Z U)

/-! ### The passage field of a map of the lifts of words -/

section Bridge

variable (Z : LiftObj M xfer roots conj keep positive d hpc)

/-- The coordinates of the lifts of `U Z`, split. -/
def splitRight (U : List (LiftObj M xfer roots conj keep positive d hpc)) :
    liftL M xfer roots conj keep positive d hpc k (U ++ [Z]) ≃
      (Fin k × wordL M xfer roots conj keep positive d hpc U) × Z.L :=
  (liftAppend M xfer roots conj keep positive d hpc U [Z]).trans
    (Equiv.prodCongr (Equiv.refl _) (singleWordEquiv M xfer roots conj keep positive d hpc Z).symm)

/-- The coordinates of the lifts of `Z U`, split. -/
def splitLeft (U : List (LiftObj M xfer roots conj keep positive d hpc)) :
    liftL M xfer roots conj keep positive d hpc k ([Z] ++ U) ≃
      (Fin k × Z.L) × wordL M xfer roots conj keep positive d hpc U :=
  (liftAppend M xfer roots conj keep positive d hpc [Z] U).trans
    (Equiv.prodCongr (Equiv.prodCongr (Equiv.refl _)
      (singleWordEquiv M xfer roots conj keep positive d hpc Z).symm) (Equiv.refl _))

theorem liftWordCross_single_eq_datumCross (U : List (LiftObj M xfer roots conj keep positive d hpc)) :
    liftWordCross M xfer roots conj keep positive d hpc (k := k) U [Z] =
      (((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ wordZCross M xfer roots conj keep positive d hpc U Z).submatrix
        (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _)).submatrix
        (splitLeft M xfer roots conj keep positive d hpc Z U) (splitRight M xfer roots conj keep positive d hpc Z U) := by
  ext ⟨a, z, u⟩ ⟨b, w'⟩
  simp [liftWordCross, wordZCross, reindexZ, splitLeft, splitRight, liftAppend,
    wordAppend, singleWordEquiv, Matrix.kroneckerMap_apply, Equiv.symm_apply_apply]
  all_goals first | rfl | (left; rfl)

theorem liftWordProd_one_single_eq (U U' : List (LiftObj M xfer roots conj keep positive d hpc))
    (g : Matrix (liftL M xfer roots conj keep positive d hpc k U') (liftL M xfer roots conj keep positive d hpc k U) ℂ) :
    liftWordProd M xfer roots conj keep positive d lxfer hpc R g
        (1 : Matrix (liftL M xfer roots conj keep positive d hpc k [Z]) (liftL M xfer roots conj keep positive d hpc k [Z]) ℂ) =
      (g ⊗ₖ (1 : Matrix Z.L Z.L ℂ)).submatrix (splitRight M xfer roots conj keep positive d hpc Z U')
        (splitRight M xfer roots conj keep positive d hpc Z U) := by
  unfold liftWordProd
  rw [carriedPast_one, Matrix.mul_one]
  ext ⟨a, w⟩ ⟨b, w'⟩
  simp [splitRight, liftAppend, singleWordEquiv, Matrix.kroneckerMap_apply, Matrix.one_apply]

theorem liftWordProd_single_one_eq (U U' : List (LiftObj M xfer roots conj keep positive d hpc))
    (g : Matrix (liftL M xfer roots conj keep positive d hpc k U') (liftL M xfer roots conj keep positive d hpc k U) ℂ) :
    liftWordProd M xfer roots conj keep positive d lxfer hpc R
        (1 : Matrix (liftL M xfer roots conj keep positive d hpc k [Z]) (liftL M xfer roots conj keep positive d hpc k [Z]) ℂ) g =
      (carriedPast M xfer roots conj keep positive d lxfer hpc R (bc Z) g).submatrix
        (splitLeft M xfer roots conj keep positive d hpc Z U') (splitLeft M xfer roots conj keep positive d hpc Z U) := by
  rw [liftWordProd_single_left, carriedPast_eq_passOver]
  ext ⟨a, z, u⟩ ⟨b, z', u'⟩
  simp [splitLeft, liftAppend, wordAppend, singleWordEquiv]
  all_goals first | rfl | (left; rfl)

/-- **The passage field of a map of the lifts of words is that of the lifts with their passages.** -/
theorem wordPassed_iff_datumPassed {U U' : List (LiftObj M xfer roots conj keep positive d hpc)}
    (g : Matrix (liftL M xfer roots conj keep positive d hpc k U') (liftL M xfer roots conj keep positive d hpc k U) ℂ) :
    liftWordCross M xfer roots conj keep positive d hpc (k := k) U' [Z] *
          liftWordProd M xfer roots conj keep positive d lxfer hpc R g
            (1 : Matrix (liftL M xfer roots conj keep positive d hpc k [Z]) (liftL M xfer roots conj keep positive d hpc k [Z]) ℂ) =
        liftWordProd M xfer roots conj keep positive d lxfer hpc R
            (1 : Matrix (liftL M xfer roots conj keep positive d hpc k [Z]) (liftL M xfer roots conj keep positive d hpc k [Z]) ℂ) g *
          liftWordCross M xfer roots conj keep positive d hpc U [Z] ↔
      ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ wordZCross M xfer roots conj keep positive d hpc U' Z).submatrix
          (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) * (g ⊗ₖ (1 : Matrix Z.L Z.L ℂ)) =
        carriedPast M xfer roots conj keep positive d lxfer hpc R (bc Z) g *
          ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ wordZCross M xfer roots conj keep positive d hpc U Z).submatrix
            (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) := by
  rw [liftWordCross_single_eq_datumCross M xfer roots conj keep positive d hpc Z U',
    liftWordCross_single_eq_datumCross M xfer roots conj keep positive d hpc Z U,
    liftWordProd_one_single_eq, liftWordProd_single_one_eq, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
  constructor
  · intro h
    have h' := congrArg (fun T => T.submatrix (splitLeft M xfer roots conj keep positive d hpc Z U').symm
      (splitRight M xfer roots conj keep positive d hpc Z U).symm) h
    simpa using h'
  · intro h
    rw [h]

variable {M xfer roots conj keep positive d lxfer hpc R}

/-- **A map of the lifts of words is a map of the lifts with their passages.** -/
theorem isDatumLiftMap_of_isWordLiftMap (hper : 2 < period) {U U' : List (LiftObj M xfer roots conj keep positive d hpc)}
    {g : Matrix (liftL M xfer roots conj keep positive d hpc k U') (liftL M xfer roots conj keep positive d hpc k U) ℂ}
    (hg : IsWordLiftMap M xfer roots conj keep positive d lxfer hpc hper R g) :
    IsDatumLiftMap (LiftDatum.ofWord M xfer roots conj keep positive d lxfer hpc R U).toTransportDatum
      (LiftDatum.ofWord M xfer roots conj keep positive d lxfer hpc R U').toTransportDatum g :=
  ⟨hg.2.1, hg.2.2.1, fun Z => (wordPassed_iff_datumPassed M xfer roots conj keep positive d lxfer hpc R Z g).mp
    (hg.2.2.2 Z)⟩

/-- **A realisable map of the lifts with their passages, at words, is a map of the lifts of words.** -/
theorem isWordLiftMap_of_isDatumLiftMap (hper : 2 < period) {U U' : List (LiftObj M xfer roots conj keep positive d hpc)}
    {g : Matrix (liftL M xfer roots conj keep positive d hpc k U') (liftL M xfer roots conj keep positive d hpc k U) ℂ}
    (hR : WordRealisable M xfer roots conj keep positive d lxfer hpc hper R g)
    (hg : IsDatumLiftMap (LiftDatum.ofWord M xfer roots conj keep positive d lxfer hpc R U).toTransportDatum
      (LiftDatum.ofWord M xfer roots conj keep positive d lxfer hpc R U').toTransportDatum g) :
    IsWordLiftMap M xfer roots conj keep positive d lxfer hpc hper R g :=
  ⟨hR, hg.left, hg.right, fun Z => (wordPassed_iff_datumPassed M xfer roots conj keep positive d lxfer hpc R Z g).mpr
    (hg.passed Z)⟩

end Bridge

end SymPlGH.Paper.Section15Steps
