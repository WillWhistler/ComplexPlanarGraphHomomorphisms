module

public import SymPlGH.Evaluation.Odd.Record.Shore.ShoreFamLeftPairs
public import SymPlGH.Evaluation.Odd.Fine.BaseWordTwist
public import SymPlGH.Evaluation.Odd.Chains.WordCasts
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation

/-!
# The transports to the cell of the actual maps of a left shore are actual over the whole bank (Lemmas 15.17 and 13.27)

Lemma 15.17 and Lemma 13.27 (the slot action `α_g` on the frame and the passages): the transport
`τ f = U f U*` of a supported actual map of words in the wire of the family to the cell words is, on the ranges of the
cell, the slot conjugate of the transport of `f` to the base words.

At a full corner (`V Vᴴ = 1`), for a slot permutation `g`:

* `cellWireBase`, `famWireBase`, `cellWireBase_eq`: the base words of a word in the wire at the cell and in the family,
  equal letter by letter;
* `cellLetterBridge`, `cellWireBridge`: the slot actions on the base words, from the base word of the family to that of
  the cell;
* `cellLetter_J`, `cellWire_J`: the isometries of the cell words and of the family words into their base words are
  intertwined by the twisted unitaries of the words and the slot actions on the base words;
* `cellWire_bridge`: the slot action from the base word of the family to that of the cell is the slot action on the
  base word of the cell after the comparison of the two base words;
* `rangeLetterFull`: a range letter over the members opened by the slots before the last two is a range letter over
  the whole bank;
* `famWire_actual`: **the transport `τ f` of a supported actual map `f` of the family is range-actual over the whole
  bank** on the ranges of the cell words;
* `famLeft_cellActual`: at the left shore at the slot `j`, **the padded transport of `τ f` is actual over the whole
  bank** for every supported actual map `f` of the family.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed
open scoped Kronecker

section Chase

variable {α β γ δ α' β' γ' δ' : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ] [Fintype α'] [Fintype β']
  [Fintype γ'] [Fintype δ'] [DecidableEq γ] [DecidableEq γ'] [DecidableEq δ] [DecidableEq δ']

/-- **The conjugation of a transported map, read on the base words**: from the intertwining of the isometries of the
words (`hJ`, `hJ'`), the slot actions after the comparisons of the base words (`hB`, `hB'`) and the unitarity of the
comparisons. -/
theorem transport_chase {mJ : Matrix γ α ℂ} {U : Matrix α β ℂ} {X : Matrix δ β ℂ} {CB : Matrix γ δ ℂ}
    {E : Matrix δ γ ℂ} {BT : Matrix γ γ ℂ} {mJ' : Matrix γ' α' ℂ} {U' : Matrix α' β' ℂ} {X' : Matrix δ' β' ℂ}
    {CB' : Matrix γ' δ' ℂ} {E' : Matrix δ' γ' ℂ} {BT' : Matrix γ' γ' ℂ} (G : Matrix δ' δ ℂ)
    (hJ : CB * X = mJ * U) (hJ' : CB' * X' = mJ' * U') (hB : CB * E = BT) (hB' : CB' * E' = BT')
    (hE : E * Eᴴ = 1) (hE' : E' * E'ᴴ = 1) :
    mJ' * (U' * (X'ᴴ * (G * (X * (Uᴴ * mJᴴ))))) = BT' * (E'ᴴ * (X' * (X'ᴴ * (G * (X * (Xᴴ * (E * BTᴴ))))))) := by
  have l1 : mJ' * U' = CB' * X' := hJ'.symm
  have l2 : Uᴴ * mJᴴ = Xᴴ * CBᴴ := by
    rw [← conjTranspose_mul, ← conjTranspose_mul, hJ]
  have r1 : BT' * E'ᴴ = CB' := by
    rw [← hB', Matrix.mul_assoc, hE', Matrix.mul_one]
  have r2 : E * BTᴴ = CBᴴ := by
    rw [← hB, conjTranspose_mul, ← Matrix.mul_assoc, hE, Matrix.one_mul]
  calc mJ' * (U' * (X'ᴴ * (G * (X * (Uᴴ * mJᴴ))))) = (mJ' * U') * X'ᴴ * G * X * (Uᴴ * mJᴴ) := by
        simp only [Matrix.mul_assoc]
    _ = (BT' * E'ᴴ) * X' * X'ᴴ * G * X * Xᴴ * (E * BTᴴ) := by
        rw [l1, l2, r1, r2]
        simp only [Matrix.mul_assoc]
    _ = _ := by simp only [Matrix.mul_assoc]

/-- The matrix of the adjoint of a bimodule map is the adjoint matrix. -/
theorem mat_bimDagger_adjoint {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} {X Y : BimCat F}
    (f : X ⟶ Y) : BimCat.mat (BimCat.bimMonoidalDagger.adjoint f) = (BimCat.mat f)ᴴ :=
  rfl

end Chase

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
  (l₀ : Fin (M.outerFamily.slotCount O.sort false))
  (hl₀ : M.outerFamily.slotAt O.sort false l₀ = Fin.castSucc (Fin.last O.n))
  (r₀ : Fin (M.outerFamily.slotCount O.sort true))
  (hr₀ : M.outerFamily.slotAt O.sort true r₀ = Fin.last (O.n + 1))
  (hw : M.w ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (shores (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (shores (leftWord D period 1))
      (currents (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (currents (leftWord D period 1)) (SymPlGH.Record.Direct.emptyChart q) (wordPinChart (leftWord D period 1)))
  (h_vv : V * Vᴴ = 1)

local notation "Fm" => M.pairFam O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv

local notation "Act" => pairAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots C finite

set_option quotPrecheck false in
local notation "Shc" => (pairPreCell M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR l₀ r₀).toShores

local notation "Corec" =>
  cellChainCore M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw

local notation "rlc" =>
  cellRange M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw

local notation "rlf" => famRangeM M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw

local notation "jread" => jointRead M xfer (mirrorR1 M) (mirrorRv M) (rightFine M xfer) O hV hp pDL pAR pL1 pLv pAL
  pR1 pRv pDR

local notation "Pc" => baseCar (shoreCharged M (mirrorR1 M) (mirrorRv M)) (shoreFine M xfer (rightFine M xfer))

local notation "passc" => Fine.passesCarrier_word O.res hV hp _
  (jointPass M xfer (mirrorR1 M) (mirrorRv M) (rightFine M xfer) O pDL pAR pL1 pLv pAL pR1 pRv pDR)

local notation "Bc" => baseFrameBank (shoreCharged M (mirrorR1 M) (mirrorRv M)) (shoreFine M xfer (rightFine M xfer))
  xfer C positive conj keep roots finite O.sort

local notation "fullc" => Fine.frameAct O.res hV hp (Pc) (passc) (Bc)

local notation "actc" => cellOpenedAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots C finite

variable (c₀ : Fin (M.pairFam O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv).hL ×
  Fin (M.pairFam O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv).hR)

open scoped Notation.Ext

/-- The base word of a word in the wire at the cell. -/
abbrev cellWireBase (T : List Bool) : Word (ShoreCharged ⊕ Bool) :=
  ReadWords.baseWord (fun a => (rlc a).base) ((Corec).wordObj T)

/-- The base word of a word in the wire of the family. -/
abbrev famWireBase (T : List Bool) : Word (ShoreCharged ⊕ Bool) :=
  ReadWords.baseWord (Sum.elim (fun a => (rlf a).base) ReadWords.ProjLetter.base) ((Ext).wordObj T)

/-- **The base words of a word in the wire at the cell and in the family agree**, letter by letter. -/
theorem cellWireBase_eq (T : List Bool) :
    cellWireBase M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw T =
      famWireBase M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀ T := by
  induction T with
  | nil => rfl
  | cons b T ih =>
    cases b
    · exact congrArg (Word.tensor (.letter (Sum.inl ShoreCharged.V))) ih
    · exact congrArg (Word.tensor (.letter (Sum.inl ShoreCharged.Vd))) ih

variable (g : SlotPerm (S.outer.slotCount O.sort))

/-- **The slot action on the base words of the letters `W`, `Wᵛ`** under a slot permutation `g`, from the family to
the cell. -/
def cellLetterBridge : ∀ b : Bool, BimCat.TwistIso (cornerSlotAut O.res hV h_vv g)
    (Words.real (jread) (ReadWords.baseWord (Sum.elim (fun a => (rlf a).base) ReadWords.ProjLetter.base)
      ((Ext).letter b)))
    (Words.real (jread) (ReadWords.baseWord (fun a => (rlc a).base) ((Corec).letter b)))
  | false => carrierTwist O.res hV hp h_vv g M.L1 pL1
  | true => carrierTwist O.res hV hp h_vv g M.Lv pLv

/-- **The slot action on the base word of a word in the wire** under a slot permutation `g`, from the family to the
cell. -/
def cellWireBridge (T : List Bool) : BimCat.TwistIso (cornerSlotAut O.res hV h_vv g)
    (Words.real (jread)
      (famWireBase M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀ T))
    (Words.real (jread)
      (cellWireBase M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw T)) :=
  List.rec (motive := fun T => BimCat.TwistIso (cornerSlotAut O.res hV h_vv g)
      (Words.real (jread)
        (famWireBase M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀ T))
      (Words.real (jread)
        (cellWireBase M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw T)))
    (BimCat.TwistIso.unit _ _)
    (fun b _ ih => (cellLetterBridge M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀
      hr₀ hw h_vv c₀ g b).tensor ih) T

/-- **The isometries of the letters into their base words are intertwined** by the slot actions. -/
theorem cellLetter_J (b : Bool) :
    (cellLetterBridge M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv c₀ g
      b).U * BimCat.mat (ReadWords.extJ (fun a => (rlf a).j) ((Ext).letter b)) =
      BimCat.mat (wordRange (Shc).read (rlc) ((Corec).letter b)).j *
        (famWireTwist M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv c₀ g
          b).U := by
  cases b
  · exact (Matrix.mul_one _).trans (Matrix.one_mul _).symm
  · have e1 : ReadWords.extJ (fun a => (rlf a).j) ((Ext).letter true) =
        sideDualW M.leftSide O hV hp pL1 pLv ≫ 𝟙 _ := rfl
    have e2 : (wordRange (Shc).read (rlc) ((Corec).letter true)).j = sideDualW M.leftSide O hV hp pL1 pLv ≫ 𝟙 _ :=
      rfl
    simp only [e1, e2, Category.comp_id]
    exact (twistDualCarrierHom O.res hV hp h_vv g M.L1 M.Lv M.leftSide.cap_hom M.leftSide.cup_hom
      pL1 pLv (passesCarrier_unitC O.res hV hp) (passesCarrier_tensor O.res hV hp _ _ pL1 pLv)
      (passesCarrier_tensor O.res hV hp _ _ pLv pL1)
      (passesCarrier_tensor O.res hV hp _ _ (passesCarrier_unitC O.res hV hp) pL1)
      (passesCarrier_tensor O.res hV hp _ _ pL1 (passesCarrier_unitC O.res hV hp))
      (passesCarrier_tensor O.res hV hp _ _ (passesCarrier_unitC O.res hV hp) pLv)
      (passesCarrier_tensor O.res hV hp _ _ pLv (passesCarrier_unitC O.res hV hp))
      (passesCarrier_tensor O.res hV hp _ _ (passesCarrier_tensor O.res hV hp _ _ pL1 pLv) pL1)
      (passesCarrier_tensor O.res hV hp _ _ pL1 (passesCarrier_tensor O.res hV hp _ _ pLv pL1))
      (passesCarrier_tensor O.res hV hp _ _ (passesCarrier_tensor O.res hV hp _ _ pLv pL1) pLv)
      (passesCarrier_tensor O.res hV hp _ _ pLv (passesCarrier_tensor O.res hV hp _ _ pL1 pLv))
      copy_snake_left copy_snake_right).comm

/-- **The isometries of the words in the wire into their base words are intertwined** by the twisted unitaries of the
words and the slot actions on the base words. -/
theorem cellWire_J (T : List Bool) :
    (cellWireBridge M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv c₀ g
      T).U * BimCat.mat (ReadWords.extJ (fun a => (rlf a).j) ((Ext).wordObj T)) =
      BimCat.mat (wordRange (Shc).read (rlc) ((Corec).wordObj T)).j *
        (famWordTwist M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv c₀ g
          T).U := by
  induction T with
  | nil => exact (Matrix.mul_one _).trans (Matrix.one_mul _).symm
  | cons b T ih =>
    exact BimCat.TwistIso.tensorHom_comm
      (famWireTwist M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv c₀ g b)
      (cellLetterBridge M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv
        c₀ g b)
      (famWordTwist M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv c₀ g T)
      (cellWireBridge M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv c₀ g
        T)
      (cellLetter_J M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv c₀ g b)
      ih

/-- **The slot action from the base word of the family to that of the cell** is the slot action on the base word of
the cell after the comparison of the two base words. -/
theorem cellWire_bridge (T : List Bool) :
    (cellWireBridge M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv c₀ g
      T).U * BimCat.mat (eqToHom (congrArg (Words.real (jread))
        (cellWireBase_eq M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw c₀
          T))) =
      BimCat.mat (𝟙 _) * (baseWordTwist O.res hV hp h_vv g (Pc) (passc)
        (cellWireBase M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
          T)).U := by
  induction T with
  | nil => exact (Matrix.mul_one _).trans (Matrix.one_mul _).symm
  | cons b T ih =>
    cases b
    · rw [show eqToHom (congrArg (Words.real (jread))
          (cellWireBase_eq M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw c₀
            (false :: T))) =
          eqToHom (congrArg₂ (fun A B => A ⊗ B) (rfl : (jread) (Sum.inl ShoreCharged.V) = _)
            (congrArg (Words.real (jread))
              (cellWireBase_eq M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀
                hw c₀ T))) from rfl,
        BimCat.eqToHom_tensor]
      have h := BimCat.TwistIso.tensorHom_comm
        (baseWordTwist O.res hV hp h_vv g (Pc) (passc) (.letter (Sum.inl ShoreCharged.V)))
        (cellLetterBridge M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv
          c₀ g false)
        (baseWordTwist O.res hV hp h_vv g (Pc) (passc)
          (cellWireBase M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw T))
        (cellWireBridge M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv
          c₀ g T)
        (f := eqToHom (rfl : (jread) (Sum.inl ShoreCharged.V) = _)) (f' := 𝟙 _)
        (g := eqToHom (congrArg (Words.real (jread))
          (cellWireBase_eq M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw c₀
            T))) (g' := 𝟙 _)
        ((Matrix.mul_one _).trans (Matrix.one_mul _).symm) ih
      exact h.trans (congrArg (· * _) (BimCat.mat_tensorHom_id _ _))
    · rw [show eqToHom (congrArg (Words.real (jread))
          (cellWireBase_eq M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw c₀
            (true :: T))) =
          eqToHom (congrArg₂ (fun A B => A ⊗ B) (rfl : (jread) (Sum.inl ShoreCharged.Vd) = _)
            (congrArg (Words.real (jread))
              (cellWireBase_eq M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀
                hw c₀ T))) from rfl,
        BimCat.eqToHom_tensor]
      have h := BimCat.TwistIso.tensorHom_comm
        (baseWordTwist O.res hV hp h_vv g (Pc) (passc) (.letter (Sum.inl ShoreCharged.Vd)))
        (cellLetterBridge M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv
          c₀ g true)
        (baseWordTwist O.res hV hp h_vv g (Pc) (passc)
          (cellWireBase M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw T))
        (cellWireBridge M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv
          c₀ g T)
        (f := eqToHom (rfl : (jread) (Sum.inl ShoreCharged.Vd) = _)) (f' := 𝟙 _)
        (g := eqToHom (congrArg (Words.real (jread))
          (cellWireBase_eq M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw c₀
            T))) (g' := 𝟙 _)
        ((Matrix.mul_one _).trans (Matrix.one_mul _).symm) ih
      exact h.trans (congrArg (· * _) (BimCat.mat_tensorHom_id _ _))

/-- **A range letter over the members opened by the slots before the last two is a range letter over the whole
bank.** -/
def rangeLetterFull {X : BimCat (cornerRefFrobenius hV)} (rX : ReadWords.RangeLetterData (actc) X) :
    ReadWords.RangeLetterData (fullc) X :=
  ⟨rX.base, rX.j, rX.iso, Fine.pairOpenedAct_le _ rX.proj⟩

set_option maxHeartbeats 400000 in
/-- **The transport of a supported actual map to the cell words is range-actual over the whole bank**: on the ranges
of the cell words, `τ f` is the slot conjugate of the transport of `f` to the base words of the family. -/
theorem famWire_actual {T T' : List Bool} (f : (Ext).wordObj T ⟶ (Ext).wordObj T')
    (hf : f ∈ (ReadWords.extAct (Fm).toShores.read (fun a => (rlf a).base) (fun a => (rlf a).j)
      (fun a => (rlf a).iso) (fun a => (rlf a).proj)).actual) :
    baseHom (BimCat.bimMonoidalDagger.adjoint (wordRange (Shc).read (rlc) ((Corec).wordObj T)).j ≫
        (famWireMap M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv c₀ g
          f).hom ≫ (wordRange (Shc).read (rlc) ((Corec).wordObj T')).j) ∈ (fullc).actual := by
  obtain ⟨g₀, hg₀, ef⟩ := hf
  have pT := ReadWords.liftJ_proj (Act) (ReadWords.jSum_proj (fun a => (rlf a).proj) ReadWords.projJ_proj)
    ((Ext).wordObj T)
  have pT' := ReadWords.liftJ_proj (Act) (ReadWords.jSum_proj (fun a => (rlf a).proj) ReadWords.projJ_proj)
    ((Ext).wordObj T')
  have hgc := (Act).comp_mem (ReadWords.eqToHom_mem (Act)
      (cellWireBase_eq M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw c₀ T))
    ((Act).comp_mem ((Act).comp_mem pT ((Act).comp_mem hg₀ pT'))
      (ReadWords.eqToHom_mem (Act) (cellWireBase_eq M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep
        roots l₀ hl₀ r₀ hr₀ hw c₀ T').symm))
  have hS : ∀ u, (S.outer.slotExchange O.sort g ⊗ₖ
      (1 : Matrix (wordTy (baseY ShoreCharged (shoreFine M xfer (rightFine M xfer))) u)
        (wordTy (baseY ShoreCharged (shoreFine M xfer (rightFine M xfer))) u) ℂ)) ∈ (Bc).mem u u := fun u =>
    (baseFrameData (shoreCharged M (mirrorR1 M) (mirrorRv M)) (shoreFine M xfer (rightFine M xfer)) xfer C positive
      conj keep roots).bank_slotExchange O.sort (outerCode_cross xfer S.charts S.hL S.hR) g u
  obtain ⟨ψ, hψ, mψ⟩ := frameAct_slotConj_twist h_vv g (Bc) hS hgc
  change baseHom (b := cellWireBase M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀
    hr₀ hw T) (b' := cellWireBase M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀
    hw T') _ ∈ (fullc).actual
  convert hψ using 1
  apply InducedCategory.hom_ext
  apply BimCat.mat_injective
  rw [mψ]
  have hB := cellWire_bridge M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
    h_vv c₀ g T
  have hB' := cellWire_bridge M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
    h_vv c₀ g T'
  rw [BimCat.mat_id, Matrix.one_mul] at hB hB'
  have key := transport_chase (BimCat.mat g₀.hom)
    (cellWire_J M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv c₀ g T)
    (cellWire_J M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv c₀ g T')
    hB hB' (BimCat.mat_eqToHom_mul_adj _) (BimCat.mat_eqToHom_mul_adj _)
  have eE := BimCat.mat_eqToHom_symm (congrArg (Words.real (jread))
    (cellWireBase_eq M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw c₀ T'))
  simp only [famWireMap, baseHom, InducedCategory.homMk_hom, InducedCategory.comp_hom, ReadWords.eqToHom_hom,
    BimCat.mat_comp, mat_bimDagger_adjoint, BimCat.TwistIso.mat_transport, ef, eE]
  simp only [Matrix.mul_assoc]
  exact key

variable (j : Fin (M.outerFamily.slotCount O.sort true))

/-- **The padded transport to the cell of a supported actual map of the family is actual over the whole bank** at a
left shore: the premise `hf` of `cell_pairReads` at the transport `τ f`. -/
theorem famLeft_cellActual {T T' : List Bool} (f : (Ext).wordObj T ⟶ (Ext).wordObj T')
    (hf : f ∈ (ReadWords.extAct (Fm).toShores.read (fun a => (rlf a).base) (fun a => (rlf a).j)
      (fun a => (rlf a).iso) (fun a => (rlf a).proj)).actual) :
    baseHom (BimCat.bimMonoidalDagger.adjoint
        (cellWireWord M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv
          T).padRange.j ≫
      CellWord.padHom
        (W := cellWireWord M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
          h_vv T)
        (W' := cellWireWord M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
          h_vv T')
        (famWireMap M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv c₀
          (cellSwap M O r₀ j) f) ≫
      (cellWireWord M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv
        T').padRange.j) ∈ (fullc).actual :=
  RangeActual.whiskerRight (RangeActual.whiskerLeft
      (rangeLetterFull M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots (rlc (.M false)))
      (rX := rangeLetterFull M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots
        (wordRange (Shc).read (rlc) ((Corec).wordObj T)))
      (rY := rangeLetterFull M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots
        (wordRange (Shc).read (rlc) ((Corec).wordObj T')))
      (famWire_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv
        c₀ (cellSwap M O r₀ j) f hf))
    (rangeLetterFull M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots (rlc (.Md false)))

end SymPlGH.Evaluation.Odd.Record
