module

public import SymPlGH.Evaluation.Odd.Record.PinRightCompress
public import SymPlGH.Evaluation.Odd.Record.CellCopy.CellCopyRuleCarrier
public import SymPlGH.Evaluation.Odd.Record.Cell.CellSortsRightThrough
public import SymPlGH.Evaluation.Odd.Record.Adjoined.AdjoinedSortedSplit
public import SymPlGH.Evaluation.Odd.Structure.OuterPinPower
public import SymPlGH.Evaluation.Odd.Structure.OuterAdjoinedWordIso
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostCable
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The right actions of the frame with the bundle pairs through the compressed passage of the pins (Section 15)

Lemma 15.17 (the right K′-action being the inverse passage of K′), Lemma 15.17.

At the codes with the pin-summed comparison sub-codes, for coordinates ranking the comparison codes positively, the
lift of a full-power representative, read with the points of positive rank in the word (`sortedWordEquiv`):

* `sortsLeftD_lift_sorted_rightThrough`: commutes with the right actions of the frame with the bundle pairs through
  the passage of `(Q ⊗ T) ⊗ W`, for a carrier `Q` of the labels of the points of positive rank passed by the
  crossings with its codes (`adjoinedLift_comm_rightThrough_sortsLeftD`, `rightThrough_adjoinedTailConst`);
* `sortsLeftD_lift_sorted_rightCompress`: commutes with the right actions through the passage of the word
  `(pins ⊗ T) ⊗ W` compressed by `Vw = (pin ⊗ 1) D`, for a natural isometry `pin` from `Q` into the pins and a natural
  self-adjoint idempotent `D` supporting the lift (`compressPass_rightThrough_comm`);
* `cellLastBase_wireListWord`: the base word of the word of a list of letters of the wire is `wireBase` of the list.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 1024

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.OrderedCoordinateMatrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

namespace RNatCell

open SymPlGH.Even.Record

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)
  (hper : 2 < period) (sc : RNatSort → CellSortCode Y) (kc : Fin 2 → ℕ)
  (Dd : ∀ j, CellDiagData Y (sc (.comp j)).K (sc (.comp j)).Pw (kc j))
  (L : CrossLaws (cellCodes Y (Y.sortsLeftD hper sc kc Dd)))

open scoped Notation.YB Notation.PcY Notation.CBaseY Notation.NYD

variable {Cd : (openedNewCodes (cellCodes Y (Y.sortsLeftD hper sc kc Dd)) L).family.Coords} {k' : ℕ}
  (R' : Cd.FrameResolution k')
  {pts : ∀ c, SortPoints R'.toSlotFrame ((openedNewCodes (cellCodes Y (Y.sortsLeftD hper sc kc Dd)) L).letterSort c)}
  {rdr : ∀ c, ResolvedReader (pts c) (Fin q)}
  (X : ResolvedChargedData D period R'.toSlotFrame
    (R'.carrierLetters (openedNewCodes (cellCodes Y (Y.sortsLeftD hper sc kc Dd)) L).charged)
    (openedNewCodes (cellCodes Y (Y.sortsLeftD hper sc kc Dd)) L).letterSort (pointReaders R'.toSlotFrame pts rdr))
  (E : X.ExtendedReaders)

open scoped Notation.TAY

set_option hygiene false in
local notation "TCar" => Fine.wordCar (PcY) (FrameChain.newCellWord S.outer (NYD).G (NYD).mixed Cd
  (fun t => (CBaseY) (sc t).U))

set_option hygiene false in
local notation "WlT" => Fine.wordTy (YB) (wireBase Y l)

open scoped Notation.DL Notation.KB

set_option hygiene false in
local notation "XL" => FrameChain.adjoinedLift S.outer (NYD).G (NYD).mixed Cd Y.O (PcY)
  (fun t => (cellCodes Y (Y.sortsLeftD hper sc kc Dd) t).emb) (fun t => (CBaseY) (sc t).U)
  (Y.sortsCoordsD hper sc kc Dd) Gm

set_option hygiene false in
local notation "XS" => (XL).submatrix (sortedWordEquiv S.outer Y.O Cd.RankZero (TAY) (WlT))
  (sortedWordEquiv S.outer Y.O Cd.RankZero (TAY) (WlT))

/-- The coordinates of the frame with the bundle pairs beside the labels of the points of positive rank, the word and
the extra word, as those of the frame with all the pairs beside the word and the extra word. -/
def sortedRegroup (T W : Type) :
    S.outer.Tup (adjoinedSort S.outer Y.O (Fintype.card {a // Cd.RankZero a})) ×
        (((({a // ¬ Cd.RankZero a} → S.outer.X false × S.outer.X true)) × T) × W) ≃
      S.outer.Tup (adjoinedSort S.outer Y.O (Fintype.card (Σ t, Cd.X (Sum.inr t)))) × (T × W) :=
  ((Equiv.prodAssoc _ _ _).symm.trans (sortedWordEquiv S.outer Y.O Cd.RankZero T W)).trans (Equiv.prodAssoc _ _ _)

/-- The sorted regrouping split into its two parts. -/
theorem sortedRegroup_split (T W : Type)
    (z : S.outer.Tup (adjoinedSort S.outer Y.O (Fintype.card {a // Cd.RankZero a})) ×
      ((({a // ¬ Cd.RankZero a} → S.outer.X false × S.outer.X true) × T) × W)) :
    ((adjoinedSplit S.outer Y.O Cd.card_rankZero_add.symm (sortedRegroup Y hper sc kc Dd L T W z).1).1,
      ((sortedTailEquiv S.outer Cd.RankZero).symm.symm
          (adjoinedSplit S.outer Y.O Cd.card_rankZero_add.symm (sortedRegroup Y hper sc kc Dd L T W z).1).2,
        (sortedRegroup Y hper sc kc Dd L T W z).2)) =
      ((Equiv.refl _).prodCongr (Equiv.prodAssoc _ _ _)) z := by
  obtain ⟨b, ⟨d, t⟩, w⟩ := z
  simp [sortedRegroup, sortedWordEquiv]

/-- Commutation passes to the matrices read on new coordinates. -/
theorem comm_submatrix_equiv {α β : Type} [Fintype α] [Fintype β] (A B : Matrix α α ℂ) (φ : β ≃ α)
    (h : A * B = B * A) : A.submatrix φ φ * B.submatrix φ φ = B.submatrix φ φ * A.submatrix φ φ := by
  rw [Matrix.submatrix_mul_equiv A B φ φ φ, h, ← Matrix.submatrix_mul_equiv B A φ φ φ]

set_option maxHeartbeats 300000 in
include X E in
/-- **The lift, read with the points of positive rank in the word, commutes with the right actions of the frame with
the bundle pairs through the passage of `(Q ⊗ T) ⊗ W`** (Section 15), for coordinates ranking the comparison codes
positively, the extra word of a list of letters and a carrier `Q` of the labels of the points of positive rank passed
by the crossings with its codes. -/
theorem sortsLeftD_lift_sorted_rightThrough (hrank : ∀ j, Cd.rank (Sum.inr (.comp j)) ≠ 0) (l : List Bool)
    {Jp : Matrix (Fin k' × WlT) (Fin k' × WlT) ℂ} {Gm : Matrix (Cd.frameCode.H × WlT) (Cd.frameCode.H × WlT) ℂ}
    (hG : FullPowerRep Cd.fullMul (Cd.framePass ((X.adjoinWireWordCarrier R' E false
      (l.map (X.cellWireLetter R' E))).ofEquiv (wireEquiv Y (NYD) R' X E l).symm)) R'.ι Jp Gm)
    (Q : S.outer.Carrier DL)
    (hQ : ∀ r (x x' : S.outer.X r) (A C : DL), star (Q.pass r (A, x) (x', C)) =
      Opened.cableBlocks (fun j => S.outer.cross (pairSorts (Fintype.card {a // ¬ Cd.RankZero a}) j) r)
        ((sortedTailEquiv S.outer Cd.RankZero).symm C) ((sortedTailEquiv S.outer Cd.RankZero).symm A) x' x)
    (y : S.outer.Tup (KB) → ℂ) :
    (XS).submatrix (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm *
        ((S.outer.framePassage ((Q.tensor (TCar)).tensor (Fine.wordCar (PcY) (wireBase Y l))) (KB))ᴴ *
          ((1 : Matrix (((DL) × TAY) × WlT) (((DL) × TAY) × WlT) ℂ) ⊗ₖ rightMulM (S.outer.frameMul (KB)) y) *
          S.outer.framePassage ((Q.tensor (TCar)).tensor (Fine.wordCar (PcY) (wireBase Y l))) (KB)) =
      ((S.outer.framePassage ((Q.tensor (TCar)).tensor (Fine.wordCar (PcY) (wireBase Y l))) (KB))ᴴ *
          ((1 : Matrix (((DL) × TAY) × WlT) (((DL) × TAY) × WlT) ℂ) ⊗ₖ rightMulM (S.outer.frameMul (KB)) y) *
          S.outer.framePassage ((Q.tensor (TCar)).tensor (Fine.wordCar (PcY) (wireBase Y l))) (KB)) *
        (XS).submatrix (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm := by
  have h14 := adjoinedLift_comm_rightThrough_sortsLeftD Y hper sc kc Dd L R' X E hrank l hG Q
    (sortedTailEquiv S.outer Cd.RankZero).symm hQ y
  rw [FrameChain.rightThrough_adjoinedTailConst S.outer (NYD).G (NYD).mixed Cd Y.O (PcY) (fun t => (CBaseY) (sc t).U)
    (wireBase Y l) Cd.card_rankZero_add.symm Q (sortedTailEquiv S.outer Cd.RankZero).symm hQ y] at h14
  have k := comm_submatrix_equiv _ _ (sortedRegroup Y hper sc kc Dd L TAY WlT) h14
  have eX : ((XL).submatrix (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm).submatrix
      (sortedRegroup Y hper sc kc Dd L TAY WlT) (sortedRegroup Y hper sc kc Dd L TAY WlT) =
      (XS).submatrix (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm := by
    simp only [Matrix.submatrix_submatrix]
    rfl
  have eQ : ∀ (M : Matrix (S.outer.Tup (KB) × ((DL) × (TAY × WlT))) (S.outer.Tup (KB) × ((DL) × (TAY × WlT))) ℂ),
      (M.submatrix (fun q => ((adjoinedSplit S.outer Y.O Cd.card_rankZero_add.symm q.1).1,
          ((sortedTailEquiv S.outer Cd.RankZero).symm.symm (adjoinedSplit S.outer Y.O Cd.card_rankZero_add.symm q.1).2,
            q.2)))
        (fun q => ((adjoinedSplit S.outer Y.O Cd.card_rankZero_add.symm q.1).1,
          ((sortedTailEquiv S.outer Cd.RankZero).symm.symm (adjoinedSplit S.outer Y.O Cd.card_rankZero_add.symm q.1).2,
            q.2)))).submatrix (sortedRegroup Y hper sc kc Dd L TAY WlT) (sortedRegroup Y hper sc kc Dd L TAY WlT) =
      M.submatrix ((Equiv.refl _).prodCongr (Equiv.prodAssoc _ _ _))
        ((Equiv.refl _).prodCongr (Equiv.prodAssoc _ _ _)) := by
    intro M
    rw [Matrix.submatrix_submatrix]
    congr 1 <;> funext z <;> exact sortedRegroup_split Y hper sc kc Dd L TAY WlT z
  have hPi : S.outer.framePassage ((Q.tensor (TCar)).tensor (Fine.wordCar (PcY) (wireBase Y l))) (KB) =
      (S.outer.framePassage (Q.tensor ((TCar).tensor (Fine.wordCar (PcY) (wireBase Y l)))) (KB)).submatrix
        ((Equiv.prodAssoc _ _ _).prodCongr (Equiv.refl _)) ((Equiv.refl _).prodCongr (Equiv.prodAssoc _ _ _)) :=
    S.outer.framePassage_tensor_assoc Q (TCar) (Fine.wordCar (PcY) (wireBase Y l)) (KB)
  have h1 : (1 : Matrix (((DL) × TAY) × WlT) (((DL) × TAY) × WlT) ℂ) ⊗ₖ rightMulM (S.outer.frameMul (KB)) y =
      ((1 : Matrix ((DL) × (TAY × WlT)) ((DL) × (TAY × WlT)) ℂ) ⊗ₖ rightMulM (S.outer.frameMul (KB)) y).submatrix
        ((Equiv.prodAssoc _ _ _).prodCongr (Equiv.refl _)) ((Equiv.prodAssoc _ _ _).prodCongr (Equiv.refl _)) := by
    ext ⟨a, u⟩ ⟨b, u'⟩
    simp only [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Equiv.prodCongr_apply, Prod.map, Equiv.refl_apply,
      Matrix.one_apply, (Equiv.prodAssoc _ _ _).injective.eq_iff]
  have eA : ((S.outer.framePassage (Q.tensor ((TCar).tensor (Fine.wordCar (PcY) (wireBase Y l)))) (KB))ᴴ *
        ((1 : Matrix ((DL) × (TAY × WlT)) ((DL) × (TAY × WlT)) ℂ) ⊗ₖ rightMulM (S.outer.frameMul (KB)) y) *
        S.outer.framePassage (Q.tensor ((TCar).tensor (Fine.wordCar (PcY) (wireBase Y l)))) (KB)).submatrix
        ((Equiv.refl _).prodCongr (Equiv.prodAssoc _ _ _)) ((Equiv.refl _).prodCongr (Equiv.prodAssoc _ _ _)) =
      (S.outer.framePassage ((Q.tensor (TCar)).tensor (Fine.wordCar (PcY) (wireBase Y l))) (KB))ᴴ *
        ((1 : Matrix (((DL) × TAY) × WlT) (((DL) × TAY) × WlT) ℂ) ⊗ₖ rightMulM (S.outer.frameMul (KB)) y) *
        S.outer.framePassage ((Q.tensor (TCar)).tensor (Fine.wordCar (PcY) (wireBase Y l))) (KB) := by
    rw [hPi, h1, conjTranspose_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
  rw [eX, eQ, eA] at k
  exact k

include X E in
/-- **The lift, read with the points of positive rank in the word, commutes with the right actions of the frame with
the bundle pairs through the passage of the word `(pins ⊗ T) ⊗ W` compressed by `Vw = (pin ⊗ 1) D`** (Lemma 15.17):
for a natural isometry `pin` from the carrier `Q` of the labels of the points of positive rank into the carrier of the
pin word, and a natural self-adjoint idempotent `D` of `Q ⊗ T` on whose range `Vwᴴ Vw = D` the lift is supported. -/
theorem sortsLeftD_lift_sorted_rightCompress (hrank : ∀ j, Cd.rank (Sum.inr (.comp j)) ≠ 0) (l : List Bool)
    {Jp : Matrix (Fin k' × WlT) (Fin k' × WlT) ℂ} {Gm : Matrix (Cd.frameCode.H × WlT) (Cd.frameCode.H × WlT) ℂ}
    (hG : FullPowerRep Cd.fullMul (Cd.framePass ((X.adjoinWireWordCarrier R' E false
      (l.map (X.cellWireLetter R' E))).ofEquiv (wireEquiv Y (NYD) R' X E l).symm)) R'.ι Jp Gm)
    (Q : S.outer.Carrier DL)
    (hQ : ∀ r (x x' : S.outer.X r) (A C : DL), star (Q.pass r (A, x) (x', C)) =
      Opened.cableBlocks (fun j => S.outer.cross (pairSorts (Fintype.card {a // ¬ Cd.RankZero a}) j) r)
        ((sortedTailEquiv S.outer Cd.RankZero).symm C) ((sortedTailEquiv S.outer Cd.RankZero).symm A) x' x)
    {pw : Word (ShoreCharged ⊕ Bool)} (pin : Matrix (Fine.wordTy (YB) pw) (DL) ℂ)
    (hpin : CodeFamily.Carrier.Hom Q (Fine.wordCar (PcY) pw) pin) (hpiso : pinᴴ * pin = 1)
    (Dm : Matrix ((DL) × TAY) ((DL) × TAY) ℂ) (hD : CodeFamily.Carrier.Hom (Q.tensor (TCar)) (Q.tensor (TCar)) Dm)
    (hDs : Dmᴴ = Dm) (hDD : Dm * Dm = Dm)
    (hXDl : (((1 : Matrix (S.outer.Tup (KB)) (S.outer.Tup (KB)) ℂ) ⊗ₖ
        (((pin ⊗ₖ (1 : Matrix TAY TAY ℂ)) * Dm)ᴴ * ((pin ⊗ₖ (1 : Matrix TAY TAY ℂ)) * Dm))) ⊗ₖ
        (1 : Matrix WlT WlT ℂ)) * XS = XS)
    (hXDr : XS * (((1 : Matrix (S.outer.Tup (KB)) (S.outer.Tup (KB)) ℂ) ⊗ₖ
        (((pin ⊗ₖ (1 : Matrix TAY TAY ℂ)) * Dm)ᴴ * ((pin ⊗ₖ (1 : Matrix TAY TAY ℂ)) * Dm))) ⊗ₖ
        (1 : Matrix WlT WlT ℂ)) = XS)
    (y : S.outer.Tup (KB) → ℂ) :
    (XS).submatrix (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm *
        ((((((pin ⊗ₖ (1 : Matrix TAY TAY ℂ)) * Dm) ⊗ₖ (1 : Matrix WlT WlT ℂ))ᴴ ⊗ₖ
          (1 : Matrix (S.outer.Tup (KB)) (S.outer.Tup (KB)) ℂ)) *
          S.outer.framePassage (((Fine.wordCar (PcY) pw).tensor (TCar)).tensor (Fine.wordCar (PcY) (wireBase Y l)))
            (KB) * ((1 : Matrix (S.outer.Tup (KB)) (S.outer.Tup (KB)) ℂ) ⊗ₖ
          (((pin ⊗ₖ (1 : Matrix TAY TAY ℂ)) * Dm) ⊗ₖ (1 : Matrix WlT WlT ℂ))))ᴴ *
          ((1 : Matrix (((DL) × TAY) × WlT) (((DL) × TAY) × WlT) ℂ) ⊗ₖ rightMulM (S.outer.frameMul (KB)) y) *
          (((((pin ⊗ₖ (1 : Matrix TAY TAY ℂ)) * Dm) ⊗ₖ (1 : Matrix WlT WlT ℂ))ᴴ ⊗ₖ
          (1 : Matrix (S.outer.Tup (KB)) (S.outer.Tup (KB)) ℂ)) *
          S.outer.framePassage (((Fine.wordCar (PcY) pw).tensor (TCar)).tensor (Fine.wordCar (PcY) (wireBase Y l)))
            (KB) * ((1 : Matrix (S.outer.Tup (KB)) (S.outer.Tup (KB)) ℂ) ⊗ₖ
          (((pin ⊗ₖ (1 : Matrix TAY TAY ℂ)) * Dm) ⊗ₖ (1 : Matrix WlT WlT ℂ))))) =
      ((((((pin ⊗ₖ (1 : Matrix TAY TAY ℂ)) * Dm) ⊗ₖ (1 : Matrix WlT WlT ℂ))ᴴ ⊗ₖ
          (1 : Matrix (S.outer.Tup (KB)) (S.outer.Tup (KB)) ℂ)) *
          S.outer.framePassage (((Fine.wordCar (PcY) pw).tensor (TCar)).tensor (Fine.wordCar (PcY) (wireBase Y l)))
            (KB) * ((1 : Matrix (S.outer.Tup (KB)) (S.outer.Tup (KB)) ℂ) ⊗ₖ
          (((pin ⊗ₖ (1 : Matrix TAY TAY ℂ)) * Dm) ⊗ₖ (1 : Matrix WlT WlT ℂ))))ᴴ *
          ((1 : Matrix (((DL) × TAY) × WlT) (((DL) × TAY) × WlT) ℂ) ⊗ₖ rightMulM (S.outer.frameMul (KB)) y) *
          (((((pin ⊗ₖ (1 : Matrix TAY TAY ℂ)) * Dm) ⊗ₖ (1 : Matrix WlT WlT ℂ))ᴴ ⊗ₖ
          (1 : Matrix (S.outer.Tup (KB)) (S.outer.Tup (KB)) ℂ)) *
          S.outer.framePassage (((Fine.wordCar (PcY) pw).tensor (TCar)).tensor (Fine.wordCar (PcY) (wireBase Y l)))
            (KB) * ((1 : Matrix (S.outer.Tup (KB)) (S.outer.Tup (KB)) ℂ) ⊗ₖ
          (((pin ⊗ₖ (1 : Matrix TAY TAY ℂ)) * Dm) ⊗ₖ (1 : Matrix WlT WlT ℂ))))) *
        (XS).submatrix (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm := by
  have h_vv : ((pin ⊗ₖ (1 : Matrix TAY TAY ℂ)) * Dm)ᴴ * ((pin ⊗ₖ (1 : Matrix TAY TAY ℂ)) * Dm) = Dm := by
    rw [conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one, hDs, Matrix.mul_assoc,
      ← Matrix.mul_assoc (pinᴴ ⊗ₖ (1 : Matrix TAY TAY ℂ)), ← mul_kronecker_mul, hpiso, Matrix.one_mul,
      Matrix.one_kronecker_one, Matrix.one_mul, hDD]
  rw [h_vv] at hXDl hXDr
  have hXl : ((1 : Matrix (S.outer.Tup (KB)) (S.outer.Tup (KB)) ℂ) ⊗ₖ (Dm ⊗ₖ (1 : Matrix WlT WlT ℂ))) *
      (XS).submatrix (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm =
      (XS).submatrix (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm := by
    rw [← wordIso_submatrix_assoc (Y := WlT) Dm, Matrix.submatrix_mul_equiv, hXDl]
  have hXr : (XS).submatrix (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm *
      ((1 : Matrix (S.outer.Tup (KB)) (S.outer.Tup (KB)) ℂ) ⊗ₖ (Dm ⊗ₖ (1 : Matrix WlT WlT ℂ))) =
      (XS).submatrix (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm := by
    rw [← wordIso_submatrix_assoc (Y := WlT) Dm, Matrix.submatrix_mul_equiv, hXDr]
  have k1 := framePassage_hom_kron (CodeFamily.Carrier.Hom.kron (CodeFamily.Carrier.Hom.kron hpin
    (CodeFamily.Carrier.Hom.id (TCar))) (CodeFamily.Carrier.Hom.id (Fine.wordCar (PcY) (wireBase Y l)))) (KB)
  have k2 := framePassage_hom_kron (CodeFamily.Carrier.Hom.kron hD
    (CodeFamily.Carrier.Hom.id (Fine.wordCar (PcY) (wireBase Y l)))) (KB)
  exact compressPass_rightThrough_comm _ _ pin Dm k1 k2 hpiso hDs hDD _ hXl hXr _
    (sortsLeftD_lift_sorted_rightThrough Y hper sc kc Dd L R' X E hrank l hG Q hQ y)

end RNatCell

end SymPlGH.Evaluation.Odd.Record
