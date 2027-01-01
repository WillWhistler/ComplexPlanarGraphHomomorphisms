module

public import SymPlGH.Evaluation.Odd.Codes.PassReaderRead
public import SymPlGH.Evaluation.Odd.Record.Centre.CentreTurnedAction
public import SymPlGH.Evaluation.Odd.Record.CellPin.CellPinActCode
public import SymPlGH.Evaluation.Odd.Record.Cell.CellKeptOld
public import SymPlGH.Evaluation.Odd.Record.Cell.CellCodeFlips
public import SymPlGH.Evaluation.Odd.Record.CompJPinSquare
public import SymPlGH.Evaluation.Odd.Record.CompJSourcePair
public import SymPlGH.Evaluation.Odd.Record.CompJPointInputsOn
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJMidSquare
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJPassSquare
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedCodeFlips
public import SymPlGH.Evaluation.Odd.Record.PinMovedRead
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The action square of the turned action of the centre on the head letter (Lemma 15.17)

Lemma 15.17 (the centre point acts on the pair word by the host product; Section 15, the inclusion
of the whole centre code is natural), Lemma 15.17 (old naturality; the passage of a new code through an opened word:
the inverse passages of the outer codes at the pins, then the letters), Section 15 (the source identification).

The turned action `centreTurn e : H Wᵛ → Wᵛ` of the centre, read at the opened words, is natural for the passage of
every code through the pins and the words: for the outer codes by old naturality (`rhat_oldNatural`), for the new
codes by the naturality of its reading for their cables (`hnew`). The passages of every code through the pins have the
carrier row sums (`familyPin_rowUnit`: the pin carrier for the outer codes, the inverse old passages restricted to an
isometry for the new codes, `oldMix_adj_rowUnit`), so the pin reading (`centreTurnAct`) is natural for the passage
through `Wᵛ`, the line the passage through the pins and the host word (`wvReadAct_natural`). On the coordinates of
the opened word of the centre this is the action square on the head letter `l(L, −1)` of the left shore
(`wvReadAct_hActZ_left`); the head letter `l(R, 1)` of the right shore is `l(L, −1)` read along the unitary of its
grade (`pairOneFirst_block`), so the conjugate action is natural there (`wvReadAct_hActZ_right`). Together:
the action square `hActZ` of `centreHostAction` for `centreHeadAct` (`centreHeadAct_hActZ`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Even.Record SymPlGH.Evaluation.Odd.Codes
open scoped Kronecker

section Pins

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  (S : ChargedSupportInputs D period pair)

/-- **The inverse passage of an outer code restricted to an isometry has the carrier row sums**: the blocks of the
passage of the outer code through the opened word sum to the identity along a row, compressed by the isometry. -/
theorem oldMix_adj_rowUnit (K : FrobCode) (w : List (Fin (Charged.dLetters period)))
    (emb : Matrix (openedIdx S w) K.H ℂ) (iso : embᴴ * emb = 1) (o : Bool) :
    CarrierRowUnit (oldMix S K w emb o)ᴴ := by
  intro u v a
  have hs : ∑ x, passageBlock (oldMix S K w emb o) a x = 1 := by
    simp only [passageBlock_oldMix]
    rw [← Matrix.sum_mul, ← Matrix.mul_sum, ((oldCarrier S w).magic o).rowSum a, Matrix.mul_one, iso]
  have e := congrFun (congrFun hs u) v
  rw [Matrix.sum_apply, Matrix.one_apply] at e
  change ∑ x, star (oldMix S K w emb o (u, a) (x, v)) = _
  rw [← star_sum]
  change star (∑ x, passageBlock (oldMix S K w emb o) a x u v) = _
  rw [e]
  split_ifs <;> simp

variable {S} {τ : Type} [Fintype τ] [DecidableEq τ] (Dt : τ → OpenedCode S) (L : CrossLaws Dt)

/-- **The passages of every code of the opened family through the pins have the carrier row sums.** -/
theorem familyPin_rowUnit : ∀ t, CarrierRowUnit (familyPin Dt L t)
  | Sum.inl o => pinCarrier_rowUnit S o
  | Sum.inr s => carrierRowUnit_successive (oldMix_adj_rowUnit S _ _ _ (Dt s).embIso false)
      (oldMix_adj_rowUnit S _ _ _ (Dt s).embIso true)

/-- **The passage of every code through a word of two parts in their coordinates.** -/
theorem familyWordCable_two (l₀ l₁ : List Bool) : ∀ t,
    reindexCarrierPassage (keptCoord2 q period l₀ l₁).symm (familyWordCable Dt L (wireKept period (l₀ ++ l₁)) t) =
      successiveCarrierPassage (familyWordCable Dt L (wireKept period l₀) t)
        (familyWordCable Dt L (wireKept period l₁) t)
  | Sum.inl o => by
      simp only [familyWordCable, oldWordCarrier_pass]
      exact wordCable_two _ _ _
  | Sum.inr _ => wordCable_two _ _ _

/-- The passage through the pins and a word read along an equality of words. -/
theorem familyCable_cast {w w' : List (Fin (Charged.dLetters period))} (h : w = w') (t : Bool ⊕ τ) :
    reindexCarrierPassage ((Equiv.refl (oneSlotPt S)).prodCongr
        (Equiv.cast (congrArg (WordIdx (fun _ : Fin (Charged.dLetters period) => q)) h)))
      (successiveCarrierPassage (familyPin Dt L t) (familyWordCable Dt L w' t)) =
      successiveCarrierPassage (familyPin Dt L t) (familyWordCable Dt L w t) := by
  subst h
  ext ⟨⟨p, v⟩, u⟩ ⟨u', ⟨p', v'⟩⟩
  rfl

end Pins

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.LObjY Notation.EActY Notation.AlphY Notation.HostY

/-- The coordinate `Fin q` of the head letter `Wᵛ` as the coordinate of its opened word. -/
abbrev centreWvKept : Fin q ≃ WordIdx (fun _ : Fin (Charged.dLetters period) => q) (keptWord Y (cellWv Y)) :=
  (cellWireLetterEquiv Y true).symm.trans (cellKeptEquiv Y (cellWv Y)).symm

/-- The kept coordinate of `Wᵛ` at `y` is `(y, ())`. -/
theorem centreWvKept_apply (y : Fin q) : centreWvKept Y y = (y, ()) := by
  rw [Equiv.trans_apply]
  exact (Equiv.symm_apply_eq _).mpr (cellKeptEquiv_wv (Y := Y) y).symm

/-- The coordinates of an opened word equal to the opened word of a word of the cell. -/
abbrev wordCastAt {w : List (Fin (Charged.dLetters period))} {X₁ : Detectors.Alpha.AWords (LObjY)}
    (hw : w = keptWord Y X₁) : openedIdx S w ≃ openedIdx S (keptWord Y X₁) :=
  (Equiv.refl (oneSlotPt S)).prodCongr (Equiv.cast (congrArg (WordIdx (fun _ : Fin (Charged.dLetters period) => q)) hw))

variable {Y} {Dt : RNatSort → OpenedCode S} (L : CrossLaws Dt)

/-- **The head letter `l(L, −1)` of the left shore passes every code as the letter `Wᵛ`**, on `Fin q`. -/
theorem pairFirst0_block_wv (t : Bool ⊕ RNatSort) (a c : ((openedNewCodes Dt L).family.code t).H) :
    passageBlock ((pairFirstCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' 0).pass t) a c =
      passageBlock (reindexCarrierPassage (centreWvKept Y) (familyWordCable Dt L (keptWord Y (cellWv Y)) t)) a c := by
  ext x x'
  rw [passageBlock_reindexCarrier, Matrix.submatrix_apply, centreWvKept_apply, centreWvKept_apply]
  cases t with
  | inl o =>
    change passageBlock ((chargedSel period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W'
      (Charged.chargeOf period (Charged.dletter period false Degree.negOne))).pass (Sum.inl o)) a c x x' = _
    rw [pairSecond_pass_inl L o]
    change _ = listCable (fun b => (chargedDCarrier period S.V S.W b).pass o) (keptWord Y (cellWv Y))
      ((x, ()), a) (c, (x', ()))
    exact (listCable_single (fun b => (chargedDCarrier period S.V S.W b).pass o)
      (Charged.dletter period false Degree.negOne) x x' a c).symm
  | inr s =>
    change passageBlock ((chargedSel period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W'
      (Charged.chargeOf period (Charged.dletter period false Degree.negOne))).pass (Sum.inr s)) a c x x' = _
    rw [pairSecond_pass_inr L s]
    change _ = listCable (Dt s).letterPass (keptWord Y (cellWv Y)) ((x, ()), a) (c, (x', ()))
    exact (listCable_single (Dt s).letterPass (Charged.dletter period false Degree.negOne) x x' a c).symm

/-- **The pin reading of a right action on `Wᵛ`** of the coordinates of the opened word of `X₁`, scaled by `κ`
(`centreTurnAct` for `X₁` the host and the turned action of the centre). -/
def wvReadAct (κ : ℂ) {X₁ : Detectors.Alpha.AWords (LObjY)} (g : X₁ ⊗ cellWv Y ⟶ cellWv Y) :
    openedIdx S (keptWord Y X₁) → Matrix (Fin q) (Fin q) ℂ :=
  Codes.pinReadAct κ (pairReadAll Y g) (cellAppendEquiv Y X₁ (cellWv Y)) (cellKeptEquiv Y X₁)
    (cellWireLetterEquiv Y true).symm (cellWireLetterEquiv Y true).symm

/-- The reading at the opened words, at the diagonal pin, is the pin reading. -/
theorem wvReadAct_eq_rhat (κ : ℂ) {X₁ : Detectors.Alpha.AWords (LObjY)} (g : X₁ ⊗ cellWv Y ⟶ cellWv Y)
    (x : openedIdx S (keptWord Y X₁)) (y' y : Fin q) :
    wvReadAct κ g x y' y = κ * rhat Y g (x.1, centreWvKept Y y')
      (x.1, (keptCoord2 q period ((AlphY).rword X₁) ((AlphY).rword (cellWv Y))).symm (x.2, centreWvKept Y y)) := by
  change κ * pairReadAll Y g (x.1, (cellWireLetterEquiv Y true).symm y')
      (x.1, (cellAppendEquiv Y X₁ (cellWv Y)).symm (cellKeptEquiv Y X₁ x.2, (cellWireLetterEquiv Y true).symm y)) =
    κ * pairReadAll Y g (x.1, cellKeptEquiv Y (cellWv Y) (centreWvKept Y y'))
      (x.1, cellKeptEquiv Y (X₁ ⊗ cellWv Y) ((keptCoord2 q period ((AlphY).rword X₁)
        ((AlphY).rword (cellWv Y))).symm (x.2, centreWvKept Y y)))
  rw [cellKeptEquiv_tensor (Y := Y) X₁ (cellWv Y)]
  simp only [centreWvKept, Equiv.trans_apply, Equiv.apply_symm_apply]

set_option maxHeartbeats 1000000 in
/-- **The pin reading of a right action on `Wᵛ` is natural on `Wᵛ`** (Lemma 15.17): for every code,
natural for the passage through `Wᵛ`, the line the passage through the pins and the opened word of `X₁`, given the
naturality of the reading of the action for the cables of the new codes. -/
theorem wvReadAct_natural (κ : ℂ) {X₁ : Detectors.Alpha.AWords (LObjY)} {g : X₁ ⊗ cellWv Y ⟶ cellWv Y}
    (hg : g.hom ∈ (EActY).actual)
    (hnew : ∀ s, OnePassHom ((Dt s).cable (keptWord Y (X₁ ⊗ cellWv Y))) ((Dt s).cable (keptWord Y (cellWv Y)))
      (rhat Y g))
    (t : Bool ⊕ RNatSort) :
    PassReaderNatural (reindexCarrierPassage (centreWvKept Y) (familyWordCable Dt L (keptWord Y (cellWv Y)) t))
      (successiveCarrierPassage (familyPin Dt L t) (familyWordCable Dt L (keptWord Y X₁) t)) (wvReadAct κ g) := by
  have h0 : OnePassHom (successiveCarrierPassage (familyPin Dt L t)
      (familyWordCable Dt L (keptWord Y (X₁ ⊗ cellWv Y)) t))
      (successiveCarrierPassage (familyPin Dt L t) (familyWordCable Dt L (keptWord Y (cellWv Y)) t)) (rhat Y g) := by
    cases t with
    | inl o => exact fun a b => rhat_oldNatural Y hg o a b
    | inr s => exact hnew s
  have h1 := h0.split (keptCoord2 q period ((AlphY).rword X₁) ((AlphY).rword (cellWv Y))).symm
    (Equiv.refl _) (familyWordCable_two Dt L ((AlphY).rword X₁) ((AlphY).rword (cellWv Y)) t)
    (reindexCarrierPassage_refl_left _)
  have hd : ∀ p p' (y : WordIdx (fun _ : Fin (Charged.dLetters period) => q) (keptWord Y (cellWv Y)))
      (z : WordIdx (fun _ : Fin (Charged.dLetters period) => q) (keptWord Y X₁) ×
        WordIdx (fun _ : Fin (Charged.dLetters period) => q) (keptWord Y (cellWv Y))), p ≠ p' →
      (rhat Y g).submatrix ((Equiv.refl (oneSlotPt S)).prodCongr (Equiv.refl _))
        ((Equiv.refl (oneSlotPt S)).prodCongr
          (keptCoord2 q period ((AlphY).rword X₁) ((AlphY).rword (cellWv Y))).symm) (p, y) (p', z) = 0 := by
    intro p p' y z hp
    exact pairReadAll_pinDiag Y hg (a := p') (a' := p) hp (cellKeptEquiv Y (cellWv Y) y)
      (cellKeptEquiv Y (X₁ ⊗ cellWv Y) ((keptCoord2 q period ((AlphY).rword X₁) ((AlphY).rword (cellWv Y))).symm z))
  have h2 := Codes.pinRead_passReaderNatural h1 (familyPin_rowUnit Dt L t) hd
  have h3 := Codes.PassReaderNatural.smul (Codes.PassReaderNatural.reindex_letter h2 (centreWvKept Y)) κ
  have e3 : (fun x : openedIdx S (keptWord Y X₁) => κ • (Matrix.of fun y' y =>
      (rhat Y g).submatrix ((Equiv.refl (oneSlotPt S)).prodCongr (Equiv.refl _))
        ((Equiv.refl (oneSlotPt S)).prodCongr
          (keptCoord2 q period ((AlphY).rword X₁) ((AlphY).rword (cellWv Y))).symm)
        (x.1, y') (x.1, (x.2, y))).submatrix (centreWvKept Y) (centreWvKept Y)) = wvReadAct κ g := by
    funext x
    ext y' y
    exact (wvReadAct_eq_rhat κ g x y' y).symm
  rw [← e3]
  exact h3

/-- **The action square on the head letter of the left shore** (Lemma 15.17): on the coordinates of the
opened word of the centre, a word equal to the opened word of `X₁`, the pin reading of a right action on `Wᵛ` is
natural for the passage of every code through `l(L, −1)`, the line the cable of the opened word. -/
theorem wvReadAct_hActZ_left {X₁ : Detectors.Alpha.AWords (LObjY)} (hw : (Dt RNatSort.centre).word = keptWord Y X₁)
    (κ : ℂ) {g : X₁ ⊗ cellWv Y ⟶ cellWv Y} (hg : g.hom ∈ (EActY).actual)
    (hnew : ∀ s, OnePassHom ((Dt s).cable (keptWord Y (X₁ ⊗ cellWv Y))) ((Dt s).cable (keptWord Y (cellWv Y)))
      (rhat Y g))
    (t : Bool ⊕ RNatSort) :
    PassReaderNatural ((pairFirstCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' 0).pass t)
      ((openedCodeOpening Dt L RNatSort.centre).cable t) (fun w => wvReadAct κ g (wordCastAt Y hw w)) := by
  have h := Codes.PassReaderNatural.reindex_line (wvReadAct_natural L κ hg hnew t) (wordCastAt Y hw)
  rw [familyCable_cast Dt L hw t] at h
  refine Codes.PassReaderNatural.congr_pass ?_ (pairFirst0_block_wv (Y := Y) L t)
  rw [show (openedCodeOpening Dt L RNatSort.centre).cable t = _ from familyCable_eq Dt L RNatSort.centre t]
  exact h

/-- The unitary of the grade of the head letter `l(R, 1)` of the right shore. -/
abbrev rightHeadSrc : Matrix (Fin q) (Fin q) ℂ :=
  srcMat D (Charged.keptGradeOf period (Charged.chargeOf period (Charged.dletter period true Degree.one))
    (Charged.isKeptD_one period true))

/-- **The action square of the conjugate action on the head letter of the right shore**
(Lemma 15.17): `l(R, 1)` passes every code as `l(L, −1)` read along the unitary of its grade, so the action conjugated
by that unitary is natural there. -/
theorem wvReadAct_hActZ_right (M : pair.ShoreMatrices C finite S.charts)
    (hV : ∀ t m, (Dt t).passV m = restrictProbePassage (srcMat D m) ((Dt t).passW m))
    {X₁ : Detectors.Alpha.AWords (LObjY)} (hw : (Dt RNatSort.centre).word = keptWord Y X₁)
    (κ : ℂ) {g : X₁ ⊗ cellWv Y ⟶ cellWv Y} (hg : g.hom ∈ (EActY).actual)
    (hnew : ∀ s, OnePassHom ((Dt s).cable (keptWord Y (X₁ ⊗ cellWv Y))) ((Dt s).cable (keptWord Y (cellWv Y)))
      (rhat Y g))
    (t : Bool ⊕ RNatSort) :
    PassReaderNatural ((pairFirstCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' 1).pass t)
      ((openedCodeOpening Dt L RNatSort.centre).cable t)
      (Codes.conjAct (rightHeadSrc (D := D) (period := period)) (fun w => wvReadAct κ g (wordCastAt Y hw w))) :=
  Codes.PassReaderNatural.conjAct (wvReadAct_hActZ_left L hw κ hg hnew t) (srcMat_unitary M _)
    (fun a c => pairOneFirst_block L M hV t a c)

/-- **The action of the coordinates of the opened word of the centre on the head letters**:
the pin reading of a right action on `Wᵛ` on `l(L, −1)`, its conjugate by the unitary of the grade of `l(R, 1)` on
`l(R, 1)`. -/
def headReadAct {X₁ : Detectors.Alpha.AWords (LObjY)} (hw : (Dt RNatSort.centre).word = keptWord Y X₁) (κ : ℂ)
    (g : X₁ ⊗ cellWv Y ⟶ cellWv Y) : Fin 2 → openedIdx S (Dt RNatSort.centre).word → Matrix (Fin q) (Fin q) ℂ :=
  ![fun w => wvReadAct κ g (wordCastAt Y hw w),
    Codes.conjAct (rightHeadSrc (D := D) (period := period)) (fun w => wvReadAct κ g (wordCastAt Y hw w))]

/-- **The action square of the head actions** (Lemma 15.17). -/
theorem headReadAct_hActZ (M : pair.ShoreMatrices C finite S.charts)
    (hV : ∀ t m, (Dt t).passV m = restrictProbePassage (srcMat D m) ((Dt t).passW m))
    {X₁ : Detectors.Alpha.AWords (LObjY)} (hw : (Dt RNatSort.centre).word = keptWord Y X₁)
    (κ : ℂ) {g : X₁ ⊗ cellWv Y ⟶ cellWv Y} (hg : g.hom ∈ (EActY).actual)
    (hnew : ∀ s, OnePassHom ((Dt s).cable (keptWord Y (X₁ ⊗ cellWv Y))) ((Dt s).cable (keptWord Y (cellWv Y)))
      (rhat Y g)) :
    ∀ j t, PassReaderNatural ((pairFirstCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' j).pass t)
      ((openedCodeOpening Dt L RNatSort.centre).cable t) (headReadAct hw κ g j) := by
  intro j t
  fin_cases j
  · exact wvReadAct_hActZ_left L hw κ hg hnew t
  · exact wvReadAct_hActZ_right L M hV hw κ hg hnew t

/-- **The action of the coordinates of the opened word of the centre on the head letters at the cell**: the turned action of the centre `centreTurnAct κ e` on `l(L, −1)`, `Ūᴴ (centreTurnAct κ e) Ū` on
`l(R, 1)`, `Ū` the unitary of the grade of `l(R, 1)`. -/
abbrev centreHeadAct (hw : (Dt RNatSort.centre).word = keptWord Y (HostY).obj) (κ : ℂ)
    (e : (HostY).obj ⟶ (HostY).obj) : Fin 2 → openedIdx S (Dt RNatSort.centre).word → Matrix (Fin q) (Fin q) ℂ :=
  headReadAct hw κ (centreTurn Y e)

/-- The head action of the centre at `0`. -/
theorem centreHeadAct_zero (hw : (Dt RNatSort.centre).word = keptWord Y (HostY).obj) (κ : ℂ)
    (e : (HostY).obj ⟶ (HostY).obj) (w : openedIdx S (Dt RNatSort.centre).word) :
    centreHeadAct hw κ e 0 w = centreTurnAct Y κ e (wordCastAt Y hw w) :=
  rfl

/-- The head action of the centre at `1`. -/
theorem centreHeadAct_one (hw : (Dt RNatSort.centre).word = keptWord Y (HostY).obj) (κ : ℂ)
    (e : (HostY).obj ⟶ (HostY).obj) :
    centreHeadAct hw κ e 1 = Codes.conjAct (rightHeadSrc (D := D) (period := period))
      (fun w => centreTurnAct Y κ e (wordCastAt Y hw w)) :=
  rfl

/-- **The action square `hActZ` of the centre at the cell** (Lemma 15.17): the
action of the coordinates of the opened word of the centre on the head letter of either shore is natural for the
passage of every code through the head letter, the line the cable of the opened word; the outer codes by old
naturality, the new codes from the naturality of the reading of the turned action for their cables. -/
theorem centreHeadAct_hActZ (M : pair.ShoreMatrices C finite S.charts)
    (hV : ∀ t m, (Dt t).passV m = restrictProbePassage (srcMat D m) ((Dt t).passW m))
    (hw : (Dt RNatSort.centre).word = keptWord Y (HostY).obj) (κ : ℂ)
    {e : (HostY).obj ⟶ (HostY).obj} (he : e.hom ∈ (EActY).actual)
    (hnew : ∀ s, OnePassHom ((Dt s).cable (keptWord Y ((HostY).obj ⊗ cellWv Y)))
      ((Dt s).cable (keptWord Y (cellWv Y))) (rhat Y (centreTurn Y e))) :
    ∀ j t, PassReaderNatural ((pairFirstCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' j).pass t)
      ((openedCodeOpening Dt L RNatSort.centre).cable t) (centreHeadAct hw κ e j) :=
  headReadAct_hActZ L M hV hw κ (centreTurn_actual Y he) hnew

end RNatCell

end SymPlGH.Evaluation.Odd.Record
