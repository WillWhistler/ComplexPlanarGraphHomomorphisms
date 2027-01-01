module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellSlotReadings
public import SymPlGH.Evaluation.Odd.Fine.BaseWordTwistTransport
public import SymPlGH.Evaluation.Odd.Record.Cell.CellSlotTwist
public import SymPlGH.Evaluation.Odd.Record.Shore.ShoreFamLeftActual
public import SymPlGH.Evaluation.Odd.Record.R.RNatLines
public import SymPlGH.Evaluation.Odd.Detectors.Alpha.LiftCrossTwist
public import SymPlGH.Evaluation.Odd.Detectors.Alpha.RealizedTensor
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The slot conjugates of the maps of the words of the cell as twisted conjugates (Lemmas 13.27 and 15.17)

Lemma 13.27, Lemma 15.17 (the slot conjugates of the
actual maps, the transported lifts).

At the cell, a map of words over the alphabet of the cell whose realization transported to the base words is the
conjugate `U_v φ U_uᴴ` of that of a map with opened transport `X`, by the twisted unitaries of the base words, has
opened transport the slot conjugate `α_g X α_gᴴ` (`OpenedTr.twist`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.OrderedCoordinateMatrix
open scoped Kronecker

/-! ### Maps of words carried by the twisted unitaries of their realization words -/

/-- If `W_V R = R' W_U` for unitaries `W_U`, `W_V`, then `W_U Rᴴ = R'ᴴ W_V`. -/
theorem twist_conjTranspose {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    {WU : Matrix m m ℂ} {WV : Matrix n n ℂ} {R R' : Matrix n m ℂ} (hU : WU * WUᴴ = 1) (hV : WVᴴ * WV = 1)
    (h : WV * R = R' * WU) : WU * Rᴴ = R'ᴴ * WV := by
  have e := congrArg Matrix.conjTranspose h
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul] at e
  calc WU * Rᴴ = WU * (Rᴴ * WVᴴ) * WV := by simp only [Matrix.mul_assoc, hV, Matrix.mul_one]
    _ = WU * WUᴴ * R'ᴴ * WV := by rw [e]; simp only [Matrix.mul_assoc]
    _ = R'ᴴ * WV := by rw [hU, Matrix.one_mul]

/-- The intertwining of a product of three maps from the intertwinings of the factors. -/
theorem twist_three {a b c d : Type*} [Fintype a] [Fintype b] [Fintype c] [Fintype d]
    {W₁ : Matrix a a ℂ} {X₁ : Matrix b b ℂ} {X₂ : Matrix c c ℂ} {W₂ : Matrix d d ℂ} {H : Matrix b a ℂ}
    {T T' : Matrix c b ℂ} {I : Matrix d c ℂ} (hH : X₁ * H = H * W₁) (hT : X₂ * T = T' * X₁)
    (hI : W₂ * I = I * X₂) : W₂ * (I * T * H) = (I * T' * H) * W₁ := by
  calc W₂ * (I * T * H) = I * (X₂ * T) * H := by simp only [← Matrix.mul_assoc, hI]
    _ = I * T' * (X₁ * H) := by rw [hT]; simp only [Matrix.mul_assoc]
    _ = (I * T' * H) * W₁ := by rw [hH]; simp only [Matrix.mul_assoc]

section RealizeCarried

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} {a : K ≃⋆ₐ[ℂ] K}
  {L₀ : Type} {read : L₀ → BimCat F} {act : ActualClass (ReadWords.dagger read (BimCat.bimMonoidalDagger (F := F)))}
  (D : ChainData (ReadWords.dagger read (BimCat.bimMonoidalDagger (F := F))) act)
  (uL : ∀ b, BimCat.TwistIso a (Words.real read (D.letter b)) (Words.real read (D.letter b)))
  {L : Type} (A : Detectors.Alpha.Realized D L)

/-- **Two maps of words over a realized alphabet carried into each other by the twisted unitaries of their
realization words**: `W_V r(φ) = r(φ') W_U`. -/
def realizeCarried {U V : FreeMonoidalCategory L}
    (φ φ' : Detectors.Alpha.aread A.obj U ⟶ Detectors.Alpha.aread A.obj V) : Prop :=
  (BimCat.wordTwist D D uL (A.rword V)).U * BimCat.mat (A.realize φ).hom =
    BimCat.mat (A.realize φ').hom * (BimCat.wordTwist D D uL (A.rword U)).U

variable {D uL A}

include uL in
/-- The append isomorphism of two words is carried by the twisted unitaries of the words. -/
theorem appendHom_twist (T T' : List Bool) :
    ((BimCat.wordTwist D D uL T).tensor (BimCat.wordTwist D D uL T')).U * BimCat.mat (D.appendIso T T').hom.hom =
      BimCat.mat (D.appendIso T T').hom.hom * (BimCat.wordTwist D D uL (T ++ T')).U := by
  have hA := BimCat.appendInv_twist D uL T T'
  have e₁ : BimCat.mat (D.appendIso T T').hom.hom * BimCat.mat (D.appendIso T T').inv.hom = 1 := by
    rw [← BimCat.mat_comp, ← InducedCategory.comp_hom, Iso.inv_hom_id]
    rfl
  have e₂ : BimCat.mat (D.appendIso T T').inv.hom * BimCat.mat (D.appendIso T T').hom.hom = 1 := by
    rw [← BimCat.mat_comp, ← InducedCategory.comp_hom, Iso.hom_inv_id]
    rfl
  calc ((BimCat.wordTwist D D uL T).tensor (BimCat.wordTwist D D uL T')).U * BimCat.mat (D.appendIso T T').hom.hom
      = BimCat.mat (D.appendIso T T').hom.hom * (BimCat.mat (D.appendIso T T').inv.hom *
          ((BimCat.wordTwist D D uL T).tensor (BimCat.wordTwist D D uL T')).U) *
            BimCat.mat (D.appendIso T T').hom.hom := by
        rw [← Matrix.mul_assoc, e₁, Matrix.one_mul]
    _ = BimCat.mat (D.appendIso T T').hom.hom * (BimCat.wordTwist D D uL (T ++ T')).U := by
        rw [← hA, Matrix.mul_assoc, Matrix.mul_assoc, e₂, Matrix.mul_one]

end RealizeCarried

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.PcY Notation.passcY Notation.LObjY Notation.AlphY Notation.RngY Notation.CBaseY
  Notation.jCY Notation.TrWY Notation.ExtCY_2 Notation.EDagY Notation.BTw_BWd_etc

/-- **The twisted unitaries of the letters `W`, `Wᵛ` of the cell** under a slot permutation `g` Lemma 13.27: the slot
action on the opened wire and on its genuine dual. -/
def cellLetterTwist (g : SlotPerm (S.outer.slotCount Y.O.sort)) : ∀ b : Bool,
    BimCat.TwistIso (cornerSlotAut Y.O.res (corner_one Y.O.res) Y.h_vv g)
      (Words.real (ERY) ((ExtCY).letter b)) (Words.real (ERY) ((ExtCY).letter b))
  | false => (twistCarrier Y.O.res (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) Y.h_vv g Y.M.L1
      (cpass_whole Y.O.res Y.M.L1)).u
  | true => (twistCarrier Y.O.res (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) Y.h_vv g Y.M.L1
      (cpass_whole Y.O.res Y.M.L1)).u.dual

open scoped Notation.uLC_WTw

variable (g : SlotPerm (S.outer.slotCount Y.O.sort))

/-- The twisting unitary of the word of a letter, times the slot conjugate matrix of the letter, is
    the slot conjugate matrix times the letter twist `uLC b`. -/
theorem cellLetterJ_twist (b : Bool) :
    (BTw (BWd ((ExtCY).letter b))).U * BimCat.mat (ReadWords.extJ (jCY) ((ExtCY).letter b)) =
      BimCat.mat (ReadWords.extJ (jCY) ((ExtCY).letter b)) * (uLC b).U := by
  cases b
  · exact cellLetter_J Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.DL)
      (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv)
      (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1) (cpass_whole Y.O.res Y.M.Rv)
      (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL Y.lastSlotL_spec Y.lastSlotR
      Y.lastSlotR_spec Y.hw Y.h_vv ((Y.lastSlotL, Y.lastSlotR)) g false
  · exact cellLetter_J Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.DL)
      (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv)
      (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1) (cpass_whole Y.O.res Y.M.Rv)
      (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL Y.lastSlotL_spec Y.lastSlotR
      Y.lastSlotR_spec Y.hw Y.h_vv ((Y.lastSlotL, Y.lastSlotR)) g true

/-- The twisting unitary of the word of `T`, times the slot conjugate matrix of the word, is the
    slot conjugate matrix times the word twist `WTw T`. -/
theorem cellJ_twist_list (T : List Bool) :
    (BTw (BWd ((ExtCY).wordObj T))).U * BimCat.mat (ReadWords.extJ (jCY) ((ExtCY).wordObj T)) =
      BimCat.mat (ReadWords.extJ (jCY) ((ExtCY).wordObj T)) * (WTw T).U := by
  induction T with
  | nil => exact (Matrix.mul_one _).trans (Matrix.one_mul _).symm
  | cons b T ih =>
    exact BimCat.TwistIso.tensorHom_comm (uLC b) (BTw (BWd ((ExtCY).letter b)))
      (WTw T) (BTw (BWd ((ExtCY).wordObj T))) (Y.cellLetterJ_twist g b) ih

/-- **A map conjugated by unitaries intertwined with the slot actions by isometries is read in the base words as the
conjugate by the slot actions**: if `B_U J_U = J_U W_U`, `B_V J_V = J_V W_V` and `W_V F = F' W_U` with `W_U` unitary,
then `J_V F' J_Uᴴ = B_V (J_V F J_Uᴴ) B_Uᴴ`. -/
theorem baseConj_of_twist {bU bV wU wV : Type*} [Fintype bU] [Fintype bV] [Fintype wU] [Fintype wV]
    [DecidableEq wU] {JU : Matrix bU wU ℂ} {JV : Matrix bV wV ℂ} {WU : Matrix wU wU ℂ} {WV : Matrix wV wV ℂ}
    {BU : Matrix bU bU ℂ} {BV : Matrix bV bV ℂ} {F F' : Matrix wV wU ℂ} (hWU : WU * WUᴴ = 1)
    (hJU : BU * JU = JU * WU) (hJV : BV * JV = JV * WV) (hF : WV * F = F' * WU) :
    JV * F' * JUᴴ = BV * (JV * F * JUᴴ) * BUᴴ := by
  have e : F' = WV * F * WUᴴ := by
    rw [hF, Matrix.mul_assoc, hWU, Matrix.mul_one]
  have e₂ : JUᴴ * BUᴴ = WUᴴ * JUᴴ := by
    rw [← Matrix.conjTranspose_mul, ← Matrix.conjTranspose_mul, hJU]
  rw [e]
  simp only [Matrix.mul_assoc]
  rw [e₂, ← Matrix.mul_assoc BV, hJV]
  simp only [Matrix.mul_assoc]

/-- The matrix of a map conjugated by two maps of bimodules, `Jᴴ φ J'`. -/
theorem mat_adjoint_comp_comp {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}
    {X X' Z Z' : BimCat F} (J : X ⟶ X') (J' : Z ⟶ Z') (φ : X ⟶ Z) :
    BimCat.mat ((BimCat.bimMonoidalDagger (F := F)).adjoint J ≫ φ ≫ J') =
      BimCat.mat J' * BimCat.mat φ * (BimCat.mat J)ᴴ := by
  rw [BimCat.mat_comp, BimCat.mat_comp, mat_bimDagger_adjoint, Matrix.mul_assoc]

/-- The reading of a map of words in the base words is the reading of its realization conjugated by the isometries
of the realization words into their base words. -/
theorem mat_extHom_realize {U V : Detectors.Alpha.AWords (LObjY)} (F : U ⟶ V) :
    BimCat.mat (ReadWords.extHom (jCY) ((AlphY).realize F.hom)).hom =
      BimCat.mat (ReadWords.extJ (jCY) ((ExtCY).wordObj ((AlphY).rword V))) *
        BimCat.mat ((AlphY).realize F.hom).hom *
        (BimCat.mat (ReadWords.extJ (jCY) ((ExtCY).wordObj ((AlphY).rword U))))ᴴ := by
  exact mat_adjoint_comp_comp (ReadWords.extJ (jCY) ((ExtCY).wordObj ((AlphY).rword U)))
    (ReadWords.extJ (jCY) ((ExtCY).wordObj ((AlphY).rword V))) ((AlphY).realize F.hom).hom

/-- **Two maps of words of the cell carried into each other by the twisted unitaries of the realization words**
under a slot permutation `g` Lemma 13.27. -/
abbrev TwCarried {U V : Detectors.Alpha.AWords (LObjY)}
    (φ φ' : Detectors.Alpha.aread (LObjY) U ⟶ Detectors.Alpha.aread (LObjY) V) : Prop :=
  realizeCarried (ExtCY) (uLC) (AlphY) φ φ'

set_option maxHeartbeats 1400000 in
/-- **A map of words of the cell whose realization is carried by the twisted unitaries of the realization words to
that of another has as opened transport the slot conjugate of that of the other** (Lemma 13.27): for any two words
`U`, `V` over the alphabet of the cell, if `F` has opened transport `X` and `W_V r(F) = r(F') W_U` for the twisted
unitaries `W` of the realization words, then `F'` has opened transport `α_g X α_gᴴ`. -/
theorem openedTr_twist_words {U V : Detectors.Alpha.AWords (LObjY)} {F F' : U ⟶ V}
    {X : Matrix (Fin Y.O.k × Fine.wordTy (YB) ((CBaseY) V)) (Fin Y.O.k × Fine.wordTy (YB) ((CBaseY) U)) ℂ}
    (h : OpenedTr Y F X)
    (hF : Y.TwCarried g F.hom F'.hom) :
    OpenedTr Y F' (kronConj (Y.O.res.α g) X) := by
  refine OpenedTr.twist Y g h ?_
  rw [Y.mat_extHom_realize F', Y.mat_extHom_realize F]
  exact baseConj_of_twist (WTw ((AlphY).rword U)).mul_adj (Y.cellJ_twist_list g ((AlphY).rword U))
    (Y.cellJ_twist_list g ((AlphY).rword V)) hF


end RNatCell

end SymPlGH.Evaluation.Odd.Record
