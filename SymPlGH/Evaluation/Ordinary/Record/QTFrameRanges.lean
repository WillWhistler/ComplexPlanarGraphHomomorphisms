module

public import SymPlGH.Evaluation.Ordinary.Record.Q.QCouponWidths
public import SymPlGH.Evaluation.Ordinary.Record.Q.QCouponShifts
public import SymPlGH.Evaluation.Ordinary.Record.QTFrameAlphabet
public import SymPlGH.Evaluation.Ordinary.Record.Notation

/-!
# The ranges, widths and shifts of the codes of the T-frame of type Q

A coupon is tabulated at the full list of labels of its incident faces (Lemma 17.27).

With the strand widths `sOf` as the widths of the cups, the unreflected codes of the table of kinds `qTM` are in range
from the strand length of their input words and end at the strand length of their output words: at a coupon code by
`qCoupon_inRange` and `qCoupon_widthOut`, at a cup code by `range_qTM_cup` (`qTM_inRange`, `qTM_widthOut`: the
hypotheses `hrange` and `hwidth` of `atomForm_codes_on`). The programs of the coupons read in any alphabet have the
shift `0` (`qTM_prog0`), and with the shifts of the slots zero so have the cells of the T-frame at every kind
(`tfTabL_shift`): the hypotheses `hprog0` and `htab0` of `hH_qTM_zero`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Odd.Record Strand LabelProp CodeLegs
open Matrix
open scoped Matrix BigOperators

section Ranges

variable {G : Type} [CommGroup G] [DecidableEq G] {N : ℕ} [NeZero N] {W : Type}
  {Lp : PlanarCounting.Statement.ExactFieldPresentation}
  {T : TypedRecordTables Lp} (ρ : CompiledRoles T N W) (roleOf : Fin T.signature.coupons → CompiledRole N W)
  [NeZero T.letters]
  {n : ℕ} {d : ℕ} [NeZero d] (tagTr : Fin d → G)
  {J₀ : Type} [Fintype J₀] [DecidableEq J₀] [MulAction G J₀] (lineR : LineLetter N → Equiv.Perm J₀)
    (trXL : Bool → J₀ → J₀ → G)
  {nJ : ℕ} (eJ : J₀ ≃ Fin nJ) (x₀ : J₀)
  {sd : ℕ} [NeZero sd] (crd : G × Fin n ↪ Fin sd)
  (frL : Slot N T.letters T.signature.coupons → Fin d → Fin d → Fin d → J₀ →
      Matrix (Fin n) (Fin n) Lp.K)
  (frRL : Slot N T.letters T.signature.coupons → Fin d → G → J₀ → Matrix (Fin n) (Fin n) Lp.K)
  (frSh : Slot N T.letters T.signature.coupons → Config d → J₀ → ZMod 2)
  (plainML : Slot N T.letters T.signature.coupons → J₀ → Matrix (Fin sd) (Fin sd) Lp.K) (σc : Lp.K →+* Lp.K)
  (secF : Slot N T.letters T.signature.coupons → Fin d → Fin d → Fin d → J₀ → Fin n × Fin n → Fin 2)
  (secR : Slot N T.letters T.signature.coupons → Fin d → G → J₀ → Fin n × Fin n → Fin 2)
  [NeZero (closedSlots N T * posBound ρ roleOf (d := d))]
  {m R : ℕ} [NeZero R] (Tab : Fin m → Matrix (Fin sd) (Fin sd) Lp.K)
  (TabS : Fin m → Fin 2 → Matrix (Fin sd) (Fin sd) Lp.K)
  (tabL : Fin R → Fin ((withReaders T.signature).coupons + T.letters) → ConfigL d (1 + 2 * N) → Fin m × ZMod 2)
  (ℓf : Fin (lettersOfL 2 (closedSlots N T) d nJ) → Fin m)
  (κf : Fin (closedSlots N T * posBound ρ roleOf (d := d)) → Fin R)
  (adjLetter conjLetter : Fin m → Fin m) (adjTab conjTab : Fin R → Fin R) (idL jL : Fin m)
  (cupFlag : Fin T.letters → Option ℕ)

open scoped Notation.QTs

variable (hTab : ∀ ℓ, Tab (ℓf ℓ) = TabLc tagTr lineR trXL eJ crd frL frRL frSh plainML σc ℓ)
  (hTabS : ∀ ℓ τ, TabS (ℓf ℓ) τ =
    TabLc tagTr lineR trXL eJ crd (twFrL (qCar ρ) secF τ frL) (twFrRL (qCar ρ) secR τ frRL) frSh plainML σc ℓ)
  (htab : ∀ κ (c : Fin (withReaders T.signature).coupons) τL, tabL (κf κ) (Fin.castAdd T.letters c) τL =
    (ℓf (tabLabc ρ roleOf tagTr lineR trXL eJ x₀ crd frL frRL frSh plainML σc κ c τL).1,
      (tabLabc ρ roleOf tagTr lineR trXL eJ x₀ crd frL frRL frSh plainML σc κ c τL).2))
  (hcov : ∀ c, ρ.coupon (roleOf c) = c) (hid : Tab idL = 1) (hck : ∀ a j, cupFlag a = some j → sOf ρ a ≤ j)

include hTab hTabS htab hcov hid hck in
/-- **Every unreflected code of the table of kinds is in range from the strand length of its input word** (the
hypothesis `hrange` of `atomForm_codes_on`): the coupon codes by `qCoupon_inRange`, the cup codes by
`range_qTM_cup`. -/
theorem qTM_inRange (a : Fin ((withReaders T.signature).coupons + T.letters) × TagRefsL (1 + 2 * N))
    (z : List (Fin d) × List (Fin d)) :
    InRange (secMoves Tab TabS tabL z 0 (qAtomQC QTs (false, a))) (strandLen (sOf ρ) (qInpQ ρ (false, a))) := by
  obtain ⟨k, rs⟩ := a
  induction k using Fin.addCases with
  | left c =>
    exact qCoupon_inRange ρ roleOf tagTr lineR trXL eJ x₀ crd frL frRL frSh plainML σc secF secR Tab TabS tabL ℓf
      κf adjLetter conjLetter adjTab conjTab idL jL (sOf ρ) cupFlag hTab hTabS htab hcov c rs z
  | right a' =>
    exact (range_qTM_cup ρ Tab TabS tabL z adjLetter conjLetter adjTab conjTab idL jL
      (fun c => (progsLc ρ roleOf (d := d) (nJ := nJ) c).map (mapEntry ℓf κf)) (xFlagC ρ roleOf) (sOf ρ) cupFlag
      hid hck a' (sOf_qDualLetter ρ a') rs 0).1

include hTab hTabS htab hcov hid hck in
/-- **Every unreflected code of the table of kinds ends at the strand length of its output word** (the hypothesis
`hwidth` of `atomForm_codes_on`). -/
theorem qTM_widthOut (a : Fin ((withReaders T.signature).coupons + T.letters) × TagRefsL (1 + 2 * N))
    (z : List (Fin d) × List (Fin d)) :
    widthOut (secMoves Tab TabS tabL z 0 (qAtomQC QTs (false, a))) (strandLen (sOf ρ) (qInpQ ρ (false, a))) =
      strandLen (sOf ρ) (qOutQ ρ (false, a)) := by
  obtain ⟨k, rs⟩ := a
  induction k using Fin.addCases with
  | left c =>
    exact qCoupon_widthOut ρ roleOf tagTr lineR trXL eJ x₀ crd frL frRL frSh plainML σc secF secR Tab TabS tabL ℓf
      κf adjLetter conjLetter adjTab conjTab idL jL (sOf ρ) cupFlag hTab hTabS htab hcov c rs z
  | right a' =>
    exact (range_qTM_cup ρ Tab TabS tabL z adjLetter conjLetter adjTab conjTab idL jL
      (fun c => (progsLc ρ roleOf (d := d) (nJ := nJ) c).map (mapEntry ℓf κf)) (xFlagC ρ roleOf) (sOf ρ) cupFlag
      hid hck a' (sOf_qDualLetter ρ a') rs 0).2

/-- **The programs of the coupons read in any alphabet have the shift `0`** (the hypothesis `hprog0` of
`hH_qTM_zero`). -/
theorem qTM_prog0 (c : Fin (withReaders T.signature).coupons)
    (e : LocalEntry m R) (he : e ∈ (progsLc ρ roleOf (d := d) (nJ := nJ) c).map (mapEntry ℓf κf)) :
    e.1.2.2.2 = 0 :=
  progsLc_map_shift ρ roleOf ℓf κf c e he

end Ranges

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
