module

public import SymPlGH.Evaluation.Ordinary.Record.Q.QCouponKernels
public import SymPlGH.Evaluation.Ordinary.Record.Q.QCmpBlocks
public import SymPlGH.Evaluation.Ordinary.Record.Q.Notation

/-!
# The widths of the programs of the coded coupons of type Q

A coupon is tabulated at the full list of labels of its incident faces (Lemma 17.27).

The moves at the twist `0` of an unreflected coded coupon are the moves of its labelled program over the letters at the
twist (`secMoves_coupon`), and the keyed programs over any labelled letters have the strand widths of their words
(`ribbonFormAtL_cells`). So the programs of the coded coupons are in range from the strand length of their input words
and end at the strand length of their output words (`qCoupon_inRange`, `qCoupon_widthOut`: the hypotheses `hrange` and
`hwidth` of `atomForm_codes` at the coded coupons).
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

section Coupons

variable {G : Type} [CommGroup G] [DecidableEq G] {N : ℕ} {W : Type}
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
  (adjLetter conjLetter : Fin m → Fin m) (adjTab conjTab : Fin R → Fin R) (idL jL : Fin m) (sw : Fin T.letters → ℕ)
  (cupFlag : Fin T.letters → Option ℕ)

open scoped Notation.QTc

variable (hTab : ∀ ℓ, Tab (ℓf ℓ) = TabLc tagTr lineR trXL eJ crd frL frRL frSh plainML σc ℓ)
  (hTabS : ∀ ℓ τ, TabS (ℓf ℓ) τ =
    TabLc tagTr lineR trXL eJ crd (twFrL (qCar ρ) secF τ frL) (twFrRL (qCar ρ) secR τ frRL) frSh plainML σc ℓ)
  (htab : ∀ κ (c : Fin (withReaders T.signature).coupons) τL, tabL (κf κ) (Fin.castAdd T.letters c) τL =
    (ℓf (tabLabc ρ roleOf tagTr lineR trXL eJ x₀ crd frL frRL frSh plainML σc κ c τL).1,
      (tabLabc ρ roleOf tagTr lineR trXL eJ x₀ crd frL frRL frSh plainML σc κ c τL).2))
  (hcov : ∀ c, ρ.coupon (roleOf c) = c)

include hTab hTabS htab hcov in
/-- **The program of an unreflected coded coupon is in range from the strand length of its input word** (the
hypothesis `hrange` of `atomForm_codes` at the coded coupons). -/
theorem qCoupon_inRange (c : Fin (withReaders T.signature).coupons) (rs : TagRefsL (1 + 2 * N))
    (z : List (Fin d) × List (Fin d)) :
    InRange (secMoves Tab TabS tabL z 0 (qAtomQC QTc (false, Fin.castAdd T.letters c, rs)))
      (strandLen (sOf ρ) (qInpQ ρ (false, Fin.castAdd T.letters c, rs))) := by
  rw [secMoves_coupon ρ roleOf tagTr lineR trXL eJ x₀ crd frL frRL frSh plainML σc secF secR Tab TabS tabL ℓf κf
    adjLetter conjLetter adjTab conjTab idL jL sw cupFlag hTab hTabS htab c rs z 0,
    show qInpQ ρ (false, Fin.castAdd T.letters c, rs) = _ from (qWords_coupon_inp ρ c).symm]
  exact (ribbonFormAtL_cells ρ roleOf tagTr lineR trXL eJ x₀ crd (twFrL (qCar ρ) secF 0 frL)
    (twFrRL (qCar ρ) secR 0 frRL) frSh plainML σc (fun _ => 0) hcov (refConfigL z rs)).inRange c

include hTab hTabS htab hcov in
/-- **The program of an unreflected coded coupon ends at the strand length of its output word** (the hypothesis
`hwidth` of `atomForm_codes` at the coded coupons). -/
theorem qCoupon_widthOut (c : Fin (withReaders T.signature).coupons) (rs : TagRefsL (1 + 2 * N))
    (z : List (Fin d) × List (Fin d)) :
    widthOut (secMoves Tab TabS tabL z 0 (qAtomQC QTc (false, Fin.castAdd T.letters c, rs)))
      (strandLen (sOf ρ) (qInpQ ρ (false, Fin.castAdd T.letters c, rs))) =
      strandLen (sOf ρ) (qOutQ ρ (false, Fin.castAdd T.letters c, rs)) := by
  rw [secMoves_coupon ρ roleOf tagTr lineR trXL eJ x₀ crd frL frRL frSh plainML σc secF secR Tab TabS tabL ℓf κf
    adjLetter conjLetter adjTab conjTab idL jL sw cupFlag hTab hTabS htab c rs z 0,
    show qInpQ ρ (false, Fin.castAdd T.letters c, rs) = _ from (qWords_coupon_inp ρ c).symm,
    show qOutQ ρ (false, Fin.castAdd T.letters c, rs) = _ from (qWords_coupon_out ρ c).symm]
  exact (ribbonFormAtL_cells ρ roleOf tagTr lineR trXL eJ x₀ crd (twFrL (qCar ρ) secF 0 frL)
    (twFrRL (qCar ρ) secR 0 frRL) frSh plainML σc (fun _ => 0) hcov (refConfigL z rs)).widthOut c

end Coupons

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
