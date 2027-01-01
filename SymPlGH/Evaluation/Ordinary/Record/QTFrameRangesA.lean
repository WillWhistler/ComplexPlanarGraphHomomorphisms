module

public import SymPlGH.Evaluation.Ordinary.Record.QTFrameRanges
public import SymPlGH.Evaluation.Ordinary.Record.Q.QCupCodesA
public import SymPlGH.Evaluation.Ordinary.Record.Notation

/-!
# The ranges of the kinds with the cup of `A` read from a table, and the sectors kept by the inversion

Lemma 17.27 (a relaxed cup bends a reference, `J(g, i) = (g⁻¹, i)`), Section 17 (type
**Q**), Lemma 17.27, Clifford summands.

The unreflected codes of the kinds `qTMA` are in range from the strand lengths of their input words and end at those of
their output words (`qTMA_inRange`, `qTMA_widthOut`): off the cup of `A` they are the codes of `qTM`
(`qTM_inRange`, `qTM_widthOut`), at the cup of `A` by `range_qTMA_cup`. A sector read off the code `crd (g, E a)` of a
strand through the value at `a` (`secReadCode`) is kept by the inversion of the transitions (`secReadCode_jinv`), as the
inversion changes only the grade `g` and the codes are injective.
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

section RangesA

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

  (κ₀ : Fin R)

open scoped Notation.QTs

set_option hygiene false in
local notation "QTA" => qTMA adjLetter conjLetter adjTab conjTab idL jL
  (fun c => (progsLc ρ roleOf (d := d) (nJ := nJ) c).map (mapEntry ℓf κf)) (xFlagC ρ roleOf) (sOf ρ) cupFlag
  (ρ.letter .even) κ₀

variable (hTab : ∀ ℓ, Tab (ℓf ℓ) = TabLc tagTr lineR trXL eJ crd frL frRL frSh plainML σc ℓ)
  (hTabS : ∀ ℓ τ, TabS (ℓf ℓ) τ =
    TabLc tagTr lineR trXL eJ crd (twFrL (qCar ρ) secF τ frL) (twFrRL (qCar ρ) secR τ frRL) frSh plainML σc ℓ)
  (htab : ∀ κ (c : Fin (withReaders T.signature).coupons) τL, tabL (κf κ) (Fin.castAdd T.letters c) τL =
    (ℓf (tabLabc ρ roleOf tagTr lineR trXL eJ x₀ crd frL frRL frSh plainML σc κ c τL).1,
      (tabLabc ρ roleOf tagTr lineR trXL eJ x₀ crd frL frRL frSh plainML σc κ c τL).2))
  (hcov : ∀ c, ρ.coupon (roleOf c) = c) (hid : Tab idL = 1) (hck : ∀ a j, cupFlag a = some j → sOf ρ a ≤ j)

  (hnf : cupFlag (ρ.letter .even) = none)

include hTab hTabS htab hcov hid hck hnf in
/-- **Every unreflected code of the kinds `qTMA` is in range from the strand length of its input word** (the
hypothesis `hrange` of `atomForm_codes_onOf`). -/
theorem qTMA_inRange (a : Fin ((withReaders T.signature).coupons + T.letters) × TagRefsL (1 + 2 * N))
    (z : List (Fin d) × List (Fin d)) :
    InRange (secMoves Tab TabS tabL z 0 (qAtomQC QTA (false, a))) (strandLen (sOf ρ) (qInpQ ρ (false, a))) := by
  obtain ⟨k, rs⟩ := a
  by_cases hk : k = Fin.natAdd (withReaders T.signature).coupons (ρ.letter .even)
  · subst hk
    exact (range_qTMA_cup ρ Tab TabS tabL z adjLetter conjLetter adjTab conjTab idL jL
      (fun c => (progsLc ρ roleOf (d := d) (nJ := nJ) c).map (mapEntry ℓf κf)) (xFlagC ρ roleOf) (sOf ρ) cupFlag
      (ρ.letter .even) κ₀ hid hnf (sOf_qDualLetter ρ _) rs 0).1
  · rw [qAtomQC_qTMA_of_ne adjLetter conjLetter adjTab conjTab idL jL
      (fun c => (progsLc ρ roleOf (d := d) (nJ := nJ) c).map (mapEntry ℓf κf)) (xFlagC ρ roleOf) (sOf ρ) cupFlag
      (ρ.letter .even) κ₀ (false, (k, rs)) hk]
    exact qTM_inRange ρ roleOf tagTr lineR trXL eJ x₀ crd frL frRL frSh plainML σc secF secR Tab TabS tabL ℓf κf
      adjLetter conjLetter adjTab conjTab idL jL cupFlag hTab hTabS htab hcov hid hck (k, rs) z

include hTab hTabS htab hcov hid hck hnf in
/-- **Every unreflected code of the kinds `qTMA` ends at the strand length of its output word** (the hypothesis
`hwidth` of `atomForm_codes_onOf`). -/
theorem qTMA_widthOut (a : Fin ((withReaders T.signature).coupons + T.letters) × TagRefsL (1 + 2 * N))
    (z : List (Fin d) × List (Fin d)) :
    widthOut (secMoves Tab TabS tabL z 0 (qAtomQC QTA (false, a))) (strandLen (sOf ρ) (qInpQ ρ (false, a))) =
      strandLen (sOf ρ) (qOutQ ρ (false, a)) := by
  obtain ⟨k, rs⟩ := a
  by_cases hk : k = Fin.natAdd (withReaders T.signature).coupons (ρ.letter .even)
  · subst hk
    exact (range_qTMA_cup ρ Tab TabS tabL z adjLetter conjLetter adjTab conjTab idL jL
      (fun c => (progsLc ρ roleOf (d := d) (nJ := nJ) c).map (mapEntry ℓf κf)) (xFlagC ρ roleOf) (sOf ρ) cupFlag
      (ρ.letter .even) κ₀ hid hnf (sOf_qDualLetter ρ _) rs 0).2
  · rw [qAtomQC_qTMA_of_ne adjLetter conjLetter adjTab conjTab idL jL
      (fun c => (progsLc ρ roleOf (d := d) (nJ := nJ) c).map (mapEntry ℓf κf)) (xFlagC ρ roleOf) (sOf ρ) cupFlag
      (ρ.letter .even) κ₀ (false, (k, rs)) hk]
    exact qTM_widthOut ρ roleOf tagTr lineR trXL eJ x₀ crd frL frRL frSh plainML σc secF secR Tab TabS tabL ℓf κf
      adjLetter conjLetter adjTab conjTab idL jL cupFlag hTab hTabS htab hcov hid hck (k, rs) z

end RangesA

section SecOfCode

variable {Gq : Type} [_root_.Group Gq] [DecidableEq Gq] {k sd : ℕ} (crd : Gq × Fin k ↪ Fin sd) {Y : Type}
  (E : Y ↪ Fin k) (f : Y → Fin 2)

open Classical in
/-- **A sector read off the code of a strand**: the value `f a` at the strand `crd (g, E a)`, zero off the codes. -/
def secReadCode (v : Fin sd) : Fin 2 :=
  if h : ∃ (g : Gq) (a : Y), v = crd (g, E a) then f (Classical.choose (Classical.choose_spec h)) else 0

/-- **The inversion of the transitions keeps a sector read off the codes.** -/
theorem secReadCode_jinv (v : Fin sd) : secReadCode crd E f (jinv crd v) = secReadCode crd E f v := by
  unfold secReadCode
  by_cases h : ∃ (g : Gq) (a : Y), v = crd (g, E a)
  · obtain ⟨g, a, hv⟩ := h
    have h1 : ∃ (g : Gq) (a : Y), v = crd (g, E a) := ⟨g, a, hv⟩
    have hj : jinv crd v = crd (g⁻¹, E a) := by rw [hv, jinv_crd]
    have h2 : ∃ (g : Gq) (a : Y), jinv crd v = crd (g, E a) := ⟨g⁻¹, a, hj⟩
    rw [dite_eq_left_of_eq_true (eq_true h2), dite_eq_left_of_eq_true (eq_true h1)]
    have e1 := Classical.choose_spec (Classical.choose_spec h1)
    have e2 := Classical.choose_spec (Classical.choose_spec h2)
    have a1 : Classical.choose (Classical.choose_spec h1) = a :=
      E.injective (congrArg Prod.snd (crd.injective (e1.symm.trans hv)))
    have a2 : Classical.choose (Classical.choose_spec h2) = a :=
      E.injective (congrArg Prod.snd (crd.injective (e2.symm.trans hj)))
    rw [a1, a2]
  · have h2 : ¬ ∃ (g : Gq) (a : Y), jinv crd v = crd (g, E a) := by
      rintro ⟨g, a, h'⟩
      exact h ⟨g⁻¹, a, by rw [← jinv_jinv crd v, h', jinv_crd]⟩
    rw [dite_eq_right_of_eq_false (eq_false h2), dite_eq_right_of_eq_false (eq_false h)]

end SecOfCode

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
