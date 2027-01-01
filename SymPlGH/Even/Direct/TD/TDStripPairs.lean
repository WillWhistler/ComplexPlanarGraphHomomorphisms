module

public import SymPlGH.Even.Direct.TD.TDWalkPairs
public import SymPlGH.Even.Direct.TD.TDStripOutputs

/-!
# The strips of the island cores keep the input terms keyed

Lemma 14.37 (the strip update cached by decorated address), with
Lemma 14.36, at the typed datum, read in the labelled frame of Lemmas 14.24 and 14.34.

The output handle with the strips on their oracle values (`tdHoutLS`) keeps the output of a strip coupon on its oracle
value: on a pair of runs `x y`, the first run, the part of the output between the runs as an explicit word, and the
second run (`stripOutT`). The output is keyed at the left lift of the output word (`keyedAt_tdHoutLS`) when the first
run is keyed at that lift and the second at the left lift of its letters before the right lift (`StripsKeyed`), the
output having the letters of the output word: the explicit part, carrying no reference, then sits between the two
lifts. At every other node the handle is `tdHoutL` (`keyedAt_tdHoutL`). So the output walk with the strips on their
oracle values keeps the input terms keyed (`keyedAt_outOL_tdS`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Odd.Record.EvenProg (NoDupRef)
open PlanarCounting.Statement (ExactFieldPresentation)

section Strips

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  {T : LiftedLetters RT R₀.letters H} (lo : Letter → Fin R₀.letters) (tl : Letter → H → Letter)
  (loT : Letter → Fin RT.letters) {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {readers : Fin R₀.letters → ℕ} {hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist T A act readers hreaders τ)
  (st : ℕ × ℕ → H × Fin R₀.letters) (P : DecoProgram) (pv : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H)
  (Γ : Subgroup (RT.Perms ⋊[actHom hτ.act hτ.mul] H))
  (D₀ : DecoReading R₀) (untyped : Fin RT.letters → Fin R₀.letters)
  (hcount : ∀ a, R₀.readerCount (untyped a) = RT.readerCount a) (κ : ℕ → H)
  (hun : ∀ x, RT.readerCount x = readers (untyped x))
  (hpos : ∀ a, 0 < readers a) (hlo : ∀ x l, loT (tl x l) = T.lo l (lo x))
  (hdual : ∀ x l, tl (dualLetter x) (T.σ (lo x) * l) = dualLetter (tl x l))
  (hsd : ∀ y, RT.letterSort (loT (dualLetter y)) = RT.letterSort (loT y))
  (hmate : ∀ x, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹)
  (hκ : ∀ i u, TypesNode T lo st (fun h => (pv h).right) P i u → TypesNode T lo st (fun h => (pv h).right) P i (κ i))
  (hΓ : ∀ h, pv h ∈ Γ) (hunlo : ∀ l a, untyped (T.lo l a) = a) (hS : T.ActsOnSorts readers hreaders act)
  (hcons : ∀ (a : ℕ) (m : RT.Perms) (b : Bool),
    SelWord.letters (DecoSel.den (typedDecoProgram T lo tl P)
      (tdReading D₀ loT untyped hcount (fun h => (pv h).left) P act κ) (.ref a m b)) =
    T.word ((SelWord.letters (DecoSel.den (typedDecoProgram T lo tl P)
      (tdReading D₀ loT untyped hcount (fun h => (pv h).left) P act κ) (.ref a m b))).map untyped)
      (refLift T untyped (typedDecoProgram T lo tl P)
        (tdReading D₀ loT untyped hcount (fun h => (pv h).left) P act κ) a b))
  {laws : RT.Laws}
  {mat : ∀ k, Matrix (WordIdx T.dim (R₀.signature.output k)) (WordIdx T.dim (R₀.signature.input k)) L.K}
  (I : T.CouponImage mat) (lo₀ : Letter → Fin R₀.letters)
  (table₀ : ℕ → (u v : Word) → Option (OExpr R₀.signature (u.map lo₀) (v.map lo₀))) (ws : WordProgram)
  (couponOut : Fin RT.signature.coupons → RT.Perms → SelWord RT → SelWord RT) (cl : ℕ → Fin RT.letters)
  (tr : Letter → ℕ → ℕ) (trLabel : ℕ) {d : ℕ} (hr : ∀ a, RT.readerCount a ≤ d)
  (couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel readers → TSel readers) (code : RT.Perms ↪ Fin d)
  (X : CompressedExpansion R₀.signature) (stripL : ℕ → Bool)

local notation "PT" => typedDecoProgram T lo tl P
set_option quotPrecheck false in
local notation "DT" => tdReading D₀ loT untyped hcount (fun h => (pv h).left) P act κ
set_option quotPrecheck false in
local notation "TAL" => liftSelTyped T readers hreaders untyped hun act PT DT hunlo hS hcons

end Strips

end SymPlGH.Record.Direct
