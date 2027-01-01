module

public import SymPlGH.Even.Direct.LiftSelRelift
public import SymPlGH.Evaluation.Odd.Record.Even.EvenEvalLiftedRows
public import SymPlGH.Even.Direct.Route.RouteHoutBlocks

/-!
# The output handle of the walk at its input moved by the unit

Lemma 14.37, read in the labelled frame of Lemma 14.24 (a
reference is read at the copy of its node at the lift of its port).

A term retyped from a left lift has no stale token at that lift (`staleRef_retypeRef`): its explicit words are typed
at their lifts and its references point at the copies at the lifts of their ports. On the selected words at the lifts
retyped at every move (`liftSelRelift`) the move by the unit is the retyping from the lift of the move, so at the left
lift of the input of a node, the lift at which the output handle retypes its input, the handle retypes the moved input
to the input it retypes (`rtR_relift_move_one`). So the output handle at the lifts of the nodes gives the same output on
the input moved by the unit at its left lift as on the input (`tdHoutLR_relift_move_one`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section Handles

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {laws : RT.Laws} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters RT R₀.letters H) (readers : Fin R₀.letters → ℕ)
  (hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a)
  (un : Fin RT.letters → Fin R₀.letters) (hun : ∀ x, RT.readerCount x = readers (un x))
  (act : H → RT.Perms → RT.Perms) (PT : DecoProgram) (DT : DecoReading RT) (hunlo : ∀ l a, un (T.lo l a) = a)
  (hS : T.ActsOnSorts readers hreaders act)
  (hcons : ∀ (a : ℕ) (m : RT.Perms) (b : Bool), SelWord.letters (DecoSel.den PT DT (.ref a m b)) =
    T.word ((SelWord.letters (DecoSel.den PT DT (.ref a m b))).map un) (refLift T un PT DT a b))
  (lo : Letter → Fin R₀.letters) (P : DecoProgram)
  (hrtD : ∀ (l : H) (σ : DecoSel RT RT.Perms), EvenProg.NoDupRef σ →
    untypeSel readers un hun (DecoSel.den PT DT (retypeRef T readers hreaders un hun act PT DT lo P l σ)) =
      untypeSel readers un hun (DecoSel.den PT DT σ))

local notation "AL" => liftSelTyped T readers hreaders un hun act PT DT hunlo hS hcons
local notation "AR" => liftSelRelift T readers hreaders un hun act PT DT hunlo hS hcons lo P hrtD

include hunlo hrtD in
/-- **A retyped term has no stale token at the lift it is retyped from**: an explicit word typed at its lifts is typed
at its lifts, a reference moved to the copy at the lift of its port points there, and a concatenation is retyped part
by part, the second part from the lift after the untyped letters of the first, which retyping keeps. -/
alias staleRef_retypeRef := SymPlGH.Record.Direct.staleRef_retypeRef_self

include hrtD in
/-- **At the left lift of its input the retyping of the walk takes the input moved by the unit to the retyped input**
(Lemma 13.25): on `liftSelRelift` the move by `1` keeps the selected word and is the retyping from the lift of the
move, which leaves no stale token, and the retyping of a term without stale tokens is the term. -/
theorem rtR_relift_move_one (hmul : ∀ t a b, act t (a * b) = act t a * act t b) (hact1 : ∀ g, act 1 g = g)
    (ρ l : H) (σ : (AR).Sel) (hl : l = leftLift T.σ (TSel.letters ((AL).den σ)) ρ) :
    rtR T readers hreaders un hun act PT DT hunlo hS hcons lo P ρ ((AR).move 1 l σ) =
      rtR T readers hreaders un hun act PT DT hunlo hS hcons lo P ρ σ := by
  have hden : (AR).den ((AR).move 1 l σ) = (AR).den σ :=
    ((AR).den_move 1 l σ).trans (T.moveSel_one readers hreaders l _)
  have hv : ((AR).move 1 l σ).1 = retypeRef T readers hreaders un hun act PT DT lo P l σ.1 :=
    liftSelRelift_move_one_val T readers hreaders un hun act PT DT hunlo hS hcons lo P hrtD hmul l σ
  have hst : staleRef T readers hreaders un hun PT DT lo P l ((AR).move 1 l σ).1 = false := by
    rw [hv]
    exact staleRef_retypeRef T readers hreaders un hun act PT DT hunlo lo P hrtD l σ.1 σ.2
  have hL : leftLift T.σ (TSel.letters ((AR).den ((AR).move 1 l σ))) ρ = l := by
    rw [hden, hl]
    rfl
  have hL' : leftLift T.σ (TSel.letters ((AL).den ((AR).move 1 l σ))) ρ = l := hL
  refine Subtype.ext ?_
  calc (rtR T readers hreaders un hun act PT DT hunlo hS hcons lo P ρ ((AR).move 1 l σ)).1
      = retypeRef T readers hreaders un hun act PT DT lo P (leftLift T.σ (TSel.letters ((AL).den ((AR).move 1 l σ))) ρ)
          ((AR).move 1 l σ).1 :=
        rtR_val T readers hreaders un hun act PT DT hunlo hS hcons lo P hact1 ρ ((AR).move 1 l σ)
    _ = retypeRef T readers hreaders un hun act PT DT lo P l ((AR).move 1 l σ).1 :=
        congrArg (fun L => retypeRef T readers hreaders un hun act PT DT lo P L ((AR).move 1 l σ).1) hL'
    _ = ((AR).move 1 l σ).1 := retypeRef_of_not_stale T readers hreaders un hun act PT DT lo P hact1 l _ hst
    _ = retypeRef T readers hreaders un hun act PT DT lo P l σ.1 := hv
    _ = retypeRef T readers hreaders un hun act PT DT lo P (leftLift T.σ (TSel.letters ((AL).den σ)) ρ) σ.1 :=
        congrArg (fun L => retypeRef T readers hreaders un hun act PT DT lo P L σ.1) hl
    _ = (rtR T readers hreaders un hun act PT DT hunlo hS hcons lo P ρ σ).1 :=
        (rtR_val T readers hreaders un hun act PT DT hunlo hS hcons lo P hact1 ρ σ).symm

variable {mat : ∀ k, Matrix (WordIdx T.dim (R₀.signature.output k)) (WordIdx T.dim (R₀.signature.input k)) L.K}
  (I : T.CouponImage mat) (lo₀ : Letter → Fin R₀.letters)
  (table₀ : ℕ → (u v : Word) → Option (OExpr R₀.signature (u.map lo₀) (v.map lo₀)))
  (ws : WordProgram) (couponOut : Fin RT.signature.coupons → RT.Perms → SelWord RT → SelWord RT)
  (cl : ℕ → Fin RT.letters) (tr : Letter → ℕ → ℕ) (trLabel : ℕ) {d : ℕ} (hr : ∀ a, RT.readerCount a ≤ d)
  (couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel readers → TSel readers) (code : RT.Perms ↪ Fin d)

include hrtD in
/-- **The output handle at the lifts of the nodes reads the input moved by the unit at its left lift as the input**
(Lemmas 14.24 and 14.37): it retypes its input at the right lift of the node (`rtR_relift_move_one`). -/
theorem tdHoutLR_relift_move_one (hmul : ∀ t a b, act t (a * b) = act t a * act t b) (hact1 : ∀ g, act 1 g = g)
    (stripL : ℕ → Bool) (Or Ir : ℕ → DecoSel RT RT.Perms) (s : CExpr R₀.signature) (y : List (Fin d)) (off : ℕ)
    (ρ l : H) (σ : (AR).Sel) (hl : l = leftLift T.σ (TSel.letters ((AL).den σ)) ρ) :
    tdHoutLR laws T readers hreaders un hun act PT DT hunlo hS hcons I lo₀ table₀ ws couponOut cl tr trLabel hr
        couponOutL code lo P stripL Or Ir s y off ρ ((AR).move 1 l σ) =
      tdHoutLR laws T readers hreaders un hun act PT DT hunlo hS hcons I lo₀ table₀ ws couponOut cl tr trLabel hr
        couponOutL code lo P stripL Or Ir s y off ρ σ := by
  unfold tdHoutLR
  rw [rtR_relift_move_one T readers hreaders un hun act PT DT hunlo hS hcons lo P hrtD hmul hact1 ρ l σ hl]

end Handles

end SymPlGH.Record.Direct
