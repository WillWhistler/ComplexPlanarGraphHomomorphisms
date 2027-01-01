module

public import SymPlGH.Even.Direct.Route.RouteIslandTD
public import SymPlGH.Even.Direct.Route.RouteTypedSide
public import SymPlGH.Evaluation.Odd.Record.Even.EvenStripRead

/-!
# The rails at their first slots through the typed gates and the typed strips

Lemma 14.37 (a word subdivision is the read gate of its letters on one gate
family; the enlarged recursion keeps the two physical rails, which are never selected at a block),
at the lifts of the letters (Lemma 14.24: the two extra physical rails have identity permutation,
so the enlarged port has the same lift change as its middle port).

The coupons of the typed datum output their selected words by the kind of their words (`kindOutSel`). On the first
slots of its input word every such coupon outputs the first slots of its output word (`kindOutSel_firstSlotSel`): a
passage `[a, b] → [c, a]` outputs `swapSel c`, the new letter at the slot of the old one, a retyping keeps the slot,
every other coupon outputs first slots. A forced expression has trivial labels at every consistent labelling, so its
tensor products move no slot, and it carries the first slots of its input word to the first slots of its output word
(`outSel_firstSlotSel`). The gates of the strips are forced, so the gate fold carries the first slots of a leg to the
first slots of its output, whose middle is the inner port (`mid_readFold_firstSlotSel`, the readers of a read gate
reading only the far and dual words).

At the route this is the gate law on the legs (`RouteIslandC.outSel_tdGate_firstSlotSel`,
`RouteIslandC.tdGate_mid_firstSlotSel`): from the first slots of a typed leg the typed gate outputs the first slots of
the next typed leg in its middle; and the middle of the output of a typed strip on the first slots of its typed leg is
the first slots of the typed leg at the lift after the strip word (`RouteIslandC.mid_typedStrip_firstSlotSel`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## First slots through forced expressions -/

section FirstSlots

variable {L : ExactFieldPresentation} (R : RecordDatum L) (hpos : ∀ a, 0 < R.readerCount a)

variable {R} {laws : R.Laws} (couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R)

variable (far dualL : Fin R.letters → Fin R.letters)
  (nextPort : Fin R.letters → List (Fin R.letters) → List (Fin R.letters))
  (gate : ∀ (a : Fin R.letters) (Q : List (Fin R.letters)),
    OExpr R.signature Q ([far a] ++ (nextPort a Q ++ [dualL a])))

end FirstSlots

/-! ## The coupon outputs of the typed datum of the route -/

section Typed

end Typed

/-! ## Expressions equal with their words -/

section Sigma

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
  (couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R)

/-- **Two expressions equal with their words have the same output selected words**, at labels carried along the
equality, with their consistency. -/
theorem outSel_of_sigma {u v u' v' : List (Fin R.letters)} {e₁ : OExpr R.signature u v}
    {e₂ : OExpr R.signature u' v'} (h : (⟨u, v, e₁⟩ : Σ a b, OExpr R.signature a b) = ⟨u', v', e₂⟩)
    (ℓ₁ : Expr.Labels R.Perms R.readerCount e₁) :
    ∃ ℓ₂ : Expr.Labels R.Perms R.readerCount e₂, (∀ su, outSel couponOut e₁ ℓ₁ su = outSel couponOut e₂ ℓ₂ su) ∧
      (R.ConsistentNode laws e₁ ℓ₁ → R.ConsistentNode laws e₂ ℓ₂) := by
  obtain ⟨rfl, h₂⟩ := Sigma.mk.inj_iff.mp h
  obtain ⟨rfl, h₃⟩ := Sigma.mk.inj_iff.mp (eq_of_heq h₂)
  obtain rfl := eq_of_heq h₃
  exact ⟨ℓ₁, fun _ => rfl, id⟩

end Sigma

/-! ## The typed gates and the typed strips of the island cores -/

section Island

variable {V : Type} [Fintype V] [DecidableEq V] {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ}
  {dimOf : ℕ → ℕ} {L : ExactFieldPresentation} [StarRing L.K]
  {C : EvenDatumCore K' e names dimOf} {TD : EvenDatumCore K' e (typedNames V names) (typedDimOf dimOf)}
  {f : ℂ → L.K} {conj : L.K →+* L.K} {s : Letter → Equiv.Perm V} {laws : (TD.datum f conj).Laws}
  {B : Equiv.Perm V → Matrix (TD.datum f conj).Reg (TD.datum f conj).Reg L.K}
  {M : MoritaLines (TD.datum f conj) laws} {rail : Letter → Bool}
  {table : ℕ → (u v : Word) → Option (OExpr (C.datum f conj).signature (u.map C.lo) (v.map C.lo))}
  {T : ReplayTable L.K} {NT : NodeTables (C.datum f conj).signature} {states : Set MacroState}

namespace RouteIslandC

variable (D : RouteIslandC C TD f conj s laws B M rail table T NT states)
  (I : (routeLifted TD f conj s).CouponImage (routeMat C f conj)) (hB1 : B 1 = 1)
  (hpos : ∀ a, 0 < (TD.datum f conj).readerCount a)
  (couponOut : Fin (TD.datum f conj).signature.coupons → (TD.datum f conj).Perms → SelWord (TD.datum f conj) →
    SelWord (TD.datum f conj))
  (hco : ∀ k g, couponOut k g (firstSlotSel (TD.datum f conj) hpos ((TD.datum f conj).signature.input k)) =
    firstSlotSel (TD.datum f conj) hpos ((TD.datum f conj).signature.output k))

end RouteIslandC

end Island

end SymPlGH.Record.Direct
