module

public import SymPlGH.Even.Direct.Route.RouteRootTopCodes

/-!
# The codes of a tuple of the record at the route, as a program

Lemma 14.36, with Theorem 12.10 (the codes of a tuple of
code legs).

At a walk of the route whose codes are the decoded blocks, the program of the codes of a tuple of code legs computes, at
every tuple of the record, the codes of the walk at the cast tuple (`routeCodesP_cast`), when `KDP` lists the kinds of
the variables of the text of the walk.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Summation (blocksOf blockStart)
open PlanarCounting.Statement (ExactFieldPresentation)

section Route

attribute [local instance] Classical.propDecidable

variable {V : Type} [Fintype V] [DecidableEq V] {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ}
  {dimOf : ℕ → ℕ}
  {C : EvenDatumCore K' e (typedNames V names) (typedDimOf dimOf)} {L : ExactFieldPresentation} {f : ℂ → L.K}
  {conj : L.K →+* L.K} {s : Letter → Equiv.Perm V} {laws : (C.datum f conj).Laws} {q : ℕ}
  {C₀ : EvenDatumCore K' e names dimOf}
  {A : Equiv.Perm V → Matrix (C.datum f conj).Reg (C.datum f conj).Reg L.K}
  {act : Equiv.Perm V → (C.datum f conj).Perms → (C.datum f conj).Perms}
  {readers : Fin (C₀.datum f conj).letters → ℕ}
  {hreaders : ∀ l a, (C.datum f conj).readerCount ((routeLiftedU C f conj s C₀).lo l a) = readers a}
  {hq : (C.datum f conj).slotWidth ≤ q} {d : ℕ} {code : (C.datum f conj).Perms ↪ Fin d}
  {hrd : ∀ a, (C.datum f conj).readerCount a ≤ d} {hrL : ∀ a, readers a ≤ d}
  {M : MoritaLines (C.datum f conj) laws}
  {τ : Equiv.Perm V → Equiv.Perm (Σ t, Fin ((C.datum f conj).slots t))}
  {X : CompressedExpansion (C₀.datum f conj).signature} {Asel : SymPlGH.Evaluation.Odd.Record.SelAlg (C.datum f conj)}
  {Φ : Finset (C.datum f conj).sorts} {words : List GroupWordNode} {op : Fin q → Fin q → Fin q → Fin q}
  {hop : TwistOperation ((C.datum f conj).sortFrame hq Φ) op}
  {couponOutL : Equiv.Perm V → Fin (C₀.datum f conj).signature.coupons → (C.datum f conj).Perms → TSel readers →
    TSel readers}
  {carries : Fin (C₀.datum f conj).signature.coupons → Bool} {island : CExpr (C₀.datum f conj).signature → Bool}
  {Context : Type} {arity : Context → ℕ}
  {RW : Context → RouteWalkAt C f conj s laws C₀ A act readers hreaders hq code hrd hrL M τ X Asel Φ words op hop
    couponOutL carries island}
  {harity : ∀ x, arity x = ∑ j, LiftedLetters.textWidth (routeLiftedU C f conj s C₀) laws hq (RW x).e₀
    (CExpr.selectOf X (RW x).ws (RW x).hE) j}
  {eI : BitEncoding Context}
  {KDP : Program Context (List (Fin ((C.datum f conj).letters + 1))) eI (kindListBits (C.datum f conj).letters)}

/-- **The program of the codes of a tuple of code legs computes the codes of the walk at the cast tuple**
(Theorem 12.10 and Lemma 14.36), at every tuple of the record: when `KDP` lists the kinds of the variables of the text
of
the walk and the codes of the walk are the decoded blocks. -/
theorem routeCodesP_cast
    (hKD : ∀ x, KDP.run x = List.ofFn fun j => ((routeLiftedU C f conj s C₀).liftKindAt 1 (RW x).e₀
      (CExpr.selectOf X (RW x).ws (RW x).hE j)).kindIndex)
    (hcz : ∀ x z, (RW x).cz z = tupleBlockCode (RecordCodeLegs.ofSlots (C.datum f conj) hq laws) code
      (fun j => ((routeLiftedU C f conj s C₀).liftKindAt 1 (RW x).e₀
        (CExpr.selectOf X (RW x).ws (RW x).hE j)).kindIndex) z)
    (x : Context) (a : Fin (arity x) → Fin q) :
    (routeCodesProgram (RecordCodeLegs.ofSlots (C.datum f conj) hq laws) code KDP).run (x, List.ofFn a) =
      List.ofFn ((RW x).cz (routeCast C f conj s laws C₀ A act readers hreaders hq code hrd hrL M τ X Asel Φ words op
        hop couponOutL carries island arity RW harity x a)) := by
  rw [hcz, List.ofFn_congr (harity x) a]
  exact routeCodesProgram_run_blocks (RecordCodeLegs.ofSlots (C.datum f conj) hq laws) code KDP x
    (fun j => ((routeLiftedU C f conj s C₀).liftKindAt 1 (RW x).e₀ (CExpr.selectOf X (RW x).ws (RW x).hE j)).kindIndex)
    (hKD x) (routeCast C f conj s laws C₀ A act readers hreaders hq code hrd hrL M τ X Asel Φ words op hop couponOutL
      carries island arity RW harity x a)

end Route

end SymPlGH.Record.Direct
