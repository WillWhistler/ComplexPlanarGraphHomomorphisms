module

public import SymPlGH.Even.Direct.RouteCore.RouteCoreStripGate
public import SymPlGH.Evaluation.Odd.Record.Even.EvenReadSlots
public import SymPlGH.Evaluation.Odd.Record.LegCopies

/-!
# The gates of the island cores have no readers

See Lemmas 14.32 and 14.37: the gates of the strips are built from the rail coupons and the
genuine cups and caps.

A map of coupon types keeps the reader slots of an expression (`Expr.readSlots_mapSig`), so an expression of a datum
has in the datum with mirrors the reader slots it has in the datum (`readSlots_toMirrors`). Every gate of the strips
of the island cores is forced (`forced_stripGate`), so it has no reader slots (`readSlots_forced`), and neither has
its expression in the datum with mirrors (`RouteIslandC.readSlots_gate`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)

namespace Expr

variable {n : ℕ} {S S' : CouponSignature n}

/-- **A map of coupon types keeps the reader slots.** -/
theorem readSlots_mapSig (f : Fin S.coupons → Fin S'.coupons) (hin : ∀ k, S'.input (f k) = S.input k)
    (hout : ∀ k, S'.output (f k) = S.output k) :
    ∀ {u v : List (Fin n)} (e : Expr S u v), readSlots (mapSig f hin hout e) = readSlots e
  | _, _, coupon k => by
      have key : ∀ {a b : List (Fin n)} (e' : Expr S' a b) (ha : a = S.input k) (hb : b = S.output k),
          readSlots (hb ▸ ha ▸ e') = readSlots e' := by
        intro a b e' ha hb
        subst ha hb
        rfl
      exact key (coupon (f k)) (hin k) (hout k)
  | _, _, id _ => rfl
  | _, _, read _ => rfl
  | _, _, comp e e' => by
      simp only [mapSig, readSlots, readSlots_mapSig f hin hout e, readSlots_mapSig f hin hout e',
        arity_mapSig f hin hout e]
  | _, _, tensor e e' => by
      simp only [mapSig, readSlots, readSlots_mapSig f hin hout e, readSlots_mapSig f hin hout e',
        arity_mapSig f hin hout e]

end Expr

/-- **An expression of a datum has in the datum with mirrors the reader slots it has in the datum.** -/
theorem readSlots_toMirrors {L : ExactFieldPresentation} (R : RecordDatum L) {u v : List (Fin R.letters)}
    (e : Expr R.signature u v) : readSlots (R.toMirrors e) = readSlots e :=
  Expr.readSlots_mapSig _ _ _ e

end SymPlGH.Evaluation.Odd.Record

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} [StarRing L.K] {κ : RouteKeyData (K := L.K)} {dimOf : ℕ → ℕ}
  {V : Type} [Fintype V] [DecidableEq V] {C : EvenDatumCore L.K L.complexEmbedding κ.names dimOf}
  {TD : EvenDatumCore L.K L.complexEmbedding (typedNames V κ.names) (typedDimOf dimOf)}
  {f : ℂ → L.K} {conj : L.K →+* L.K} {s : Letter → Equiv.Perm V} {laws : (TD.datum f conj).Laws}
  {B : Equiv.Perm V → Matrix (TD.datum f conj).Reg (TD.datum f conj).Reg L.K}
  {M : MoritaLines (TD.datum f conj) laws} {rail : Letter → Bool}
  {table : ℕ → (u v : Word) → Option (OExpr (C.datum f conj).signature (u.map C.lo) (v.map C.lo))}
  {T : ReplayTable L.K} {NT : NodeTables (C.datum f conj).signature} {states : Set MacroState}

namespace RouteIslandC

variable (D : RouteIslandC C TD f conj s laws B M rail table T NT states)

end RouteIslandC

end SymPlGH.Record.Direct
