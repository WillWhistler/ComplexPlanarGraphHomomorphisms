module

public import SymPlGH.Even.Direct.RouteStrip.RouteStripSupport
public import SymPlGH.Evaluation.Odd.Record.StateTransportFold
public import SymPlGH.Even.Direct.Route.RouteSelections
public import SymPlGH.Even.Direct.Route.RouteTypedSide
public import SymPlGH.Even.Direct.Route.RouteTypedImage

/-!
# The direction of the bent strip at a transport visit of the walk of the route

See Lemma 14.36 (at the bent strip of a transport) and Lemmas 14.24, 14.32 and 14.37 (a letter keeps its slot
through a transport), read at the lifts of the route (Lemmas 13.25 and 14.37).

At a visit of the walk at a table node of the transport label, the direction of the bent strip at a column is defined
exactly when the column is reached at the lift of the visit (`routeTransportVisit_stripDir_ne_last_iff`), with the
selected words of the visit as in the support of the node (`routeTransport_suppAt_iff`). The premises of the strip at
the visit hold there:

* the output of the transport read is the new current followed by the travelling part of the input, letter for letter,
  when the letter transports keep the slots of their travelling letters (`transportRead_output_tail`), so the far and
  dual slots of the strip agree;
* the letters of the output are the output letters of the transport, lines when the typed image is a line expression;
* the nonzero rows of the strip lie in the bank of the probe tables (`inLinesP_prow_trNest`).

The coupon outputs by kind of the typed datum keep the slots of the travelling letters when the currents have equal
reader counts (`transportKeepsS_typedCouponOut`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH.Record.Direct (OExpr)

end SymPlGH.Evaluation.Odd.Record

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Matrix

section Keeps

variable {L : ExactFieldPresentation} [StarRing L.K] {T : ReplayTable L.K} {κ : RouteKeyData (K := L.K)}
  {dimOf : ℕ → ℕ} {V : Type} [Fintype V] [DecidableEq V]
  (TD : EvenDatumCore L.K L.complexEmbedding (typedNames V κ.names) (typedDimOf dimOf))
  {C₀ : EvenDatumCore L.K L.complexEmbedding κ.names dimOf} (H : RouteCoupons κ (T := T) C₀)
  (s : Letter → Equiv.Perm V) (hTC : TypedCouponsOf TD s C₀) (f : ℂ → L.K) (conj : L.K →+* L.K)
  {cur : ℕ → Prop} {m₀ : ℕ} (hcs : ∀ m, cur m → s (canonLetter κ.names (m, false)) = 1)
  (hct : ∀ x m, cur m → cur (routeTr κ x m)) (hm₀ : cur m₀)

include hcs hct hm₀ in
/-- **The coupon outputs by kind keep the slots of the travelling letters of the letter transports** (Lemma 14.24):
when the currents before and after a transport have equal reader counts, the transport outputs the slot of the current
at the new current, then the travelling letter at its slot. -/
theorem transportKeepsS_typedCouponOut (hpos : ∀ a, 0 < (TD.datum f conj).readerCount a)
    (counts : CurrentCounts (R := TD.datum f conj) (stateCl TD s cur m₀) (stateTr κ s cur m₀)) :
    TransportKeepsS (typedCouponOut TD f conj hpos) (stateLo TD s) (stateCl TD s cur m₀)
      (stateTp TD H s hTC f conj cur m₀) := by
  intro x M g s₀ s₁ _ h₁
  have e := kindOutSel_of_pass (TD.datum f conj) hpos (stateTp_input TD H s hTC f conj hcs hm₀ x M)
    (stateTp_output TD H s hTC f conj hcs hct hm₀ x M) (counts x M) [s₀, s₁]
  have h : s₁.2.val < (TD.datum f conj).readerCount (stateCl TD s cur m₀ (stateTr κ s cur m₀ x M)) :=
    lt_of_lt_of_eq s₁.2.isLt ((congrArg (TD.datum f conj).readerCount h₁).trans (counts x M).symm)
  exact ⟨⟨_, ⟨s₁.2.val, h⟩⟩, e.trans (by simp [swapSel, h])⟩

end Keeps

section Visit


end Visit

end SymPlGH.Record.Direct
