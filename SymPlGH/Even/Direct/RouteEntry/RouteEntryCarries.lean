module

public import SymPlGH.Even.Direct.Route.RouteMoritaLines
public import SymPlGH.Even.Direct.Route.RouteTypedWordKeeps
public import SymPlGH.Even.Direct.Route.RouteLines
public import SymPlGH.Even.Direct.Route.RouteDatumFacts
public import SymPlGH.Even.Direct.Degree.DegreeTwoHistoryA
public import SymPlGH.Evaluation.Odd.Record.RowsLineSel
public import SymPlGH.Evaluation.Odd.Record.Even.EvenEvalReadCaps

/-!
# The carrying coupons and the read caps of the typed datum of the route

Lemmas 13.23, 14.24, 14.34, 14.36 and 14.37, at the typed datum of the route with its Morita lines (`routeML`;
Section 14).

The line letters of the typed datum of the route are the typed letters of the old letters (`routeTD_isLine_iff`), and
no strand is old, so no line letter is a summed letter (`routeML_isLine_not_sum`). The carrying coupons of the typed
datum (`typedCarries`) keep the selected parts off the summed letters (`routeTD_typedCouponSelS`), hence at their
line outputs (`routeEntry_couponSel`). The read cap of every letter is forced (`routeEntry_capForced`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record
  SymPlGH.TwoSorted FieldReaderCycle

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

/-- **No line letter of the typed datum of the route is a summed letter** (Lemmas 13.23 and 14.37): the line letters
are the typed letters of the old letters, and the summed letters are the typed letters of the strands, which are not
old. -/
theorem routeML_isLine_not_sum (j : Fin (2 * (typedNames (ClassVariant D DL DR C)
    (routeKeyData X (routeTyping X)).names).length)) (hj : (routeML X).isLine j) :
    typedSm (routeKeyData X (routeTyping X)) (ClassVariant D DL DR C) j = false := by
  replace hj := (routeTD_isLine_iff X (routeTyping X) j).mp ((congrFun (routeML_isLine X) j).mp hj)
  unfold typedSm
  rw [decide_eq_false_iff_not, mem_routeRailLetters]
  rintro (h | h)
  · have ho : (routeTable X (routeTyping X)).L.strandL ∈ (routeTable X (routeTyping X)).oldLetters := by
      rw [← h]
      exact hj
    exact ReplayTable.strand_not_old (routeTable X (routeTyping X)) false ho
  · have ho : (routeTable X (routeTyping X)).L.strandR ∈ (routeTable X (routeTyping X)).oldLetters := by
      rw [← h]
      exact hj
    exact ReplayTable.strand_not_old (routeTable X (routeTyping X)) true ho

/-- **The carrying coupons of the typed datum of the route keep the selected parts at their line outputs**
(Lemmas 14.24, 14.34, 14.36 and 14.37): they keep them off the summed letters (`routeTD_typedCouponSelS`), and no
line letter is summed (`routeML_isLine_not_sum`). The field `couponSel` of the premises of an entry at a tuple, at the
typed carrying coupons `typedCarries` and the output selected words by kind. -/
theorem routeEntry_couponSel (hpos : ∀ a, 0 < (routeTDatum X).readerCount a) :
    CouponSelL (routeTD_laws X (routeTyping X)) (kindCouponOut (routeTDatum X) hpos)
      (typedCarries (routeTD X (routeTyping X)) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)
        (routeCouponsAt X (routeTyping X)) (routeTypedCouponsOf X (routeTyping X))) (routeML X).isLine :=
  couponSelL_of_couponSelS (laws := routeTD_laws X (routeTyping X))
    (sm := typedSm (routeKeyData X (routeTyping X)) (ClassVariant D DL DR C))
    (couponOut := typedCouponOut (routeTD X (routeTyping X)) (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K) hpos)
    (carries := typedCarries (routeTD X (routeTyping X)) (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K) (routeCouponsAt X (routeTyping X)) (routeTypedCouponsOf X (routeTyping X)))
    (isLine := (routeML X).isLine) (routeML_isLine_not_sum X)
    (routeTD_typedCouponSelS X (routeTyping X) hpos (routeTD_laws X (routeTyping X))
      (routeTD_rangeSection X (routeTyping X)) (fun x => (routeLetters X).conj_emb x))

set_option maxHeartbeats 600000 in
/-- **The read cap of every letter of the typed datum of the route is forced** (the field `hF'` of the premises of an
entry on a ledger, `forced_letterCapOf`). -/
theorem routeEntry_capForced : ∀ a, Forced ((routeTD X (routeTyping X)).datum (rangeSection (routeLetters X).K)
    (starRingEnd (routeLetters X).K.K)) (routeTD_laws X (routeTyping X))
    (letterCapOf (routeTD X (routeTyping X)).lo ((routeTD X (routeTyping X)).lo_dual_datum
      (f := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K)) a) :=
  fun a => forced_letterCapOf (R := (routeTD X (routeTyping X)).datum (rangeSection (routeLetters X).K)
    (starRingEnd (routeLetters X).K.K)) (laws := routeTD_laws X (routeTyping X)) _ _ a

end Route

end SymPlGH.Record.Direct
