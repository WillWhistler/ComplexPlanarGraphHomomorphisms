module

public import SymPlGH.Even.Direct.RouteCore.RouteCoreUntwisted
public import SymPlGH.Even.Direct.Route.RouteCouponKinds
public import SymPlGH.Even.Direct.Route.RouteIslandAdapter

/-!
# The coupons of the entries of the table of the route transport bank currents

Section 14 and Lemmas 14.34 and 14.37: every coupon read by an entry of the table of the route is a
coupon whose transports move bank currents (`RouteTransCurrent`; `routeTable_couponsAll_transCurrent`): the island
core entries read the rail passages, the units and duplications of COPY, the closures and the genuine cups and caps,
and the transport entries read the letter transports of their running currents, which are bank currents
(`routeCoreTable_forcedRBy_cur`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record
  SymPlGH.TwoSorted SymPlGH.Decision.Even.Exist FieldReaderCycle

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (R : RouteTyping) (f : ℂ → (routeLetters X).K.K) (conj : (routeLetters X).K.K →+* (routeLetters X).K.K)

/-- **A coupon off the table transports nothing.** -/
theorem routeTransCurrent_of_not_table (k : Fin ((routeDatumAt X R).datum f conj).signature.coupons)
    (h : (routeDatumAt X R).coupons ≤ k.val) : RouteTransCurrent X R f conj k := by
  intro k' x M hk
  have hv := congrArg Fin.val hk
  have hlt : k'.val < (routeDatumAt X R).coupons := k'.isLt
  exact absurd (hv ▸ h) (by simp only [EvenDatumCore.tableCoupon]; omega)

/-- **A coupon of the table transports bank currents when its key does.** -/
theorem routeTransCurrent_table (k' : Fin (routeDatumAt X R).coupons)
    (h : ∀ x M, (routeCouponsAt X R).idxKey k' = .trans x M → M ∈ (routeLetters X).bankLetterList) :
    RouteTransCurrent X R f conj ((routeDatumAt X R).tableCoupon f conj k') := by
  intro k'' x M hk hx
  have hv := congrArg Fin.val hk
  have he : k'' = k' := Fin.ext (by simpa only [EvenDatumCore.tableCoupon] using hv.symm)
  subst he
  exact h x M hx

/-- **The coupon of a key of the catalogue other than a transport transports nothing.** -/
theorem routeTransCurrent_idx (key : CouponKey) (hkey : key ∈ (routeKeyData X R).keys (T := routeTable X R))
    (hnt : ∀ x M, key ≠ .trans x M) :
    RouteTransCurrent X R f conj ((routeDatumAt X R).tableCoupon f conj ((routeCouponsAt X R).idx key hkey)) :=
  routeTransCurrent_table X R f conj _ fun x M hx => absurd (((routeCouponsAt X R).idxKey_idx key hkey).symm.trans hx)
    (hnt x M)

/-- **Every coupon read by an entry of the table of the route transports bank currents** (Section 14
and Lemmas 14.34 and 14.37): `routeCoreTable_forcedRBy_cur` at the law `RouteTransCurrent`, the
island core coupons, the units and
duplications of COPY and the closures being keys other than transports, the genuine cups and caps coupons off the
table, and the letter transports of bank currents transporting bank currents. -/
theorem routeTable_couponsAll_transCurrent {l : ℕ} {u v : Word}
    {e : OExpr ((routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K)).signature (u.map (routeDatumAt X (routeTyping X)).lo)
      (v.map (routeDatumAt X (routeTyping X)).lo)}
    (he : (routeTableSide X).table l u v = some e) :
    CouponsAll (RouteTransCurrent X (routeTyping X) (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K)) e := by
  refine couponsAll_of_forcedRBy e ((routeCouponsAt X (routeTyping X)).routeCoreTable_forcedRBy_cur
    (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routeNames_nodup X (routeTyping X))
    (routeRail X) (routeTable X (routeTyping X)).transportLabel
    (routeStripAt X (routeTyping X) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K))
    (routeChartAt X (routeTyping X) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K))
    (rotIdx := routeRotIdx X (routeTyping X)) (rotIn := route_rot_in X (routeTyping X))
    (rotOut := route_rot_out X (routeTyping X)) (line := routeLine X (routeTyping X))
    (ℓ₀ := (routeDatumAt X (routeTyping X)).lo ((routeTable X (routeTyping X)).L.host, false))
    (lab := (routeTable X (routeTyping X)).islandLabel) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ l u v e he)
  · intro b
    exact routeTransCurrent_of_not_table X _ _ _ _ (Nat.le_add_right _ _)
  · intro b
    exact routeTransCurrent_of_not_table X _ _ _ _ (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
  · intro sh z
    exact routeTransCurrent_idx X _ _ _ _ _ fun x M h => by cases h
  · intro j hj
    exact routeTransCurrent_idx X _ _ _ _ _ fun x M h => by cases h
  · intro j j' hj hj' hjj
    exact routeTransCurrent_idx X _ _ _ _ _ fun x M h => by cases h
  · intro sh ch u' v' h _
    exact routeTransCurrent_idx X _ _ _ _ _ fun x M h => by cases h
  · intro x _ M hM
    refine routeTransCurrent_table X _ _ _ _ fun x' M' hx => ?_
    rw [RouteCoupons.idxKey_transIdx] at hx
    cases hx
    have hb : M ∈ (routeLetters X).bankLetterList := of_decide_eq_true hM
    rw [canonName_of_mem (routeNames_old X (routeTyping X) _ (routeBankLetter_old X (routeTyping X) hb))]
    exact hb
  · intro s u' v' e' h
    cases h
  · intro l' u' v' e' h
    cases h

end SymPlGH.Record.Direct
