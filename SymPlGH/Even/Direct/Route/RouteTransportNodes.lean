module

public import SymPlGH.Even.Direct.Route.RouteMemoHandle
public import SymPlGH.Even.Direct.Route.RouteTDTransportFamily
public import SymPlGH.Even.Direct.LetterFitRoute
public import SymPlGH.Even.Direct.Route.RouteTableUntwisted
public import SymPlGH.Even.Direct.Route.RouteNodeTurns

/-!
# The transport entries of the route are transport nodes at the typed datum

Section 14 (the transports run through bank currents over old words) and Lemma 14.37, read in the
labelled frame of Lemma 14.24.

Every entry of the table of the table side of the route at the transport label is the transport read of a guarded word
`Y N`: the travelling word `Y` is a word of old letters and the current `N` is a bank letter
(`routeTableSide_transportGuard`), so the transport entries are transport reads at transport shapes
(`routeTableSide_transportTableRead`). The bank letters are names of the route, so they are their own canonical names
(`routeCurTD_canon`). With the transports of the states of the route on typed letters (`stateLoT`, `stateCl`,
`stateTrT`, `stateTpT`, the caps `stateCapG`), the typed image of every transport entry at a key whose port word is the
typed source port word is a transport node at the typed datum of the route, its travelling letters typed letters of old
letters (`RouteTransportQ`, `routeTransportNodeT`, from `transportNodeT_route`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle
open PlanarCounting.Statement (ExactFieldPresentation)

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

set_option hygiene false in
/-- The typing of the route. -/
local notation "𝐑" => routeTyping X
set_option hygiene false in
/-- The section of the field of the letters of the route. -/
local notation "𝐟" => rangeSection (routeLetters X).K
set_option hygiene false in
/-- The conjugation of the field of the letters of the route. -/
local notation "𝐜" => starRingEnd (routeLetters X).K.K
set_option hygiene false in
/-- The untyped datum of the route. -/
local notation "𝐓₀" => (routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K)
set_option hygiene false in
/-- The coupons of the route. -/
local notation "𝐇" => routeCouponsAt X (routeTyping X)
set_option hygiene false in
/-- The key data of the route. -/
local notation "𝛋" => routeKeyData X (routeTyping X)

/-- **The label of the transports is no label of an island core.** -/
alias routeCoreOf_transportLabel_none := SymPlGH.Record.Direct.routeCoreOf_transportLabel

/-- **Every transport entry of the table of the route is the transport read of a guarded word**
(Section 14 and Lemma 14.37): an entry at the transport label is the transport read through a word
`Y` of old letters of a bank
current `N` entering on the right, from `Y N` to `N' Y`. -/
theorem routeTableSide_transportGuard {u v : Word}
    {e : OExpr (𝐓₀).signature (u.map (routeDatumAt X 𝐑).lo) (v.map (routeDatumAt X 𝐑).lo)}
    (he : (routeTableSide X).table (routeTable X 𝐑).transportLabel u v = some e) :
    ∃ (Y : Word) (N : ℕ), u = Y ++ [(N, false)] ∧ v = (trW (routeTr 𝛋) Y N, false) :: Y ∧
      (∀ y ∈ Y, y.1 ∈ (routeTable X 𝐑).oldLetters) ∧ N ∈ (routeLetters X).bankLetterList ∧
        HEq e (𝐇.trRead 𝐟 𝐜 Y N) := by
  rw [routeTableSide_table, 𝐇.routeCoreTable_of_none 𝐟 𝐜 (routeNames_nodup X 𝐑) _ _ _ _ _ _ _ _
    (routeCoreOf_transportLabel_none X)] at he
  by_cases hch : (routeTable X 𝐑).transportLabel ∈ (routeTable X 𝐑).charts false ∨
      (routeTable X 𝐑).transportLabel ∈ (routeTable X 𝐑).charts true
  · unfold RouteCoupons.routeChartTable at he
    rw [ite_eq_left hch] at he
    cases he
  · rw [𝐇.routeChartTable_of_not 𝐟 𝐜 (routeNames_nodup X 𝐑) _ _ _ _ hch] at he
    obtain ⟨Y, N, hu, hv, hg, hq⟩ := 𝐇.routeTable_transportGuard 𝐟 𝐜 (routeNames_nodup X 𝐑) (routeRail X)
      (routeTable X 𝐑).transportLabel (routeStripAt X 𝐑 𝐟 𝐜) he
    have hN := RouteKeyData.isCurrent_of_transportRail (hg.2 Y [] (List.append_nil Y).symm)
    rw [routeKeyData_isCurrent] at hN
    exact ⟨Y, N, hu, hv, hg.1, of_decide_eq_true hN, hq⟩

/-- **The transport entries of the table of the route are transport reads at transport shapes**
(Section 14 and Lemma 14.37). -/
theorem routeTableSide_transportTableRead :
    TransportTableRead ((routeDatumAt X 𝐑).routeExpansion 𝐟 𝐜 (routeRail X) (routeTableSide X).table)
      (fun N => (routeDatumAt X 𝐑).lo (N, false)) (routeTr 𝛋) (𝐇.tp 𝐟 𝐜) (𝐇.tp_input 𝐟 𝐜) (𝐇.tp_output 𝐟 𝐜)
      (routeTable X 𝐑).transportLabel := by
  intro u v e he
  obtain ⟨Y, N, hu, hv, -, -, hq⟩ := routeTableSide_transportGuard X he
  exact ⟨Y, N, hu, hv, hq⟩

/-- The two splittings of a word as a word followed by one current agree. -/
theorem eq_of_append_single_eq {Y Y' : Word} {N N' : ℕ} (h : Y ++ [(N, false)] = Y' ++ [(N', false)]) :
    Y = Y' ∧ N = N' := by
  obtain ⟨hY, hN⟩ := List.append_inj' h rfl
  exact ⟨hY, (Prod.mk.inj (List.cons.inj hN).1).1⟩

/-- **The current of a transport entry of the route is a bank letter.** -/
theorem routeTableSide_transport_cur (u v : Word)
    (e : OExpr (𝐓₀).signature (u.map (routeDatumAt X 𝐑).lo) (v.map (routeDatumAt X 𝐑).lo))
    (he : (routeTableSide X).table (routeTable X 𝐑).transportLabel u v = some e) (Y : Word) (N : ℕ)
    (hu : u = Y ++ [(N, false)]) : RouteCurTD X N := by
  obtain ⟨Y', N', hu', -, -, hN, -⟩ := routeTableSide_transportGuard X he
  rw [(eq_of_append_single_eq (hu.symm.trans hu')).2]
  exact hN

/-- **The travelling letters of a transport entry of the route are old letters.** -/
theorem routeTableSide_transport_old (u v : Word)
    (e : OExpr (𝐓₀).signature (u.map (routeDatumAt X 𝐑).lo) (v.map (routeDatumAt X 𝐑).lo))
    (he : (routeTableSide X).table (routeTable X 𝐑).transportLabel u v = some e) (Y : Word) (N : ℕ)
    (hu : u = Y ++ [(N, false)]) : ∀ y ∈ Y, y.1 ∈ (routeTable X 𝐑).oldLetters := by
  obtain ⟨Y', N', hu', -, hY, -, -⟩ := routeTableSide_transportGuard X he
  rw [(eq_of_append_single_eq (hu.symm.trans hu')).1]
  exact hY

/-- **The bank letters of the route are their own canonical names**: they are names of the route. -/
theorem routeCurTD_canon (m : ℕ) (hm : RouteCurTD X m) : canonName 𝛋.names m = m :=
  canonName_of_mem (routeBank_name X 𝐑 hm)

/-- **The travelling letters of the transports at the typed datum of the route**: the typed letters whose untyped
letter is the canonical letter of an old letter. -/
def RouteTransportQ (y : Letter) : Prop :=
  ∃ x : Letter, x.1 ∈ (routeTable X 𝐑).oldLetters ∧ untypeL y = canonLetter 𝛋.names x

/-- **The typed image of a transport entry of the route is a transport node at the typed datum**
(Lemmas 14.24 and 14.37):
at a key whose port word is the typed source port word of the entry at its left lift,
the port word is a typed travelling word of old letters followed by a bank current, the transport read of the states of
the route on it is the typed image of the entry, and its cap against its dual word is the genuine cap of its dual word
(`transportNodeT_route` at the route). -/
theorem routeTransportNodeT
    (I : (routeLifted (routeTD X 𝐑) 𝐟 𝐜 (routePerm X)).CouponImage (routeMat (routeDatumAt X 𝐑) 𝐟 𝐜))
    (hI : I.coupon = routeTypedCoupon (routeTypedCouponsOf X 𝐑)) (ws : WordProgram) (P' : DecoProgram)
    (a b : ℕ × Bool)
    (e : OExpr (𝐓₀).signature ((portWordAt ws a).map (routeDatumAt X 𝐑).lo)
      ((portWordAt ws b).map (routeDatumAt X 𝐑).lo))
    (he : (routeTableSide X).table (routeTable X 𝐑).transportLabel (portWordAt ws a) (portWordAt ws b) = some e)
    (ρ : Equiv.Perm (ClassVariant D DL DR C)) (hU : Expr.Untwisted (routeLifted (routeTD X 𝐑) 𝐟 𝐜 (routePerm X)).σ e)
    (i : ℕ) (fb : Bool)
    (hpw : pw (eraseDecorated P') i (!fb) = typedWordAt (routeLifted (routeTD X 𝐑) 𝐟 𝐜 (routePerm X))
      (routeDatumAt X 𝐑).lo (routeTypedLetter 𝛋.names (routePerm X)) (portWordAt ws a)
        (leftLift (routeLifted (routeTD X 𝐑) 𝐟 𝐜 (routePerm X)).σ ((portWordAt ws a).map (routeDatumAt X 𝐑).lo) ρ)) :
    TransportNodeT (routeTD X 𝐑).lo ((routeTD X 𝐑).lo_dual_datum (f := 𝐟) (conj := 𝐜)) P'
      (stateLoT (routeTD X 𝐑) (routePerm X)) (stateCl (routeTD X 𝐑) (routePerm X) (RouteCurTD X) (routeM₀ X))
      (stateTrT 𝛋 (routePerm X) (RouteCurTD X) (routeM₀ X))
      (stateTpT (routeTD X 𝐑) 𝐇 (routePerm X) (routeTypedCouponsOf X 𝐑) 𝐟 𝐜 (RouteCurTD X) (routeM₀ X))
      (routeTpTD_input X 𝐑 𝐟 𝐜) (routeTpTD_output X 𝐑 𝐟 𝐜)
      (stateCapG (routeTD X 𝐑) (routePerm X) 𝐟 𝐜 (cur := RouteCurTD X) (m₀ := routeM₀ X)
        (tablePerm_dual D DL DR C X.fixed X.finite))
      (RouteTransportQ X) i (!fb) ⟨_, _, LiftedLetters.typedImage I ρ e hU⟩ :=
  transportNodeT_route (routeTD X 𝐑) 𝐇 (routePerm X) (routeTypedCouponsOf X 𝐑) 𝐟 𝐜 (routeCur_perm X 𝐑)
    (routeCur_tr X 𝐑) (routeM₀_mem X) (routeCurTD_canon X) I hI (tablePerm_dual D DL DR C X.fixed X.finite)
    (routeTableSide_transportTableRead X) (routeTableSide_transport_cur X) (routeTableSide_transport_old X) ws P' a b
    e he ρ hU i fb hpw

end Route

end SymPlGH.Record.Direct
