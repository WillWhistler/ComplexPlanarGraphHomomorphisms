module

public import SymPlGH.Even.Direct.Route.RouteDatumFacts
public import SymPlGH.Even.Direct.Route.RouteLines
public import SymPlGH.Even.Direct.Route.RouteMoritaLines
public import SymPlGH.Even.Direct.Route.RouteTransportNodes

/-!
# The currents and the transport source letters of the route are lines

Lemma 13.23 (the saturated currents are reader-line carriers), Section 14 (the
transport entries), read at the lifts of the route (Lemma 14.24).

At the typed datum of the route and its Morita lines (`routeML`), the bank currents are lines at every lift
(`routeML_cur_isLine`), and so are the letters of the source word of every transport entry of the table side, which
are old letters followed by a bank current (`routeML_transportSource_isLine`).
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

/-- **The bank currents of the route are lines at every lift** (Lemmas 14.24 and 14.32): a bank current is
an old letter, whose typed letters and their duals are lines. -/
theorem routeML_cur_isLine : ∀ N, (RouteCurTD X) N → ∀ l, (routeML X).isLine
    ((routeLifted (routeTD X 𝐑) 𝐟 𝐜 (routePerm X)).lo l ((routeDatumAt X 𝐑).lo (N, false))) := by
  intro N hN l
  refine (lineTest_eq_true.mp (routeTD_lineTest_old (routeML X) (routeML_isLine X) (routePerm X) l
    ((routeDatumAt X 𝐑).lo (N, false)) ?_)).1
  rw [untypedLetter_lo (routeDatumAt X 𝐑) (routeBank_name X 𝐑 hN)]
  exact routeBankLetter_old X 𝐑 hN

/-- **The letters of the source word of a transport entry of the route are lines at every lift**
(Section 14 and Lemmas 14.24 and 14.32): the source word of a transport entry of the table side is a
word of old letters followed by a
bank current. -/
theorem routeML_transportSource_isLine : ∀ (u v : Word) (e : OExpr ((routeDatumAt X 𝐑).datum 𝐟 𝐜).signature
    (u.map (routeDatumAt X 𝐑).lo) (v.map (routeDatumAt X 𝐑).lo)),
      (routeTableSide X).table (routeTable X 𝐑).transportLabel u v = some e → ∀ y ∈ u, ∀ l, (routeML X).isLine
        ((routeLifted (routeTD X 𝐑) 𝐟 𝐜 (routePerm X)).lo l ((routeDatumAt X 𝐑).lo y)) := by
  intro u v e he y hy l
  obtain ⟨Y, N, hu, -, hY, hN, -⟩ := routeTableSide_transportGuard X he
  have hold : y.1 ∈ (routeTable X 𝐑).oldLetters := by
    rw [hu, List.mem_append, List.mem_singleton] at hy
    rcases hy with hy | rfl
    · exact hY y hy
    · exact routeBankLetter_old X 𝐑 hN
  refine (lineTest_eq_true.mp (routeTD_lineTest_old (routeML X) (routeML_isLine X) (routePerm X) l
    ((routeDatumAt X 𝐑).lo y) ?_)).1
  rw [untypedLetter_lo (routeDatumAt X 𝐑) (routeNames_old X 𝐑 _ hold)]
  exact hold

end Route

end SymPlGH.Record.Direct
