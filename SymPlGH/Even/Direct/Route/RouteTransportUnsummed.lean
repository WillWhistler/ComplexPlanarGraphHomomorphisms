module

public import SymPlGH.Even.Direct.Route.RouteTransportNodes
public import SymPlGH.Even.Direct.Route.RouteCouponFlow

/-!
# The sources of the transports of the route carry no summed letter

Section 14 (the transports run through bank currents over old words) and Lemmas 14.36 and 14.37 (the
summed letters are the rail letters); at the route an owner reads the new current of a
transport, a bank letter and the cut letters of its caps, all off the rails. An old letter is no rail letter, so it is
not summed (`routeSm_old`); the source word of every transport entry of the route is a travelling word of old letters
followed by a bank current, an old letter too, so none of its letters is summed (`routeSm_transport_source`).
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
/-- The key data of the route. -/
local notation "𝛋" => routeKeyData X (routeTyping X)

/-- **An old letter of the route is not summed** (Lemmas 14.36 and 14.37): it is a name, its own canonical name, and no
strand
letter. -/
theorem routeSm_old (y : Letter) (hy : y.1 ∈ (routeTable X 𝐑).oldLetters) :
    RouteCoupons.routeSm 𝛋 ((routeDatumAt X 𝐑).lo y) = false := by
  rw [routeSm_lo_eq, show canonLetter 𝛋.names y = y from Prod.ext (canonName_of_mem (routeNames_old X 𝐑 _ hy)) rfl]
  refine decide_eq_false fun hm => ?_
  rcases (mem_routeRailLetters X 𝐑).mp hm with h | h
  · exact (routeStrand_names X 𝐑 false).2 (by simpa [PhysicalLabels.strand, h] using hy)
  · exact (routeStrand_names X 𝐑 true).2 (by simpa [PhysicalLabels.strand, h] using hy)

/-- **No letter of the source of a transport entry of the route is summed** (Section 14 and Lemmas 14.36 and 14.37): the
source is
a travelling word of old letters followed by a bank current, an old letter. -/
theorem routeSm_transport_source {u v : Word}
    {e : OExpr ((routeDatumAt X 𝐑).datum (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)).signature
      (u.map (routeDatumAt X 𝐑).lo) (v.map (routeDatumAt X 𝐑).lo)}
    (he : (routeTableSide X).table (routeTable X 𝐑).transportLabel u v = some e) :
    ∀ a ∈ u.map (routeDatumAt X 𝐑).lo, RouteCoupons.routeSm 𝛋 a = false := by
  obtain ⟨Y, N, hu, -, hY, hN, -⟩ := routeTableSide_transportGuard X he
  intro a ha
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp ha
  rw [hu] at hy
  rcases List.mem_append.mp hy with hy | hy
  · exact routeSm_old X y (hY y hy)
  · rw [List.mem_singleton] at hy
    subst hy
    exact routeSm_old X _ (routeBankLetter_old X 𝐑 hN)

end Route

end SymPlGH.Record.Direct
