module

public import SymPlGH.Even.Direct.RouteEntry.RouteEntrySorts
public import SymPlGH.Even.Direct.Route.RouteFinalFlags
public import SymPlGH.Even.Direct.Route.Notation
public import SymPlGH.Even.Direct.RouteEntry.Notation

/-!
# The runs of the coupon nodes of the route in value

See Lemma 14.34.

A coupon node of the decorated replay of the route starts its leaving segments at the unit (`derivedDeco_leaveOne`),
and on its entering runs the typing flags are the reset flags (`nodePortsDeco_routeFlags_reset`); so its runs read
off the coupon, the unit or the frames at the reset flags, have the values of its runs read off the decorations at the
typing flags (`routeCoupon_hval`), the premise `hcoup` of `entSorts_routeNodes_of`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted
  FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record.EvenProg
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

open scoped Notation.𝔇 Notation.𝔭 Notation.𝓷𝓽 Notation.𝒲_𝒫_etc Notation.𝓜𝓞

/-- **The runs of a coupon node of the route have, in value, the decorations at the typing flags**
(Lemma 14.34): its leaving segments start at the unit and its entering runs carry the same flags at both readings. -/
theorem routeCoupon_hval {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length)
    (typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X))
    (hlabels : OwnerLabels (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hLC : LabelComponents (routeTable X (routeTyping X)) (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    {H : Type} [Group H] :
    ∀ v ∈ (respellState p).1.2.2, ∀ l, v.1 = .inl l → ∀ leaf fr : ℕ → H,
      (𝓜𝓞 v).map (List.map (AccTerm.eval leaf fr)) =
        (nodePortsDeco (𝔇).addrOf (𝔇).segsAt (𝔇).memOf (routeDecoFlags X p) 𝔭 v).map
          (List.map (AccTerm.eval leaf fr)) := by
  intro v hv l hl leaf fr
  rw [nodePortsDeco_routeFlags_reset X hT hprobes typed hlabels hLC hv]
  have hleave := derivedDeco_leaveOne 𝓷𝓽 (fun _ => routeRecipeDatum X p) 𝔭 v l hl
  obtain ⟨kind, row⟩ := v
  simp only at hl
  subst hl
  exact couponMembers_eval_runsDeco (segs := (𝔇).segsAt 𝔭) (addr := (𝔇).addrOf 𝔭) (mem := (𝔇).memOf 𝔭 (.inl l, row))
    (rd := (𝔇).resetFlags 𝓷𝓽 𝔭) row (fun k q i s hq hs hd leaf' fr' => by
      rw [show (𝔇).memOf 𝔭 (.inl l, row) s = .one from
        hleave s (List.mem_flatMap.mpr ⟨q, List.mem_of_getElem? hq, List.mem_of_getElem? hs⟩) hd]
      rfl) leaf fr

end Route

end SymPlGH.Record.Direct
