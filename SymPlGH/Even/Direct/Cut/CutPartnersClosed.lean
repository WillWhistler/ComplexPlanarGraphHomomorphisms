module

public import SymPlGH.Even.Direct.Cut.CutGraphValues
public import SymPlGH.Even.Direct.Cut.CutGraphPartners
public import SymPlGH.Even.Direct.Cut.CutStartsRoute

/-!
# The partners of the ends off the rails are off the rails

Lemma 14.23 (the cut graph is built on the ends off the rails) and Section 14. The partners of an
end off the rails are ends off the rails (`partnersClosed_of_facts`) at
every state whose ports are facts of the state and whose rails are closed along the strands: the other end of a letter
is at the same letter; a join of an owner links letters with the same rail value; across a ribbon the partner is the
exposed end at the reflected position of the other port of the ribbon, whose letter is the dual letter of the same
ribbon letter. At the respelled terminal state of the route these facts hold (`partnersClosed_route`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.TwoSorted FieldReaderCycle

namespace CutGraph

section Partners

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} (NT : NodeTables R.signature)
  (Dd : ReplayDeco) {listOne : ℕ → Bool} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ} {rail : Letter → Bool} {p : MacroState}

/-- **The partner across a ribbon of a position off the rails is an end off the rails.** -/
theorem crossPartner_mem (hF : PortFacts listOne tsrc p) (hRl : RailFacts listOne tsrc rail p) {v k i : ℕ}
    (hv : v < p.1.2.2.length) (hk : k < (vertexAt p v).2.length) (hi : i < portLen p (portOf p v k))
    (hrl : rail (portLetter p (portOf p v k) i) = false) {e' : CEnd} (h : crossPartner NT Dd p v k i = some e') :
    e' ∈ endsOf rail p := by
  obtain ⟨u, k', -, hu, hk', hq, hc⟩ := crossPartner_eq NT Dd hF hv hk i
  rw [hc] at h
  split_ifs at h
  have he' := (Option.some.inj h).symm
  subst he'
  have hi' : portLen p (portOf p v k) - 1 - i < portLen p (portOf p u k') := by
    rw [hq, portLen_dual]
    omega
  have hrl' : rail (portLetter p (portOf p u k') (portLen p (portOf p v k) - 1 - i)) = false := by
    rw [hq, portLetter_dual p _ hi]
    exact hrl
  exact exposedEnd_mem hF hRl hu hk' hi' hrl'

/-- **The partners of the ends off the rails are ends off the rails** at a state whose ports are facts of the state
and whose rails are closed along the strands. -/
theorem partnersClosed_of_facts (hF : PortFacts listOne tsrc p) (hRl : RailFacts listOne tsrc rail p) :
    PartnersClosed NT Dd rail listOne tsrc p := by
  intro e he e' h
  cases e with
  | own x b =>
      obtain ⟨v, r, hv, hvt, hx, hrl⟩ := mem_endsOf_own.mp he
      have hown : ownerOf p x.1 = some (v, r) :=
        ownerOf_vertex hF.addrs hv hvt (Expr.addr_of_mem_positions p.1.1 hx)
      rcases h with h | h
      · simp only [aPartner, hown] at h
        split_ifs at h
        cases h
        exact mem_endsOf_own.mpr ⟨v, r, hv, hvt, hx, hrl⟩
      · simp only [bPartner, hown] at h
        split at h
        · rename_i e'' hj
          cases h
          exact mem_endsOf_own.mpr ⟨v, r, hv, hvt, (Expr.joinPartner_mem p.1.1 listOne tsrc r hj).2,
            (rail_joinPartner hRl hv hvt hj).trans hrl⟩
        · obtain ⟨⟨v', k, i⟩, hrp, hc⟩ := Option.bind_eq_some_iff.mp h
          obtain ⟨r', hown', hk, hi, hget⟩ := recPort_spec hrp
          rw [hown] at hown'
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hown')
          exact crossPartner_mem NT Dd hF hRl hv hk hi
            ((rail_portLetter_of_recPort hF hRl hown hk hi hget).trans hrl) hc
  | term v k i =>
      obtain ⟨hv, -, hk, hi, hrl⟩ := mem_endsOf_term.mp he
      rcases h with h | h
      · simp [aPartner] at h
      · exact crossPartner_mem NT Dd hF hRl hv hk hi hrl h

end Partners

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

/-- **At the route the partners of the ends off the rails are ends off the rails** (Lemma 14.34): at the respelled
terminal state, in the decorated replay of the route, under the hypotheses of `routeDeco_laws`. -/
theorem partnersClosed_route {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length)
    (typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X))
    (hlabels : OwnerLabels (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hLC : LabelComponents (routeTable X (routeTyping X)) (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p) :
    PartnersClosed (routeTableSide X).NT (routeDeco X p) (routeRail X) (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) (respellState p) :=
  have hSF := startsFacts_route X hT hprobes typed hlabels hLC
  partnersClosed_of_facts (routeTableSide X).NT (routeDeco X p) hSF.ports hSF.rails

end Route

end CutGraph

end SymPlGH.Record.Direct
