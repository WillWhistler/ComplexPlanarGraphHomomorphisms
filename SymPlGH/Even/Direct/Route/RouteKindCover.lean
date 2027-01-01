module

public import SymPlGH.Even.Direct.KindCoverReturns
public import SymPlGH.Even.Direct.Lifted.LiftedRouteCompatEntries
public import SymPlGH.Even.Direct.Route.RouteOwnerAtoms
public import SymPlGH.Even.Direct.Route.RouteLiftPremises
public import SymPlGH.Even.Direct.NodeReadsListed
public import SymPlGH.Even.Direct.NodeDecoState
public import SymPlGH.Even.Direct.Route.Notation

/-!
# The carried positions of the compiled state of the route are read at variables of their letters

See Section 12. At the respelled state of a terminal state of the route, in the decorated
replay of the route, every carried position of the compiled state reads a decorated letter of the program at a variable
of the compiled expression whose kind is that letter or its dual (`routeFinalW_kindIn`): `kindIn_finalW` at the nodes
of the route, ranked with their read runs listed (`nodes_rank_deco`, `nodes_readsListed`), whose carried entries read
letters at variables of their kinds (`routeCoupon_entries`, `routeOwner_entries_kind`), a return of a circle the letter
of the reader of its cut or its dual (`kindIs_passCarried`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.CopyPartition SymPlGH.Even.Record
  SymPlGH.TwoSorted FieldReaderCycle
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
  (tabVOf : MacroState → MacroVertex → ℕ → ℕ → ℕ → List AccTerm → List AccTerm →
    Option (DecoSel (routeRd X) AccTerm))

open scoped Notation.𝔇 Notation.𝔭 Notation.𝓷𝓽 Notation.𝒯 Notation.𝒲 Notation.calP Notation.𝓢 Notation.𝓐 Notation.𝓡𝓐
  Notation.𝓒 Notation.𝒦 Notation.𝒸𝓌ₒ Notation.𝒸𝓋ₒ Notation.𝒩 Notation.𝒻𝒲

/-- **The carried positions of the nodes of the route are read at variables of their letters**
(Section 12): at a coupon node the output layer of its occurrence and its reads (`routeCoupon_entries`), at an owner
the carried positions of its recipe and its reads (`routeOwner_entries_kind`), a return of a circle at the variable of
the reader of its cut, the letter of the reader or its dual (`kindIs_passCarried`). -/
theorem routeNodes_kindIn {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length)
    (typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X))
    (hlabels : OwnerLabels (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hLC : LabelComponents (routeTable X (routeTyping X)) (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hpos : ∀ a, 0 < (routeRd X).readerCount a) :
    ∀ v ∈ (𝔭).1.2.2, LetterKindIn 𝒫 (routeEx X).letterOf (𝒩 v) := by
  let DR : DecoReading (routeRd X) := ⟨(routeEx X).letterOf, fun _ a => ⟨0, hpos a⟩, fun _ => 1⟩
  intro v hv e he
  rcases hv1 : v.1 with l | recipe
  · obtain ⟨⟨t', ht', hk⟩, -⟩ := routeCoupon_entries X tabVOf hT hprobes typed hlabels hLC DR v hv l hv1 e he
    exact ⟨t', ht', Or.inl hk⟩
  · obtain ⟨hW, hA, hsrc, htgt⟩ := routeOwners_ok X tabVOf hT hprobes typed hlabels hLC v hv recipe hv1
    obtain ⟨hkind, -, -⟩ := routeOwner_entries_kind X tabVOf (routeLetterCup X) hT hprobes typed hlabels hLC DR
      (fun _ _ _ _ _ _ => True) v hv recipe hv1 hW hA hsrc htgt
    have he' : e ∈ decoNodeCarried (routeEx X) 𝓷𝓽 𝒯 𝔇 𝔭 v := he
    rw [decoNodeCarried_owner (routeEx X) 𝓷𝓽 𝒯 𝔇 𝔭 v recipe hv1] at he'
    rcases List.mem_append.mp he' with h1 | h2
    · exact kindIs_passCarried 𝓷𝓽 𝒲 𝓡𝓐 𝓒 𝓢 (𝒸𝓌ₒ 𝔭 v) (𝒸𝓋ₒ 𝔭 v) 𝒫 (routeEx X) 𝒦 (routeEx X).letterOf
        (CExpr.varKinds (𝒩 v).1) recipe 0 0 [] hW
        (fun e₁ he₁ => by
          obtain ⟨t', ht', hk⟩ := hkind e₁ (List.mem_append_left _ he₁)
          exact ⟨t', ht', Or.inl hk⟩) e h1
    · obtain ⟨t', ht', hk⟩ := hkind e (List.mem_append_right _ h2)
      exact ⟨t', ht', Or.inl hk⟩

/-- **The carried positions of the compiled state of the route are read at variables of their letters**
(Section 12): at the respelled state of a terminal state of the route, in the decorated replay of the
route, every carried position of the compiled state reads a decorated letter of the program at a variable whose kind is
that letter or its dual; `kindIn_finalW` at the nodes of the route (`routeNodes_kindIn`), with one member per segment
at their ports, ranked (`nodes_rank_deco`) and with their read runs listed (`nodes_readsListed`). -/
theorem routeFinalW_kindIn {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length)
    (typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X))
    (hlabels : OwnerLabels (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hLC : LabelComponents (routeTable X (routeTyping X)) (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hpos : ∀ a, 0 < (routeRd X).readerCount a) :
    LetterKindIn 𝒫 (routeEx X).letterOf 𝒻𝒲 := by
  have hL := routeDeco_laws X hT hprobes typed hlabels hLC
  have hlenOf : ∀ v ∈ (𝔭).1.2.2, List.Forall₂ (fun q m => m.length = (portSegsAt 𝓢 𝓐 q).length) v.2
      (nodePortsOf 𝓷𝓽 (𝔇).progOf (𝔇).addrOf (𝔇).raOf (𝔇).cutsAt (𝔇).segsAt 𝒸𝓌ₒ 𝒸𝓋ₒ ((𝔇).resetFlags 𝓷𝓽) 𝔭 v) := by
    intro v hv
    rcases hv1 : v.1 with l | recipe
    · simp only [nodePortsOf, hv1]
      exact forall₂_couponMembers 𝓢 𝓐 ((𝔇).resetFlags 𝓷𝓽 𝔭) v.2
    · simp only [nodePortsOf, hv1]
      obtain ⟨hW, hsrc, htgt⟩ := hL.owners v hv recipe hv1
      exact forall₂_ownerMembers 𝓷𝓽 𝒲 𝓡𝓐 𝓒 𝓢 (𝒸𝓌ₒ 𝔭 v) (𝒸𝓋ₒ 𝔭 v) (fun _ _ _ _ _ => none) (routeRail X) 𝒫 (routeEx X)
        (routeCarry X) (fun _ _ _ _ _ _ => True) 𝓐 ((𝔇).resetFlags 𝓷𝓽 𝔭) recipe v.2 hW
        (atomsOK_deco 𝓷𝓽 𝒲 𝓡𝓐 𝓒 𝓢 ((𝔇).memOf 𝔭 v) _ _ (fun _ _ _ _ _ => none) _ (routeRail X) 𝒫 _ _ recipe 0 0 [] hW
          (creatorsAt_decoOf 𝓷𝓽 (𝔇).progOf (𝔇).addrOf (𝔇).raOf (𝔇).cutsAt (𝔇).segsAt (𝔇).memOf 𝔭 v recipe hv1)
          (hL.threadIn v hv recipe hv1) (tablesDeco_true _ _ _ _ _ recipe) (hL.dual v hv recipe hv1))
        hsrc htgt
  refine kindIn_finalW (routeEx X) 𝓷𝓽 𝒯 (𝔇).progOf (𝔇).addrOf (𝔇).raOf (decoCapOf 𝓷𝓽 𝔇) (𝔇).segsOf (𝔇).entOf
    (decoNodePorts 𝓷𝓽 𝔇) (decoNodeTurns 𝓷𝓽 𝔇 tabVOf (routeRail X)) (decoNodeCarried (routeEx X) 𝓷𝓽 𝒯 𝔇) (𝔇).rrOf
    (decoRd 𝓷𝓽 𝔇) 𝔭 (routeEx X).letterOf ?_ ?_ ?_ ((𝔇).entOf_dual 𝔭) ((𝔇).rrOf_dual 𝔭) ((𝔇).length_entOf 𝔭)
    (routeNodes_kindIn X tabVOf hT hprobes typed hlabels hLC hpos)
  · -- one member per segment at the ports
    intro v _
    have h := forall₂_enterFrames (portSegsAt 𝓢 𝓐) (decoRd 𝓷𝓽 𝔇 𝔭) 0 v.2 _
      (forall₂_runsDeco 𝓢 𝓐 ((𝔇).memOf 𝔭 v) v.2)
    refine h.imp fun {q ms} hq => ?_
    rw [hq]
    show ((𝔇).portSegs 𝔭 q).length = _
    rw [(𝔇).length_portSegs]
    simp [ReplayDeco.segsOf, segPairs]
  · -- the nodes are ranked
    exact nodes_rank_deco (𝔇).addrOf (𝔇).segsAt (𝔇).memOf (decoRd 𝓷𝓽 𝔇) (𝔇).segsOf (𝔇).entOf (𝔇).rrOf 𝔭
      (fun _ => rfl) (fun _ => rfl) hL.passage
  · -- the read runs are listed
    intro v hv
    exact nodes_readsListed (routeEx X) 𝓷𝓽 𝒯 (𝔇).progOf (𝔇).addrOf (𝔇).raOf (𝔇).cutsAt (𝔇).segsAt 𝒸𝓌ₒ 𝒸𝓋ₒ
      (𝔇).memOf ((𝔇).resetFlags 𝓷𝓽) (𝔇).segsOf (𝔇).entOf 𝔭 (fun _ => rfl) (fun _ => rfl)
      ((𝔇).decoReadRuns_reset 𝓷𝓽 𝔭 hL.readRuns)
      (fun v hv => (hlenOf v hv).imp fun {q m} h => by
        rw [h]
        simp [ReplayDeco.segsOf, segPairs, length_portSegsAt]) v hv _ _

end Route

end SymPlGH.Record.Direct
