module

public import SymPlGH.Even.Direct.Route.RouteFamHE
public import SymPlGH.Even.Direct.Route.RouteFamSidesH
public import SymPlGH.Even.Direct.Route.RouteFinalFlags
public import SymPlGH.Even.Direct.Route.RouteSidesTyped
public import SymPlGH.Even.Direct.Lifted.LiftedRouteCompatTD
public import SymPlGH.Even.Direct.Route.RouteOwnerAtoms
public import SymPlGH.Even.Direct.Route.RouteFamStatesEnv
public import SymPlGH.Even.Direct.Route.RouteMoritaLines
public import SymPlGH.Even.Direct.Route.Notation
public import SymPlGH.Even.Direct.RouteCore.Notation
public import SymPlGH.Even.Direct.RouteEntry.Notation

/-!
# The owner nodes of the route with their entries at their sorts

Lemmas 14.24 and 14.34 and Section 14.

A vertex keeps the base of its frames when the members of the runs agree at every vertex (`nodeBase_congr_ports`), so
the base of an owner node at the typing flags is its base at the reset flags, where the sides of its atoms are typed
(`routeFam_hsideH`). The lifts of the elimination of the route at its typing flags are those at its reset flags
(`routeDecoLift_reset`, the members of the runs agreeing at every vertex, `nodePortsDeco_routeFlags_reset`). Hence every
owner node of the respelled state of a final state of a walk of the route, at the lifted letters of the route with
untwisted members, has its entries at their sorts at its runs typed at the lift of its row (`routeOwner_entSortsL`):
its recipe is typed by segments with its atoms in order (`routeOwners_ok`), the sides of its atoms are typed at the
twisted leaves of its occurrences and the twists of the frames placed after its base (`routeFam_hsideH`,
`sidesTypedLL_of_sidesTypedH`), and the members of its runs read off its recipe have the values of those read off the
decorations (`routeNodePorts_eval`). So the carried entries of the walks are at their sorts for the gate
(`routeFamCarriedSorts_route`), in particular at the walks of the environment of the route
(`routeFamCarriedSorts_env`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Bridge SymPlGH.Core SymPlGH.UnitEquation SymPlGH.Complexity
open SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.TwoSorted SymPlGH.Record
open SymPlGH.Source SymPlGH.Record.Direct.CoreProg SymPlGH.Record.Direct.KeyRuns
open SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Even.Record SymPlGH.TwoSorted.FieldReaderCycle SymPlGH.Evaluation.Odd.Record.EvenProg SymPlGH.Decision.Even.Exist SymPlGH.Record.Direct.CutGraph
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped NumberField BigOperators

/-- **A vertex keeps the base of its frames** under members of the runs equal at every vertex of the state. -/
theorem nodeBase_congr_ports {nodePorts nodePorts' : MacroState → MacroVertex → List (List AccTerm)} {p : MacroState}
    (h : ∀ v ∈ p.1.2.2, nodePorts p v = nodePorts' p v) {v : MacroVertex} {b : ℕ}
    (hb : NodeBase nodePorts p v b) : NodeBase nodePorts' p v b := by
  obtain ⟨i, hi, hv, rfl⟩ := hb
  refine ⟨i, hi, hv, ?_⟩
  have hmap : (p.1.2.2.take i).map (fun w => ((nodePorts p w).map List.length).sum) =
      (p.1.2.2.take i).map (fun w => ((nodePorts' p w).map List.length).sum) :=
    List.map_congr_left fun w hw => by rw [h w (List.mem_of_mem_take hw)]
  unfold nodeFrameBase
  rw [hmap]

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

open scoped Notation.𝔇 Notation.𝔭 Notation.𝓷𝓽 Notation.𝒲 Notation.calP Notation.𝒯𝒱 Notation.𝓜𝓞 Notation.𝓈𝓉 Notation.𝔊

/-- **The lifts of the elimination of the route at its typing flags are those at its reset flags**
(Lemmas 14.24 and 14.34): at the respelled state of a terminal state of the route, the members of
the runs of its nodes are the
same at both (`nodePortsDeco_routeFlags_reset`), so are its instrumented nodes. -/
theorem routeDecoLift_reset {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length)
    (typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X))
    (hlabels : OwnerLabels (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hLC : LabelComponents (routeTable X (routeTyping X)) (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hpos : ∀ a, 0 < (routeRd X).readerCount a)
    {RT : RecordDatum (routeLetters X).K} {H : Type} [Group H] (TL : LiftedLetters RT (routeRd X).letters H) :
    routeDecoLift X TL hpos p =
      elimLift TL (routeEx X) ((routeDeco X p).words (respellState p)) ((routeDeco X p).segsOf (respellState p))
        ((routeDeco X p).progOf (respellState p)).length ((routeDeco X p).addrOf (respellState p))
        ((routeDeco X p).entOf (respellState p)) (respellState p).1.ribbonNames.length
        (stateNodesW (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X p).progOf
          (routeDeco X p).addrOf (routeDeco X p).raOf (decoCapOf (routeTableSide X).NT (routeDeco X p))
          (decoNodePorts (routeTableSide X).NT (routeDeco X p))
          (decoNodeTurns (routeTableSide X).NT (routeDeco X p) 𝒯𝒱 (routeRail X))
          (decoNodeCarried (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X p))
          (respellState p)) := by
  have h := (decoNodesM_map (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X p) hpos
    (routeTable X (routeTyping X)).transportLabel
    (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeRail X)
    (routeDecoNodeMarks X p) (routeDecoFlags X p) (respellState p)).trans
    (stateNodesW_congr_ports (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X p).progOf
      (routeDeco X p).addrOf (routeDeco X p).raOf (decoCapOf (routeTableSide X).NT (routeDeco X p))
      (nodePortsDeco (routeDeco X p).addrOf (routeDeco X p).segsAt (routeDeco X p).memOf (routeDecoFlags X p))
      (decoNodePorts (routeTableSide X).NT (routeDeco X p)) _ _ (respellState p)
      fun v hv => nodePortsDeco_routeFlags_reset X hT hprobes typed hlabels hLC hv)
  exact congrArg (elimLift TL (routeEx X) ((routeDeco X p).words (respellState p))
    ((routeDeco X p).segsOf (respellState p)) ((routeDeco X p).progOf (respellState p)).length
    ((routeDeco X p).addrOf (respellState p)) ((routeDeco X p).entOf (respellState p))
    (respellState p).1.ribbonNames.length) h

/-- **An owner node of the respelled state of a final state of a walk of the route has its entries at their sorts**
(Lemmas 14.24, 14.34 and 14.36): at the lifted letters of the route, with untwisted
members and the start readers of the compiled state at the default letters of the compressed program of the cut graph
`Sh` over the chains of `S`, placed after the frames of the vertices before it, its runs typed at the lift of its row
in the elimination: `entSortsL_routeOwner`, its recipe typed by segments with its atoms in order (`routeOwners_ok`),
the sides of its atoms typed at the twisted leaves of its occurrences and at the twists of its frames
(`routeFam_hsideH` at its base at the reset flags, `sidesTypedLL_of_sidesTypedH`), and the members of its runs read
off its recipe having the values of those read off the decorations (`routeNodePorts_eval`). -/
theorem routeOwner_entSortsL {p : MacroState} {S : KeySLP} {ss : List CEnd} {rd : ℕ → ℕ → List (ℕ × ℕ)}
    (hs : RouteFamStates X p S ss rd) (hpos : ∀ a, 0 < (routeRd X).readerCount a)
    (Sh : SharedPositions (routeRd X)) :
    ∀ b : ℕ, ∀ v ∈ (𝔭).1.2.2,
      NodeBase (nodePortsDeco (𝔇).addrOf (𝔇).segsAt (𝔇).memOf (routeDecoFlags X p)) 𝔭 v b → v.2.Nodup →
      ∀ r, v.1 = .inr r →
      PortsTypedL (routeTL X) (routeEx X) 𝒲 𝓈𝓉 (fun _ => 1) 𝒫 ((𝔇).segsOf 𝔭) ((𝔇).addrOf 𝔭)
          (routeDecoTwist X (routeTL X) hpos p) (routeDecoLift X (routeTL X) hpos p v.2)
          (v.2, substW (AccTerm.shiftFrame b) (routeDecoNodeW X hpos p v)) →
        EntSortsL (routeTL X) (routeEx X) 𝒲 𝓈𝓉 𝒫 (routeDecoTwist X (routeTL X) hpos p)
          (routeDecoLift X (routeTL X) hpos p v.2)
          (v.2, substW (AccTerm.shiftFrame b) (routeDecoNodeW X hpos p v)) := by
  intro b v hv hNB hnd r hr hTy
  obtain ⟨hW, hA, hsrc, htgt⟩ := routeOwners_ok X 𝒯𝒱 hs.hT hs.hprobes hs.typed hs.hlabels hs.hLC v hv r hr
  have hsortR : ∀ (l₁ l₂ : Equiv.Perm (ClassVariant D DL DR C)) (a c : Fin (routeRd X).letters)
      (u : Equiv.Perm (ClassVariant D DL DR C)),
      (routeTDatum X).letterSort ((routeTL X).lo l₁ a) = (routeTDatum X).letterSort ((routeTL X).lo l₂ c) →
        (routeTDatum X).letterSort ((routeTL X).lo (l₁ * u) a) =
          (routeTDatum X).letterSort ((routeTL X).lo (l₂ * u) c) :=
    fun _ _ _ _ u h => letterSort_mul_right_congr (routeSlotTwistR X) hpos u h
  have hdual : ∀ (x : Letter) (c : Equiv.Perm (ClassVariant D DL DR C)),
      (routeTDatum X).letterSort ((routeTL X).lo ((routeTL X).σ ((routeEx X).letterOf x) * c)
        ((routeEx X).letterOf (dualLetter x))) =
        (routeTDatum X).letterSort ((routeTL X).lo c ((routeEx X).letterOf x)) :=
    fun x c => by
      have h := hsortR _ _ _ _ c (routeTL_dual X x)
      rwa [one_mul] at h
  have hone := sort_one_of_typesPort 𝓈𝓉 (fun _ => 1) (routeProg_plain X p) hsortR (routeWord_hlo X)
    (routeWord_hdual X) (routeWord_hsd X) (routeTL_mate X)
  have hlensP : List.Forall₂ (fun q ms => ms.length = (portSegsAt ((𝔇).segsAt 𝔭) ((𝔇).addrOf 𝔭) q).length) v.2
      (𝓜𝓞 v) := by
    obtain ⟨kind, row⟩ := v
    simp only at hr
    subst hr
    exact forall₂_ownerMembers _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ row hW hA hsrc htgt
  have hval : ∀ leaf fr : ℕ → Equiv.Perm (ClassVariant D DL DR C), (𝓜𝓞 v).map (List.map (AccTerm.eval leaf fr)) =
      (nodePortsDeco (𝔇).addrOf (𝔇).segsAt (𝔇).memOf (routeDecoFlags X p) 𝔭 v).map
        (List.map (AccTerm.eval leaf fr)) := fun leaf fr => by
    rw [nodePortsDeco_routeFlags_reset X hs.hT hs.hprobes hs.typed hs.hlabels hs.hLC hv]
    exact routeNodePorts_eval X hs.hT hs.hprobes hs.typed hs.hlabels v hv _ leaf fr
  refine entSortsL_routeOwner X hs.hT hs.hprobes hpos (TL := routeTL X) (tl := fun x _ => x)
    (loT := fun x => (routeTL X).lo 1 ((routeEx X).letterOf x)) (hτ := routeSlotTwistR X) (pv := fun _ => 1)
    (D₀ := ⟨(routeEx X).letterOf, fun _ a => ⟨0, hpos a⟩, fun _ => 1⟩) (untyped := routeUntyped X (routeTyping X))
    (hcount := routeUntyped_readerCount X (routeTyping X) _ _) (κ := fun _ => 1) (fun _ => 1) r hr b
    (capLiftR (outPC (routeTL X) (routeEx X) 𝒲)) (fun a => word_eraseDecorated _ a) (fun _ => rfl)
    (fun ρ a => addrLiftR_false (routeTL X) (routeEx X) 𝒲 (outPC (routeTL X) (routeEx X) 𝒲)
      (fun _ => rfl) ρ a) (fun _ _ => rfl) (routeTL_mate X)
    hdual (segsLetters_segPairs _ _) hsortR hone hW hA hsrc ?_
    (map_fst_passCarriedLL _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) hnd hlensP hval hTy hone
  intro ev hev
  have hNB' : NodeBase (decoNodePorts 𝓷𝓽 𝔇) 𝔭 v b :=
    nodeBase_congr_ports (nodePorts := nodePortsDeco (𝔇).addrOf (𝔇).segsAt (𝔇).memOf (routeDecoFlags X p))
      (nodePorts' := decoNodePorts 𝓷𝓽 𝔇)
      (fun w hw => nodePortsDeco_routeFlags_reset X hs.hT hs.hprobes hs.typed hs.hlabels hs.hLC hw) hNB
  have hρ := congrFun (routeDecoLift_reset X hs.hT hs.hprobes hs.typed hs.hlabels hs.hLC hpos (routeTL X)) v.2
  generalize routeDecoLift X (routeTL X) hpos p v.2 = ρ at hev hρ ⊢
  let leaf : ℕ → 𝔊 := fun i => ⟨1, leafTwAt (routeTL X) (routeEx X) 𝒲
    (substW (AccTerm.shiftFrame b) (routeDecoNodeW X hpos p v)).1 ρ i⟩
  let fr₀ : ℕ → 𝔊 := fun j => ⟨1, routeDecoTwist X (routeTL X) hpos p j⟩
  subst hρ
  have h1 := routeFam_hsideH X 𝒯𝒱 (fun x _ => x) (fun x => (routeTL X).lo 1 ((routeEx X).letterOf x))
    (routeSlotTwistR X) (fun _ => 1) ⟨(routeEx X).letterOf, fun _ a => ⟨0, hpos a⟩, fun _ => 1⟩
    (routeUntyped X (routeTyping X)) (routeUntyped_readerCount X (routeTyping X) _ _) (fun _ => 1) hs.hT hs.hprobes
    hs.typed hs.hlabels hs.hLC hs.hshp hs.hcups hpos hs.hS Sh b v hv hNB' r hr leaf (fun j => fr₀ (j + b))
  exact sidesTypedLL_of_sidesTypedH (routeTL X) (routeEx X).letterOf _ _ (routeSlotTwistR X) (fun _ => 1) _ _ _ 𝒫 _ 𝓈𝓉
    (routeEx X) 𝓷𝓽 𝒲 _ _ _ _ _ (outPC (routeTL X) (routeEx X) 𝒲) rfl (fun _ => rfl) ev hev r _ 0 0 []
    (h1 ⟨fr₀, ⟨fun _ _ => rfl, fun _ => rfl⟩, rfl⟩)

set_option quotPrecheck false
set_option hygiene false

local notation "LO" => (routeTableSide X).NT.listOne
local notation "TS" => letterSrcAt (routeTable X (routeTyping X)).transportLabel
  (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)
local notation "CR" ξ:max => cutReadsOf (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X))
  (routeDeco X (p ξ)) hpos (routeTable X (routeTyping X)).transportLabel
  (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeRail X)
  (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
    (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel))
  (respellState (p ξ)) (TP ξ) (ss ξ) (rd ξ)

/-- **The carried entries of the compiled states of the walks of the route are at their sorts for
the gate** (Lemmas 14.24, 14.34 and 14.36): `routeFamCarriedSorts_owners`, every owner node having its
entries at their sorts (`routeOwner_entSortsL` at the cut graph of the cut reads of the walk). -/
theorem routeFamCarriedSorts_route (p : Input D → MacroState) (hpos : ∀ a, 0 < (routeRd X).readerCount a)
    (TP : Input D → TablePieces LO TS) (ss : Input D → List CEnd) (rd : Input D → ℕ → ℕ → List (ℕ × ℕ))
    (S : Input D → KeySLP) (hst : ∀ ξ, RouteFamStates X (p ξ) (S ξ) (ss ξ) (rd ξ)) :
    RouteFamCarriedSorts X p hpos TP ss rd S :=
  routeFamCarriedSorts_owners X p hpos TP ss rd S hst fun ξ => routeOwner_entSortsL X (hst ξ) hpos (CR ξ).build

variable (d : ℕ) [NumberField (Fld D d)] [DecidableEq (routeLetters X).K.K] {n : ℕ}
  (Cp : FramedCyclicPresentation D n) (finite : Cp.HasFiniteRawType)

/-- **The carried entries of the compiled states of the walks of the environment of the route are at their sorts for
the gate** (Lemmas 14.24, 14.34 and 14.36): `routeFamCarriedSorts_route` at
the final states of the replay of the design of the route, with the facts of the final states of the walks at the
environment of the walks (`routeFamStates_env`). -/
theorem routeFamCarriedSorts_env :
    RouteFamCarriedSorts X (fun x => ((routeDesignAt X d Cp finite).replay.run x).1) (routeReaders_pos X (routeML X))
      (fun _ => letterSrcTablePieces (transportLabel := (routeTable X (routeTyping X)).transportLabel)
        (coreOf := routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)
        (routeTableSide X).NT.listOne)
      (routeEnvSs X d Cp finite) (routeEnvRd X d Cp finite) (routeEnvS X d Cp finite) :=
  routeFamCarriedSorts_route X _ _ _ _ _ _ (routeFamStates_env X d Cp finite)

end Route

end SymPlGH.Record.Direct
