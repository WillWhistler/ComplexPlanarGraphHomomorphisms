module

public import SymPlGH.Even.Direct.Lifted.LiftedRouteCompat
public import SymPlGH.Even.Direct.Lifted.LiftedNodesStateL
public import SymPlGH.Even.Direct.Lifted.LiftedLiveRoute
public import SymPlGH.Even.Direct.TerminalThreadGroup
public import SymPlGH.Even.Direct.TD.TDReturnsDual
public import SymPlGH.Even.Direct.Route.RouteAddrLifts
public import SymPlGH.Even.Direct.Cut.CutGraph
public import SymPlGH.Even.Direct.Lifted.Notation
public import SymPlGH.Even.Direct.Route.Notation

/-!
# The typed oracle of the route reads a compatible turn tuple on `Z_*`, at the route

Lemmas 14.34 and 14.37, read at the typed datum. Only the values of the members of the runs enter
the invariant at the lifts
(`elimStateOKL_ports_congr`). At the decorated replay of the route the members of a node read off its recipe and those
read off the decorations of its ports have the same values in every group (`routeDeco_thread_group`,
`derivedDeco_couponFresh_group`), so the nodes of the respelled terminal state are in order at their lifts in the
elimination with the decorations as members (`routeNodes_stateOKL`, from `node_stateOKL`). With the live vertices of
the route (`routeLive_vertices`) the route's typed oracle reads a compatible turn tuple on `Z_*` (`compatZ_route`,
`compatZ_routeTD` at the route).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.CopyPartition SymPlGH.Even.Record
  SymPlGH.TwoSorted FieldReaderCycle
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

/-! ## Members of the same values -/

section Congr

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a)
  {d : ℕ} (code : RT.Perms ↪ Fin d) (hr : ∀ a, RT.readerCount a ≤ d) (act : H → RT.Perms → RT.Perms)
  (inProgram outP : CExpr R₀.signature → H)
  (X : CompressedExpansion R₀.signature) (ws : WordProgram)
  (letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel R₀.readerCount → TSel R₀.readerCount)
  (carries : Fin R₀.signature.coupons → Bool)
  (tabC : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → Prop)
  (tabF : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → TSel R₀.readerCount)
  (P : DecoProgram) (mr : MemberReading R₀ RT)
  (Adm : H → CExpr R₀.signature → (ℕ → mr.M) → (ℕ → mr.M) → Prop)
  (wv : H → CExpr R₀.signature → DecoSel R₀ mr.M → SelWord RT)
  (pl : H → ℕ × Bool → mr.Lift) (segs : ℕ → List (ℕ × Bool)) (addr : ℕ → ℕ)
  (Rd : H → (ℕ → mr.M) → CExpr R₀.signature → List (Fin d) → Prop)
  (Cr : H → CExpr R₀.signature → List (Fin d) → (ℕ × ℕ × Bool) → ℕ → mr.M → Prop)

/-- The decorated word of a row read from the lifts depends only on the values of the members of its runs. -/
theorem rowDenL_congr (ρ : H) (ev : AccTerm → mr.M) : ∀ (row : List (ℕ × Bool)) (ms ms' : List (List AccTerm)),
    ms.map (List.map ev) = ms'.map (List.map ev) →
    rowDenL mr P outP addr pl segs ρ row ms ev = rowDenL mr P outP addr pl segs ρ row ms' ev
  | [], _, _, _ => by simp [rowDenL]
  | _ :: _, [], [], _ => rfl
  | _ :: _, [], _ :: _, h => by simp at h
  | _ :: _, _ :: _, [], h => by simp at h
  | q :: row, m :: ms, m' :: ms', h => by
      simp only [List.map_cons, List.cons.injEq] at h
      simp only [rowDenL]
      rw [runSel_map_any, runSel_map_any, h.1, rowDenL_congr ρ ev row ms ms' h.2]

/-- **An instrumented state stays in order at the lifts under members of the same values** (as
`elimStateOK_ports_congr`): only the values of the members of the runs enter the invariant. -/
theorem elimStateOKL_ports_congr {ρ : H} {row : List (ℕ × Bool)} {x : NodeWG R₀.signature R₀}
    {mss : List (List AccTerm)}
    (h : ElimStateOKL T hreaders code hr act inProgram outP X ws letterCup couponOutL carries tabC tabF P mr Adm wv pl segs
      addr Rd Cr ρ row x)
    (hlen : List.Forall₂ (fun q m => m.length = (segs q.1).length) row mss)
    (hval : ∀ leaf fr : ℕ → mr.M,
      x.2.1.map (List.map (AccTerm.eval leaf fr)) = mss.map (List.map (AccTerm.eval leaf fr))) :
    ElimStateOKL T hreaders code hr act inProgram outP X ws letterCup couponOutL carries tabC tabF P mr Adm wv pl segs
      addr Rd Cr ρ row (x.1, mss, x.2.2) := by
  obtain ⟨-, hk, hb, ho, hf, H⟩ := h
  refine ⟨hlen, hk, hb, ho, hf, fun leaf fr y hA hR hC => ?_⟩
  obtain ⟨a, b, c⟩ := H leaf fr y hA hR hC
  rw [rowDenL_congr (mr := mr) (P := P) (outP := outP) (addr := addr) (pl := pl) (segs := segs) ρ _ row x.2.1 mss
    (hval leaf fr)] at b c
  exact ⟨a, b, c⟩

/-- **A state in order off the pairs stays so under members of the same values** (as `elimStateOKL_ports_congr`). -/
theorem elimStateOKFL_ports_congr {ρ : H} {free : List ℕ} {ER : List (AccTerm × (ℕ × ℕ × Bool) × ℕ)}
    {row : List (ℕ × Bool)} {x : NodeWG R₀.signature R₀} {mss : List (List AccTerm)}
    (h : ElimStateOKFL T hreaders code hr act inProgram outP X ws letterCup couponOutL carries tabC tabF P mr Adm wv pl segs
      addr Rd Cr ρ free ER row x)
    (hlen : List.Forall₂ (fun q m => m.length = (segs q.1).length) row mss)
    (hval : ∀ leaf fr : ℕ → mr.M,
      x.2.1.map (List.map (AccTerm.eval leaf fr)) = mss.map (List.map (AccTerm.eval leaf fr))) :
    ElimStateOKFL T hreaders code hr act inProgram outP X ws letterCup couponOutL carries tabC tabF P mr Adm wv pl segs
      addr Rd Cr ρ free ER row (x.1, mss, x.2.2) := by
  obtain ⟨-, hk, hb, ho, hf, H⟩ := h
  refine ⟨hlen, hk, hb, ho, hf, fun leaf fr y hA hR hC => ?_⟩
  obtain ⟨a, b, c⟩ := H leaf fr y hA hR hC
  rw [rowDenL_congr (mr := mr) (P := P) (outP := outP) (addr := addr) (pl := pl) (segs := segs) ρ _ row x.2.1 mss
    (hval leaf fr)] at b c
  exact ⟨a, b, c⟩

end Congr

/-! ## The route -/

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

/-- **The members a terminal owner of the route threads to its ports are the members of its port segments, in every
group** (`DecoThread` of the decorated replay of the route, `thread_terminal_group`). -/
theorem routeDeco_thread_group {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length)
    (typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X))
    (hlabels : OwnerLabels (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p) :
    ∀ v ∈ (respellState p).1.2.2, ∀ r, v.1 = .inr r → ∀ (G : Type) [Group G] (leaf fr : ℕ → G),
      (memOut (routeTableSide X).NT ((routeDeco X p).words (respellState p)) ((routeDeco X p).raOf (respellState p))
        ((routeDeco X p).cutsAt (respellState p)) ((routeDeco X p).segsAt (respellState p))
        (cwDecoOf (routeTableSide X).NT (routeDeco X p).progOf (routeDeco X p).addrOf (routeDeco X p).raOf
          (routeDeco X p).cutsAt (routeDeco X p).segsAt (routeDeco X p).memOf (respellState p) v)
        (cvDecoOf (routeTableSide X).NT (routeDeco X p).progOf (routeDeco X p).addrOf (routeDeco X p).raOf
          (routeDeco X p).cutsAt (routeDeco X p).segsAt (routeDeco X p).memOf (respellState p) v) r 0 0 []).map
        (AccTerm.eval leaf fr) =
      ((v.2.flatMap ((routeDeco X p).portSegs (respellState p))).map
        ((routeDeco X p).memOf (respellState p) v)).map (AccTerm.eval leaf fr) := by
  set Tb := routeTable X (routeTyping X)
  set H := routeCouponsAt X (routeTyping X)
  set f := rangeSection (routeLetters X).K
  set conj := starRingEnd (routeLetters X).K.K
  obtain ⟨typedNT, labelsNT⟩ := H.routeCoreTyped_of_routeTyped f conj hT.oldNodes typed rfl rfl
    (fun _ h => routeTyping_listOne X h) (routeKeyData_decoders X)
  have hC : CouponFacts (routeTableSide X).NT.listOne
      ((routeDatumAt X (routeTyping X)).routeExpansion f conj (routeRail X) (routeTableSide X).table)
      (routeTableSide X).NT (H.routeCarries f conj) Tb.transportLabel (routeCoreOf Tb Tb.islandLabel)
      (routeChartL Tb) p :=
    { listOneEq := rfl
      fresh := H.routeCoreNodeTables_freshFlags f conj _ _
      inFlagsEq := H.routeCoreNodeTables_inFlags f conj _ _
      occ := occ_of_typed _ _ _ _ (fun l => l ∈ Tb.oldLabels ∨ l ∈ (routeKeyData X (routeTyping X)).extraLabels)
        typedNT labelsNT (H.routeCarries_occOf f conj (routeDatum_rangeSection X (routeTyping X)) Tb.transportLabel
          (routeCoreOf Tb Tb.islandLabel) (routeRail X) (routeTableSide X).table)
      heads := FreshPiecesAt.heads (freshPiecesAt_of_shaped _ typed.2.2.2) _
      lasts := lastPieces_of_shaped typed.2.2.2 }
  have wf := hT.wellFormed
  have hF := segFacts_respell (routeTableSide X).NT.listOne _ Tb hT hprobes hlabels typed.2.2.1
    (tablesContinue_of_shaped Tb (routeTypes Tb (routeKeyData X (routeTyping X)).couponType
      (routeKeyData X (routeTyping X)).extraTypes) (routeTableSide X).NT.listOne typed.2.2.2
      (routeCoreNodup X (routeTyping X)))
  have hOnce := tablesOnce_of_shaped Tb (routeTypes Tb (routeKeyData X (routeTyping X)).couponType
    (routeKeyData X (routeTyping X)).extraTypes) (routeTableSide X).NT.listOne typed.2.2.2
    (routeCoreNodup X (routeTyping X))
  exact thread_terminal_group hF (rail := routeRail X) (NT := (routeTableSide X).NT)
    ((routeDatumAt X (routeTyping X)).routeExpansion f conj (routeRail X) (routeTableSide X).table)
    (H.routeCarries f conj) (couponFacts_respell _ _ _ _ wf.recipes hC)
    (respellState_tablesOnce _ _ p wf.recipes hOnce)
    (by rw [respellState_ports p wf.recipes]; exact ports_nodup_of_opposite p.1 hT.wellFormed hT.opposite)

/-- **A coupon node of the decorated replay of the route starts the strands of its leaving segments in every group.** -/
theorem routeDeco_couponFresh_group (p : MacroState) :
    ∀ v ∈ (respellState p).1.2.2, ∀ l, v.1 = .inl l → ∀ (k : ℕ) (q : ℕ × Bool) (i : ℕ) s, v.2[k]? = some q →
      ((routeDeco X p).portSegs (respellState p) q)[i]? = some s → s.2.2.1 = true →
        ∀ (G : Type) [Group G] (leaf fr : ℕ → G), ((routeDeco X p).memOf (respellState p) v s).eval leaf fr = 1 :=
  derivedDeco_couponFresh_group (routeTableSide X).NT (fun _ => routeRecipeDatum X p) (respellState p)

end Route
/-! ## The nodes of the route at their lifts -/

section RouteNodes

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {RT : RecordDatum (routeLetters X).K} {H : Type} [Group H] [Fintype H]
  (tabVOf : MacroState → MacroVertex → ℕ → ℕ → ℕ → List AccTerm → List AccTerm →
    Option (DecoSel (routeRd X) AccTerm))
  (TL : LiftedLetters RT (routeRd X).letters H) (lo : Letter → Fin (routeRd X).letters) (tl : Letter → H → Letter)
  (loT : Letter → Fin RT.letters) {A : H → Matrix RT.Reg RT.Reg (routeLetters X).K.K}
  {act : H → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (TL.lo l a) = (routeRd X).readerCount a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist TL A act (routeRd X).readerCount hreaders τ)
  (pv pvO : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H) (D₀ : DecoReading (routeRd X))
  (untyped : Fin RT.letters → Fin (routeRd X).letters)
  (hcount : ∀ a, (routeRd X).readerCount (untyped a) = RT.readerCount a)
  (κ : ℕ → H) (st : ℕ × ℕ → H × Fin (routeRd X).letters)
  {d : ℕ} (code : RT.Perms ↪ Fin d) (hr : ∀ a, RT.readerCount a ≤ d) (inProgram outP : CExpr (routeRd X).signature → H)
  (wp : CExpr (routeRd X).signature → List ℕ)
  (letterCup : ∀ a : Letter, OExpr (routeRd X).signature [] [(routeEx X).letterOf a,
    (routeEx X).letterOf (dualLetter a)])
  (couponOutL : H → Fin (routeRd X).signature.coupons → RT.Perms → TSel (routeRd X).readerCount →
    TSel (routeRd X).readerCount)
  (tabC : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel (routeRd X).readerCount → Prop)
  (tabF : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel (routeRd X).readerCount →
    TSel (routeRd X).readerCount)
  (Ds : DecoReading (routeRd X)) (ν : ℕ → H) (pl : H → ℕ × Bool → H)

open scoped Notation.𝒦 Notation.𝔇 Notation.𝔭 Notation.𝓷𝓽 Notation.𝒯 Notation.𝒲 Notation.calP Notation.𝓢 Notation.𝓐
  Notation.𝓡𝓐 Notation.𝓒 Notation.𝓔₀ Notation.𝓁 Notation.«𝑒» Notation.«𝑠» Notation.𝒸𝓌ₒ Notation.𝒸𝓋ₒ Notation.𝒸𝓌
  Notation.𝒸𝓋 Notation.𝓡 Notation.𝓦_lifted Notation.𝒜 Notation.𝒱 Notation.𝒞_lifted Notation.𝒸𝓁 Notation.𝔑 Notation.𝒩 Notation.𝒮𝒩
  Notation.𝔩 Notation.𝒞𝓡 Notation.𝒻𝒲 Notation.𝒩𝓘 Notation.𝒻𝒲𝓘 Notation.𝒻𝓜 Notation.𝔐 Notation.ℭ Notation.𝒫𝒞 Notation.𝒫ℛ
  Notation.ℛ𝒟 Notation.𝒪 Notation.𝒮


/-- **The members of the runs of a node read off its recipe have the values of those read off the decorations of its
ports, in every group** (`routeDeco_thread_group`, `routeDeco_couponFresh_group`). -/
theorem routeNodePorts_eval {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length)
    (typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X))
    (hlabels : OwnerLabels (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (v : MacroVertex) (hv : v ∈ (𝔭).1.2.2) (G : Type) [Group G] (leaf fr : ℕ → G) :
    (nodePortsOf 𝓷𝓽 (𝔇).progOf (𝔇).addrOf (𝔇).raOf (𝔇).cutsAt (𝔇).segsAt 𝒸𝓌ₒ 𝒸𝓋ₒ (decoRd 𝓷𝓽 𝔇) 𝔭 v).map
        (List.map (AccTerm.eval leaf fr)) =
      (decoNodePorts 𝓷𝓽 𝔇 𝔭 v).map (List.map (AccTerm.eval leaf fr)) := by
  obtain ⟨kind, row⟩ := v
  cases kind with
  | inl l =>
      exact couponMembers_eval_runsDeco 𝓢 𝓐 ((𝔇).memOf 𝔭 (.inl l, row)) (decoRd 𝓷𝓽 𝔇 𝔭) row
        (fun k q i s hq hs hd leaf fr => routeDeco_couponFresh_group X p _ hv l rfl k q i s hq hs hd _ leaf fr) leaf fr
  | inr recipe =>
      exact ownerMembers_eval_runsDeco 𝓷𝓽 _ _ _ _ _ _ _ ((𝔇).memOf 𝔭 (.inr recipe, row)) (decoRd 𝓷𝓽 𝔇 𝔭) recipe row
        (fun leaf fr => routeDeco_thread_group X hT hprobes typed hlabels _ hv recipe rfl _ leaf fr) leaf fr

/-- The cut pairs of a node of the respelled state of the route: none at a coupon node, the cuts of the recipe at an
owner (`passCuts`). -/
def routeCutPairs (p : MacroState) (v : MacroVertex) : List ((AccTerm × (ℕ × ℕ × Bool) × ℕ) × ℕ) :=
  match v.1 with
  | .inl _ => []
  | .inr r => 𝒫𝒞 v r


/-- **The nodes of the respelled terminal state of the route are in order at their lifts in the elimination, with the
decorations as members** (Lemmas 14.34 and 14.37): the
premise `hnodes` of `compatZ_routeTD` at the route, from `node_stateOKL` at the members read off the recipes, which
have the values of the members read off the decorations of the ports (`routeDeco_thread_group`,
`routeDeco_couponFresh_group`). The route gives the segments of the runs, the ribbons of the ports
(`ReplayDecoLaws.ribbons`), the read cuts of the start pieces (`routeDeco_readCuts`), the empty word past the program
(`portWordAt_empty`) and the carried slots at `tdCl` (`carriedSlotsL_td`). The pairs of an owner are the cuts of its
recipe (`routeCutPairs`): each is read by a carried variable (`cutPairs_ownerL`) and the oracle holds at its return the
slot of its carried letter at `tdCl` (`retOracle_ownerL`), the sides of its atoms typed at its lift; past the word
nodes of the recipe the oracle is empty. -/
theorem routeNodes_stateOKL [RT.PrincipalReaders] {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length)
    (typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X))
    (hlabels : OwnerLabels (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hLC : LabelComponents (routeTable X (routeTyping X)) (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (I : TDInputs TL lo tl loT hτ pv D₀ untyped ((routeDeco X p).prog (respellState p)) κ st)
    (hact1 : ∀ t, act t 1 = 1) (houtP : ∀ c, outP c = wordPerm TL.σ (outLettersC (routeEx X) 𝒲 c))
    (hw0 : ∀ ρ J, 𝓦 ρ J (.lit []) = [])
    (couponLettersL : ∀ (ρ : H) k (g : RT.Perms) (tu : TSel (routeRd X).readerCount),
      tu.letters = (routeRd X).signature.input k → (couponOutL ρ k g tu).letters = (routeRd X).signature.output k)
    (hcapR : ∀ v ∈ (respellState p).1.2.2, ∀ r, v.1 = .inr r →
      RecipeCapsRead ((routeDeco X p).words (respellState p)) ((routeDeco X p).raOf (respellState p)) (routeRail X)
        (routeEx X) letterCup r)
    (htabs : ∀ v ∈ (𝔭).1.2.2, ∀ recipe, v.1 = .inr recipe →
      LiftedLetters.TablesOKL (routeEx X) 𝒲 letterCup tabC tabF 𝒪 𝒮 (ℭ recipe))
    (hwv : ∀ (lam : H) (a : ℕ) (σ : DecoSel (routeRd X) (𝓡).M),
      𝓦 lam (.cap (a, false)) σ = (𝓡).den 𝒫 (capLiftR outP lam (a, true) : H) σ)
    (sm : Fin (routeRd X).letters → Bool)
    (TableOK : ℕ → ℕ → ℕ → List AccTerm → List AccTerm → Option (DecoSel (routeRd X) AccTerm) → Prop)
    (hside : ∀ b : ℕ, ∀ v ∈ (𝔭).1.2.2, NodeBase (decoNodePorts (routeTableSide X).NT (routeDeco X p)) 𝔭 v b → ∀
      recipe, v.1 = .inr recipe → ∀ (leaf fr : ℕ → (𝓡).M),
      AdmShift 𝓡 𝒜 b (𝔩 v.2) (𝔑 v).1 leaf fr →
      SidesTypedLL TL lo tl loT hτ pv D₀ untyped hcount 𝒫 κ st 𝓷𝓽 𝒲 𝓡𝓐 𝓒 𝓢 (𝒸𝓌 v) (𝒸𝓋 v) outP (capLiftR outP)
        (AccTerm.eval leaf fr) (𝔩 v.2) recipe 0 0 [])
    (hcoupon : ∀ b : ℕ, ∀ v ∈ (𝔭).1.2.2, NodeBase (decoNodePorts (routeTableSide X).NT (routeDeco X p)) 𝔭 v b → ∀ l,
      v.1 = .inl l → (𝓷𝓽).listOne l = false ∧
      ∃ k, (𝓷𝓽).occNode l (rowWord 𝒲 (𝓐) v.2) = some k ∧ (routeRd X).signature.input k = [] ∧
        (routeRd X).signature.output k = (rowWord 𝒲 (𝓐) v.2).map (routeEx X).letterOf ∧ 𝒦 k = false ∧
        (∀ ρ g (τ : TSel (routeRd X).readerCount), TSel.letters τ = (routeRd X).signature.input k →
          (couponOutL ρ k g τ).length = ((routeRd X).signature.output k).length) ∧
        (∀ a ∈ (routeRd X).signature.output k, sm a = false) ∧
        ∀ (ρ : H) (leaf fr : ℕ → (𝓡).M) (y : List (Fin d)), ρ = 𝔩 v.2 →
          (AdmShift 𝓡 𝒜 b) ρ (withReads 𝓁 𝑒 𝓔₀ (𝓐) v.2 𝑠 (occExpr k)) leaf fr →
          𝒱 ρ leaf (withReads 𝓁 𝑒 𝓔₀ (𝓐) v.2 𝑠 (occExpr k)) y →
          (∀ e ∈ carriedAt 𝒫 1 (v.2.flatMap (portSegsAt (𝓢) (𝓐)))
                (couponMembers (𝓢) (𝓐) ((decoRd 𝓷𝓽 𝔇 𝔭)) v.2).flatten ++
              readsCarried 𝒫 (portSegsAt (𝓢) (𝓐)) 𝒲 𝓁 𝑒 𝓔₀ (𝓐) v.2
                (couponMembers (𝓢) (𝓐) ((decoRd 𝓷𝓽 𝔇 𝔭)) v.2) 𝑠 (occExpr k),
            𝒞 ρ (withReads 𝓁 𝑒 𝓔₀ (𝓐) v.2 𝑠 (occExpr k)) y e.2.1 e.2.2 (e.1.eval leaf fr)) →
          ∃ (yk : Fin d) (yo : List (Fin d)) (Y : StrandStart × (ℕ × ℕ × ℕ) → List (Fin d)),
            y = (yk :: yo) ++ (𝑠.filter fun st => decide (readPort 𝑒 st ∈ v.2)).flatMap Y ∧
            SlotsOf (ls := (routeRd X).signature.output k) yo
              (rowDenL 𝓡 𝒫 outP (𝓐) pl (fun e => segPairs (𝓢 (𝓐 e))) ρ v.2
                (couponMembers (𝓢) (𝓐) ((decoRd 𝓷𝓽 𝔇 𝔭)) v.2) (AccTerm.eval leaf fr)) ∧
            ∀ st ∈ 𝑠, readPort 𝑒 st ∈ v.2 →
              (Y st).length =
                nVars (readLayer (S := (routeRd X).signature) 𝓔₀ (𝓐) (readPort 𝑒 st)
                  (readPieceOf 𝓁 𝑒 st) v.2) ∧
              ReadsAtL 𝒲 sm (readLayer (S := (routeRd X).signature) 𝓔₀ (𝓐) (readPort 𝑒 st)
                  (readPieceOf 𝓁 𝑒 st) v.2)
                (Y st) ((routeRd X).signature.output k)
                (rowDenL 𝓡 𝒫 outP (𝓐) pl (fun e => segPairs (𝓢 (𝓐 e))) ρ v.2
                  (couponMembers (𝓢) (𝓐) ((decoRd 𝓷𝓽 𝔇 𝔭)) v.2) (AccTerm.eval leaf fr)))
    (howner : ∀ v ∈ (𝔭).1.2.2, ∀ recipe, v.1 = .inr recipe →
      WordsOK 𝓷𝓽 𝒲 (𝓡𝓐) (𝓒) (𝓢) 𝒫 (routeEx X) 𝒦 recipe ∧
      AtomsOK 𝓷𝓽 𝒲 (𝓡𝓐) (𝓒) (𝓢) ((𝒸𝓌 v)) ((𝒸𝓋 v)) ((tabVOf 𝔭 v)) (routeRail X) TableOK recipe 0 0 [] ∧
      recipe.segSrc (𝓢) (𝓡𝓐) = [] ∧
      (recipe.segTgt (𝓢) (𝓡𝓐)).map segKey = (v.2.flatMap (portSegsAt (𝓢) (𝓐))).map segKey)
    (hownerS : ∀ b : ℕ, ∀ v ∈ (𝔭).1.2.2, NodeBase (decoNodePorts (routeTableSide X).NT (routeDeco X p)) 𝔭 v b → ∀
      recipe, v.1 = .inr recipe →
      (∀ (ρ : H) (leaf fr : ℕ → (𝓡).M), ρ = 𝔩 v.2 → (AdmShift 𝓡 𝒜 b) ρ (𝔑 v).1 leaf fr →
        OracleFitsL outP (turnCoords (routeEx X) letterCup 𝒲) (SelAlg.explicit RT) (nodeOL 𝓡 outP 𝓦 ρ leaf fr (𝔑 v))
          (TurnLettersL TL inProgram outP (routeEx X) 𝒲 letterCup) ρ (𝔑 v).1 0) ∧
      (∀ a ∈ sideLetters (routeEx X) 𝒲 (tgtPorts (𝓡𝓐) recipe), sm a = false) ∧
      (∀ (ρ : H) (leaf fr : ℕ → (𝓡).M) (y : List (Fin d)), ρ = 𝔩 v.2 → (AdmShift 𝓡 𝒜 b) ρ (𝔑 v).1 leaf fr →
        𝒱 ρ leaf (𝔑 v).1 y →
        (∀ e ∈ 𝒫ℛ v recipe ++ ℛ𝒟 v, 𝒞 ρ (𝔑 v).1 y e.2.1 e.2.2 (e.1.eval leaf fr)) →
        RecipeFlowsFL TL hreaders code hr act inProgram outP (routeEx X) 𝒲 letterCup couponOutL 𝒦 tabC tabF sm
            ((routeCutPairs X letterCup p v).map Prod.snd) 𝓷𝓽
            (𝓡𝓐) (𝓒) (𝓢) ((𝒸𝓌 v)) ((𝒸𝓋 v)) 𝓡 𝒫 (addrLiftR outP) (AccTerm.eval leaf fr) y
            (nodeOL 𝓡 outP 𝓦 ρ leaf fr (𝔑 v)) ρ recipe 0 0 0 [] ∧
          nVars (recipeC 𝓷𝓽 𝒲 (𝓡𝓐) (𝓒) recipe) ≤ y.length ∧
          sideLetters (routeEx X) 𝒲 (srcPorts (𝓡𝓐) recipe) = [] ∧
          sideDenL 𝓡 𝒫 outP (addrLiftR outP) (𝓢) ρ (srcPorts (𝓡𝓐) recipe) [] (AccTerm.eval leaf fr) = [] ∧
          sideDenL 𝓡 𝒫 outP (addrLiftR outP) (𝓢) ρ (tgtPorts (𝓡𝓐) recipe)
              (memOut 𝓷𝓽 𝒲 (𝓡𝓐) (𝓒) (𝓢) ((𝒸𝓌 v)) ((𝒸𝓋 v)) recipe 0 0 [])
              (AccTerm.eval leaf fr) =
            rowDenL 𝓡 𝒫 outP (𝓐) pl (fun e => segPairs (𝓢 (𝓐 e))) ρ v.2 (𝔑 v).2.1
              (AccTerm.eval leaf fr) ∧
          ∃ Y : StrandStart × (ℕ × ℕ × ℕ) → List (Fin d),
            (∀ st ∈ 𝑠, readPort 𝑒 st ∈ v.2 →
              (Y st).length =
                nVars (readLayer (S := (routeRd X).signature) 𝓔₀ (𝓐) (readPort 𝑒 st)
                  (readPieceOf 𝓁 𝑒 st) v.2) ∧
              ReadsAtL 𝒲 sm (readLayer (S := (routeRd X).signature) 𝓔₀ (𝓐) (readPort 𝑒 st)
                  (readPieceOf 𝓁 𝑒 st) v.2)
                (Y st) (sideLetters (routeEx X) 𝒲 (tgtPorts (𝓡𝓐) recipe))
                (rowDenL 𝓡 𝒫 outP (𝓐) pl (fun e => segPairs (𝓢 (𝓐 e))) ρ v.2 (𝔑 v).2.1
                  (AccTerm.eval leaf fr))) ∧
            y = y.take (nVars (recipeC 𝓷𝓽 𝒲 (𝓡𝓐) (𝓒) recipe)) ++
              (𝑠.filter fun st => decide (readPort 𝑒 st ∈ v.2)).flatMap Y))
 :
    ∀ v ∈ (𝔭).1.2.2, ∀ b : ℕ, NodeBase (decoNodePorts (routeTableSide X).NT (routeDeco X p)) 𝔭 v b → inLen 𝒲
      (nodeExprReadsC (routeEx X) 𝓷𝓽 𝒯 (𝔇).progOf (𝔇).addrOf (𝔇).raOf
        (decoCapOf 𝓷𝓽 𝔇) 𝔭 v) = 0 ∧
      ElimStateOKL TL hreaders code hr act inProgram outP (routeEx X) 𝒲 letterCup couponOutL 𝒦 tabC tabF 𝒫 𝓡
        (AdmShift 𝓡 𝒜 b) 𝓦 pl ((𝔇).segsOf 𝔭) 𝓐 𝒱 𝒞 (𝔩 v.2) v.2 (𝒩 v) := by
  intro v hv b hB
  have hL := routeDeco_laws X hT hprobes typed hlabels hLC
  have starts : ∀ s ∈ labelStarts 𝔭, (𝔇).addrOf 𝔭 s.1 < ((𝔇).progOf 𝔭).length :=
    fun s _ => wrapperAddr_lt_derivedProg (fun _ => routeRecipeDatum X p) 𝔭 s.1
  have hws : ∀ a, ((𝒫).word a).map Prod.fst = (𝒲).word a := fun a => word_eraseDecorated _ a
  have hN := node_stateOKL (v := v) (X := routeEx X) (NT := 𝓷𝓽) (TR := 𝒯) (progOf := (𝔇).progOf) (addrOf := (𝔇).addrOf)
    (raOf := (𝔇).raOf) (cutsAtOf := (𝔇).cutsAt) (segsAt := (𝔇).segsAt) (cwOf := 𝒸𝓌ₒ) (cvOf := 𝒸𝓋ₒ)
    (rdOf := decoRd 𝓷𝓽 𝔇) (tabVOf := tabVOf) (rail := routeRail X) (segsOf := (𝔇).segsOf) (T := TL)
    (hreaders := hreaders) (code := code) (hr := hr) (act := act) (inProgram := inProgram) (outP := outP)
    (letterCup := letterCup) (couponOutL := couponOutL) (carries := 𝒦) (tabC := tabC) (tabF := tabF) (mr := 𝓡)
    (Adm := fun ρ c l f => ρ = 𝔩 v.2 ∧ AdmShift 𝓡 𝒜 b ρ c l f) (wv := 𝓦) (pl := pl) (plA := addrLiftR outP)
    (Rd := 𝒱) (Cr := 𝒞) (cl := 𝒸𝓁) (sm := sm)
    (TableOK := TableOK)
    (freeOf := fun v => (routeCutPairs X letterCup p v).map Prod.snd) (PCOf := routeCutPairs X letterCup p) (p := 𝔭)
    (lam := 𝔩) hact1 houtP (fun _ => rfl) hw0 (fun _ => rfl)
    (portWordAt_empty (𝔇).progOf (𝔇).addrOf 𝔭 starts) (carriedSlotsL_td I outP) (hL.ribbons v hv)
    (fun st hst _ => routeDeco_readCuts X hT hprobes st hst)
    (fun l hl => by
      obtain ⟨h1, k, h2, h3, h4, h5, h6, h7, h8⟩ := hcoupon b v hv hB l hl
      exact ⟨h1, k, h2, h3, h4, h5, h6, h7, fun ρ lf fr y hA => h8 ρ lf fr y hA.1 hA.2⟩)
    (howner v hv) (fun recipe hrec => by
      obtain ⟨kind, row⟩ := v
      obtain rfl : kind = .inr recipe := hrec
      obtain ⟨fits₀, hun, hflow⟩ := hownerS b _ hv hB recipe rfl
      have fits : ∀ (ρ : H) (leaf fr : ℕ → (𝓡).M), (ρ = 𝔩 row ∧ AdmShift 𝓡 𝒜 b ρ (𝔑 (.inr recipe, row)).1 leaf fr) →
          OracleFitsL outP (turnCoords (routeEx X) letterCup 𝒲) (SelAlg.explicit RT)
            (nodeOL 𝓡 outP 𝓦 ρ leaf fr (𝔑 (.inr recipe, row))) (TurnLettersL TL inProgram outP (routeEx X) 𝒲 letterCup) ρ
            (𝔑 (.inr recipe, row)).1 0 :=
        fun ρ leaf fr hA => fits₀ ρ leaf fr hA.1 hA.2
      obtain ⟨hW, hsrc, -⟩ := hL.owners _ hv recipe rfl
      have hA := (howner _ hv recipe rfl).2.1
      have hin : inLen 𝒲 (ℭ recipe) = 0 := by
        rw [inLen_recipeC 𝓷𝓽 𝒲 𝓡𝓐 𝓒 𝓢 𝒫 (routeEx X) 𝒦 hws recipe hW, hsrc]
        rfl
      have htc := (letters_recipeC_cuts 𝓷𝓽 𝒲 𝓡𝓐 𝓒 𝓢 𝒫 (routeEx X) 𝒦 hws (fun _ => rfl) recipe hW).2.2
      refine ⟨fits, hun, fun ρ leaf fr k hk => ?_, fun ρ leaf fr y hAd hRd hCr => hflow ρ leaf fr y hAd.1 hAd.2 hRd
        fun e he => hCr e (by
          rcases List.mem_append.mp he with h | h
          · exact List.mem_append_left _ (passCarriedR_sub _ _ _ _ _ _ _ _ recipe 0 0 [] e h)
          · exact List.mem_append_right _ h), ?_, ?_⟩
      · have hkeys : ∀ e ∈ passTurns 𝓷𝓽 𝒲 𝓡𝓐 𝓒 𝓢 (𝒸𝓌 (.inr recipe, row)) (𝒸𝓋 (.inr recipe, row))
            (tabVOf 𝔭 (.inr recipe, row)) (routeRail X) recipe 0 0 [], e.1 < wordCount (ℭ recipe) := fun e he => by
          have := (passTurns_keys _ _ _ _ _ _ _ _ _ recipe 0 0 [] e he).2
          omega
        show wordLiftAtL outP 𝓦 ρ _ k ((((passTurns 𝓷𝓽 𝒲 𝓡𝓐 𝓒 𝓢 (𝒸𝓌 (.inr recipe, row)) (𝒸𝓋 (.inr recipe, row))
          (tabVOf 𝔭 (.inr recipe, row)) (routeRail X) recipe 0 0 []).lookup k).getD (.lit [])).map
            (AccTerm.eval leaf fr)) = []
        rw [lookup_eq_none_of_keys hkeys hk]
        exact wordLiftAtL_forall outP 𝓦 (Q := fun f => f (.lit []) = []) (fun lam J => hw0 lam J) _ _ _
      · exact cutPairs_ownerL (T := TL) (hreaders := hreaders) (code := code) (act := act) (inProgram := inProgram)
          (outP := outP) (X := routeEx X) (ws := 𝒲) (letterCup := letterCup) (couponOutL := couponOutL) (carries := 𝒦)
          (tabC := tabC) (tabF := tabF) (tabOrig := 𝒪) (tabSteps := 𝒮)
          (free := (routeCutPairs X letterCup p (.inr recipe, row)).map Prod.snd) (NT := 𝓷𝓽) (ra := 𝓡𝓐) (cutsAt := 𝓒)
          (segs := 𝓢) (cw := 𝒸𝓌 (.inr recipe, row)) (cv := 𝒸𝓋 (.inr recipe, row)) (rail := routeRail X) (P := 𝒫)
          (mr := 𝓡) (Adm := fun ρ c l f => ρ = 𝔩 row ∧ AdmShift 𝓡 𝒜 b ρ c l f) (Rd := 𝒱) hact1 couponLettersL hws
          (fun _ => rfl)
          (routeDeco_cutRail X p) recipe 𝓁 𝑒 𝓔₀ 𝓐 row 𝑠 _ rfl (fun e he => List.mem_append_left _ he)
          (hcapR _ hv recipe rfl) hW hin htc (htabs _ hv recipe rfl)
          (fun s hs _ => by
            obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hs
            exact ⟨q, hq, rfl⟩)
          (fun ρ leaf fr y _ hR => by
            obtain ⟨h1, h2, h3⟩ := varReadsL_TD_hyps hτ code outP hR
            exact ⟨h1, h2, fun i => code (leaf i).left, h3⟩)
      · exact retOracle_ownerL (T := TL) (lo := lo) (tl := tl) (loT := loT) (hτ := hτ) (pv := pv) (D₀ := D₀)
          (untyped := untyped) (hcount := hcount) (P := 𝒫) (κ := κ) (st := st) (NT := 𝓷𝓽) (ws := 𝒲) (ra := 𝓡𝓐)
          (cutsAt := 𝓒) (segs := 𝓢) (cw := 𝒸𝓌 (.inr recipe, row)) (cv := 𝒸𝓋 (.inr recipe, row)) (outP := outP)
          (pl := capLiftR outP) (tabV := tabVOf 𝔭 (.inr recipe, row)) (rail := routeRail X) (X := routeEx X)
          (carries := 𝒦)
          (letterCup := letterCup) (hr := hr) (TableOK := TableOK) (wv := 𝓦) I hws (routeDeco_cutRail X p) hwv hw0
          recipe 𝓁 𝑒 𝓔₀ 𝓐 row 𝑠 _ rfl rfl hW hA hsrc (fun ρ c l f => ρ = 𝔩 row ∧ AdmShift 𝓡 𝒜 b ρ c l f)
          (fun ρ leaf fr hAd => by
            obtain ⟨rfl, hAd⟩ := hAd
            exact hside b _ hv hB recipe rfl leaf fr hAd) _ fits)
  refine ⟨hN.1, ?_⟩
  have hlenQ : ∀ q : ℕ × Bool, ((𝔇).segsOf 𝔭 q.1).length = (portSegsAt 𝓢 𝓐 q).length := by
    intro q
    rw [ReplayDeco.segsOf_eq, length_portSegsAt]
    simp [segPairs]
  refine elimStateOKL_ports_congr TL hreaders code hr act inProgram outP (routeEx X) 𝒲 letterCup couponOutL 𝒦 tabC tabF 𝒫
    𝓡 (AdmShift 𝓡 𝒜 b) 𝓦 pl ((𝔇).segsOf 𝔭) 𝓐 𝒱 𝒞
    ⟨hN.2.1, hN.2.2.1, hN.2.2.2.1, hN.2.2.2.2.1, fun leaf fr hA => hN.2.2.2.2.2.1 leaf fr ⟨rfl, hA⟩,
      fun leaf fr y hA => hN.2.2.2.2.2.2 leaf fr y ⟨rfl, hA⟩⟩
    ((forall₂_enterFrames (portSegsAt 𝓢 𝓐) (decoRd 𝓷𝓽 𝔇 𝔭) 0 v.2 _
      (forall₂_runsDeco 𝓢 𝓐 ((𝔇).memOf 𝔭 v) v.2)).imp fun q m h => by rw [h, hlenQ]) fun leaf fr => ?_
  exact routeNodePorts_eval X hT hprobes typed hlabels v hv _ leaf fr

/-- **The owners of the respelled terminal state of the route are in order off their cut pairs at their lifts in the
elimination, at the carried positions of their recipes and reads, with the decorations as members**
(Lemmas 14.34 and 14.37): the premise `hEo` of `routeLive_vertices`, from `stateOK_ownerFL` at the members read off the
recipe (`flowAtFL_owner`, `oracleFitsL_of_withReads`) and `elimStateOKFL_ports_congr` (`routeNodePorts_eval`). -/
theorem routeOwners_stateOKFL {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length)
    (typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X))
    (hlabels : OwnerLabels (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hLC : LabelComponents (routeTable X (routeTyping X)) (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hact1 : ∀ t, act t 1 = 1) (houtP : ∀ c, outP c = wordPerm TL.σ (outLettersC (routeEx X) 𝒲 c))
    (hw0 : ∀ ρ J, 𝓦 ρ J (.lit []) = [])
    (sm : Fin (routeRd X).letters → Bool)
    (TableOK : ℕ → ℕ → ℕ → List AccTerm → List AccTerm → Option (DecoSel (routeRd X) AccTerm) → Prop)
    (howner : ∀ v ∈ (𝔭).1.2.2, ∀ recipe, v.1 = .inr recipe →
      WordsOK 𝓷𝓽 𝒲 (𝓡𝓐) (𝓒) (𝓢) 𝒫 (routeEx X) 𝒦 recipe ∧
      AtomsOK 𝓷𝓽 𝒲 (𝓡𝓐) (𝓒) (𝓢) ((𝒸𝓌 v)) ((𝒸𝓋 v)) ((tabVOf 𝔭 v)) (routeRail X) TableOK recipe 0 0 [] ∧
      recipe.segSrc (𝓢) (𝓡𝓐) = [] ∧
      (recipe.segTgt (𝓢) (𝓡𝓐)).map segKey = (v.2.flatMap (portSegsAt (𝓢) (𝓐))).map segKey)
    (hownerS : ∀ b : ℕ, ∀ v ∈ (𝔭).1.2.2, NodeBase (decoNodePorts (routeTableSide X).NT (routeDeco X p)) 𝔭 v b → ∀
      recipe, v.1 = .inr recipe →
      (∀ (ρ : H) (leaf fr : ℕ → (𝓡).M), ρ = 𝔩 v.2 → (AdmShift 𝓡 𝒜 b) ρ (𝔑 v).1 leaf fr →
        OracleFitsL outP (turnCoords (routeEx X) letterCup 𝒲) (SelAlg.explicit RT) (nodeOL 𝓡 outP 𝓦 ρ leaf fr (𝔑 v))
          (TurnLettersL TL inProgram outP (routeEx X) 𝒲 letterCup) ρ (𝔑 v).1 0) ∧
      (∀ a ∈ sideLetters (routeEx X) 𝒲 (tgtPorts (𝓡𝓐) recipe), sm a = false) ∧
      (∀ (ρ : H) (leaf fr : ℕ → (𝓡).M) (y : List (Fin d)), ρ = 𝔩 v.2 → (AdmShift 𝓡 𝒜 b) ρ (𝔑 v).1 leaf fr →
        𝒱 ρ leaf (𝔑 v).1 y →
        (∀ e ∈ 𝒫ℛ v recipe ++ ℛ𝒟 v, 𝒞 ρ (𝔑 v).1 y e.2.1 e.2.2 (e.1.eval leaf fr)) →
        RecipeFlowsFL TL hreaders code hr act inProgram outP (routeEx X) 𝒲 letterCup couponOutL 𝒦 tabC tabF sm
            ((routeCutPairs X letterCup p v).map Prod.snd) 𝓷𝓽
            (𝓡𝓐) (𝓒) (𝓢) ((𝒸𝓌 v)) ((𝒸𝓋 v)) 𝓡 𝒫 (addrLiftR outP) (AccTerm.eval leaf fr) y
            (nodeOL 𝓡 outP 𝓦 ρ leaf fr (𝔑 v)) ρ recipe 0 0 0 [] ∧
          nVars (recipeC 𝓷𝓽 𝒲 (𝓡𝓐) (𝓒) recipe) ≤ y.length ∧
          sideLetters (routeEx X) 𝒲 (srcPorts (𝓡𝓐) recipe) = [] ∧
          sideDenL 𝓡 𝒫 outP (addrLiftR outP) (𝓢) ρ (srcPorts (𝓡𝓐) recipe) [] (AccTerm.eval leaf fr) = [] ∧
          sideDenL 𝓡 𝒫 outP (addrLiftR outP) (𝓢) ρ (tgtPorts (𝓡𝓐) recipe)
              (memOut 𝓷𝓽 𝒲 (𝓡𝓐) (𝓒) (𝓢) ((𝒸𝓌 v)) ((𝒸𝓋 v)) recipe 0 0 [])
              (AccTerm.eval leaf fr) =
            rowDenL 𝓡 𝒫 outP (𝓐) pl (fun e => segPairs (𝓢 (𝓐 e))) ρ v.2 (𝔑 v).2.1
              (AccTerm.eval leaf fr) ∧
          ∃ Y : StrandStart × (ℕ × ℕ × ℕ) → List (Fin d),
            (∀ st ∈ 𝑠, readPort 𝑒 st ∈ v.2 →
              (Y st).length =
                nVars (readLayer (S := (routeRd X).signature) 𝓔₀ (𝓐) (readPort 𝑒 st)
                  (readPieceOf 𝓁 𝑒 st) v.2) ∧
              ReadsAtL 𝒲 sm (readLayer (S := (routeRd X).signature) 𝓔₀ (𝓐) (readPort 𝑒 st)
                  (readPieceOf 𝓁 𝑒 st) v.2)
                (Y st) (sideLetters (routeEx X) 𝒲 (tgtPorts (𝓡𝓐) recipe))
                (rowDenL 𝓡 𝒫 outP (𝓐) pl (fun e => segPairs (𝓢 (𝓐 e))) ρ v.2 (𝔑 v).2.1
                  (AccTerm.eval leaf fr))) ∧
            y = y.take (nVars (recipeC 𝓷𝓽 𝒲 (𝓡𝓐) (𝓒) recipe)) ++
              (𝑠.filter fun st => decide (readPort 𝑒 st ∈ v.2)).flatMap Y)) :
    ∀ v ∈ (𝔭).1.2.2, ∀ recipe, v.1 = .inr recipe → ∀ b : ℕ, NodeBase (decoNodePorts (routeTableSide X).NT (routeDeco X
      p)) 𝔭 v b →
      ElimStateOKFL TL hreaders code hr act inProgram outP (routeEx X) 𝒲 letterCup couponOutL 𝒦 tabC tabF 𝒫 𝓡
        (AdmShift 𝓡 𝒜 b) 𝓦 pl ((𝔇).segsOf 𝔭) 𝓐 𝒱 𝒞 (𝔩 v.2) ((𝒫𝒞 v recipe).map Prod.snd) ((𝒫ℛ v recipe) ++ ℛ𝒟 v) v.2
        (𝒩 v) := by
  intro v hv recipe hrec b hB
  have hL := routeDeco_laws X hT hprobes typed hlabels hLC
  have starts : ∀ s ∈ labelStarts 𝔭, (𝔇).addrOf 𝔭 s.1 < ((𝔇).progOf 𝔭).length :=
    fun s _ => wrapperAddr_lt_derivedProg (fun _ => routeRecipeDatum X p) 𝔭 s.1
  have hws : ∀ a, ((𝒫).word a).map Prod.fst = (𝒲).word a := fun a => word_eraseDecorated _ a
  have hlenQ : ∀ q : ℕ × Bool, ((𝔇).segsOf 𝔭 q.1).length = (portSegsAt 𝓢 𝓐 q).length := by
    intro q
    rw [ReplayDeco.segsOf_eq, length_portSegsAt]
    simp [segPairs]
  have hlen : List.Forall₂ (fun q m => m.length = ((𝔇).segsOf 𝔭 q.1).length) v.2 (decoNodePorts 𝓷𝓽 𝔇 𝔭 v) :=
    (forall₂_enterFrames (portSegsAt 𝓢 𝓐) (decoRd 𝓷𝓽 𝔇 𝔭) 0 v.2 _
      (forall₂_runsDeco 𝓢 𝓐 ((𝔇).memOf 𝔭 v) v.2)).imp fun q m h => by rw [h, hlenQ]
  have hval := fun leaf fr => routeNodePorts_eval X hT hprobes typed hlabels v hv (𝓡).M leaf fr
  obtain ⟨kind, row⟩ := v
  obtain rfl : kind = .inr recipe := hrec
  obtain ⟨fits, hun, hflow⟩ := hownerS b _ hv hB recipe rfl
  obtain ⟨hW, hA, hsrc, htgt⟩ := howner _ hv recipe rfl
  have hl0 : ([] : List AccTerm).length = (recipe.segSrc 𝓢 𝓡𝓐).length := by rw [hsrc]; rfl
  have hmemLen : (memOut 𝓷𝓽 𝒲 𝓡𝓐 𝓒 𝓢 (𝒸𝓌 (.inr recipe, row)) (𝒸𝓋 (.inr recipe, row)) recipe 0 0 []).length =
      (row.flatMap (portSegsAt 𝓢 𝓐)).length := by
    rw [length_memOut 𝓷𝓽 𝒲 𝓡𝓐 𝓒 𝓢 _ _ _ (routeRail X) 𝒫 (routeEx X) 𝒦 _ recipe 0 0 [] hW hA hl0,
      length_eq_of_key htgt]
  have hmem := forall₂_enterFrames (portSegsAt 𝓢 𝓐) (decoRd 𝓷𝓽 𝔇 𝔭) 0 row _
    (forall₂_splitRuns (portSegsAt 𝓢 𝓐) row _ hmemLen)
  have hruns : List.Forall₂ (fun q ms => ms.length = (𝓢 (𝓐 q.1)).length) row
      (ownerMembers 𝓷𝓽 𝒲 𝓡𝓐 𝓒 𝓢 (𝒸𝓌 (.inr recipe, row)) (𝒸𝓋 (.inr recipe, row)) 𝓐 (decoRd 𝓷𝓽 𝔇 𝔭) recipe row) :=
    hmem.imp fun _ _ h => by rw [h, length_portSegsAt]
  have hout := outProgram_ownerL TL.σ outP (routeEx X) 𝒲 𝓐 houtP 𝓷𝓽 𝓡𝓐 𝓒 𝓢 𝒫 letterCup 𝒦 hws (fun _ => rfl) recipe hW
    𝓁 𝑒 𝓔₀ row (portWordAt_empty (𝔇).progOf (𝔇).addrOf 𝔭 starts) 𝑠
    (fun st hst _ => routeDeco_readCuts X hT hprobes st hst) htgt (hL.ribbons _ hv)
  have hkeys : ∀ e ∈ passTurns 𝓷𝓽 𝒲 𝓡𝓐 𝓒 𝓢 (𝒸𝓌 (.inr recipe, row)) (𝒸𝓋 (.inr recipe, row))
      (tabVOf 𝔭 (.inr recipe, row)) (routeRail X) recipe 0 0 [], e.1 < wordCount (ℭ recipe) := fun e he => by
    have := (passTurns_keys _ _ _ _ _ _ _ _ _ recipe 0 0 [] e he).2
    omega
  have hF := stateOK_ownerFL (ρ := 𝔩 row) TL hreaders code hr act inProgram outP (routeEx X) 𝒲 letterCup couponOutL 𝒦
    tabC tabF 𝒫 𝓡 (fun ρ c l f => ρ = 𝔩 row ∧ AdmShift 𝓡 𝒜 b ρ c l f) 𝓦 pl 𝓐 𝒱 𝒞 sm 𝓷𝓽 𝓡𝓐 𝓒 𝓢
    (𝒸𝓌 (.inr recipe, row)) (𝒸𝓋 (.inr recipe, row))
    (tabVOf 𝔭 (.inr recipe, row)) (routeRail X) 𝒦 TableOK ((𝒫𝒞 (.inr recipe, row) recipe).map Prod.snd)
    ((𝒫ℛ (.inr recipe, row) recipe) ++ ℛ𝒟 (.inr recipe, row)) hws 𝓁 𝑒 𝓔₀ row 𝑠 recipe _ hW hA hl0 hruns hout
    (fun ρ leaf fr hAd => fits ρ leaf fr hAd.1 hAd.2) (sideLetters (routeEx X) 𝒲 (tgtPorts 𝓡𝓐 recipe)) hun
    (fun ρ leaf fr k hk => by
      show wordLiftAtL outP 𝓦 ρ _ k ((((passTurns 𝓷𝓽 𝒲 𝓡𝓐 𝓒 𝓢 (𝒸𝓌 (.inr recipe, row)) (𝒸𝓋 (.inr recipe, row))
        (tabVOf 𝔭 (.inr recipe, row)) (routeRail X) recipe 0 0 []).lookup k).getD (.lit [])).map
          (AccTerm.eval leaf fr)) = []
      rw [lookup_eq_none_of_keys hkeys hk]
      exact wordLiftAtL_forall outP 𝓦 (Q := fun f => f (.lit []) = []) (fun lam J => hw0 lam J) _ _ _)
    (fun ρ' leaf fr y hAd hRd hCr => by
      obtain ⟨hR, hylen, hu0, hA0, hside, Y, hY, hyR⟩ := hflow ρ' leaf fr y hAd.1 hAd.2 hRd hCr
      have hfit := oracleFitsL_of_withReads outP (turnCoords (routeEx X) letterCup 𝒲) (SelAlg.explicit RT) _ _ 𝓁 𝑒
        𝓔₀ 𝓐 row ρ' 𝑠 (ℭ recipe) (fits ρ' leaf fr hAd.1 hAd.2)
      exact flowAtFL_owner TL hreaders code hr act inProgram outP (routeEx X) 𝒲 letterCup couponOutL 𝒦 tabC tabF sm 𝓷𝓽 𝓡𝓐
        𝓒 𝓢 (𝒸𝓌 (.inr recipe, row)) (𝒸𝓋 (.inr recipe, row)) 𝓡 𝒫 (addrLiftR outP) (AccTerm.eval leaf fr) y _ _ hact1
        𝓁 𝑒 𝓔₀ 𝓐
        row 𝑠 recipe ρ' (sideLetters (routeEx X) 𝒲 (tgtPorts 𝓡𝓐 recipe)) _ Y hylen hR hu0 hA0 rfl hside
        ((length_oracleTurns_of_fitsL outP ρ' _ 0 hfit).trans (length_wordCoords _ _).symm) hY hyR)
  exact elimStateOKFL_ports_congr TL hreaders code hr act inProgram outP (routeEx X) 𝒲 letterCup couponOutL 𝒦 tabC tabF 𝒫
    𝓡 (AdmShift 𝓡 𝒜 b) 𝓦 pl ((𝔇).segsOf 𝔭) 𝓐 𝒱 𝒞
    ⟨hF.1, hF.2.1, hF.2.2.1, hF.2.2.2.1, fun leaf fr hA => hF.2.2.2.2.1 leaf fr ⟨rfl, hA⟩,
      fun leaf fr y hA => hF.2.2.2.2.2 leaf fr y ⟨rfl, hA⟩⟩ hlen hval

/-- **The carried entries of a coupon vertex of the route have distinct variables** (Lemma 14.34): those of its letters
lie past the occurrence variable within the output of the occurrence, those of its reads past all its variables. -/
theorem routeCoupon_carried_uniq {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length)
    (typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X))
    (hlabels : OwnerLabels (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hLC : LabelComponents (routeTable X (routeTyping X)) (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p) :
    ∀ v ∈ (𝔭).1.2.2, ∀ l, v.1 = .inl l → ∀ e ∈ (𝒩 v).2.2.2, ∀ e' ∈ (𝒩 v).2.2.2, e'.2.2 = e.2.2 → e' = e := by
  intro v hv l hl
  have hL := routeDeco_laws X hT hprobes typed hlabels hLC
  have hws : ∀ a, ((𝒫).word a).map Prod.fst = (𝒲).word a := fun a => word_eraseDecorated _ a
  obtain ⟨hl1, k, hk, hin, hout, -⟩ := routeDeco_couponNodes X hT hprobes typed v hv l hl
  have hnd : ((𝒩 v).2.2.2.map fun e => e.2.2).Nodup := by
    obtain ⟨kind, row⟩ := v
    obtain rfl : kind = .inl l := hl
    have hc : nodeExprC 𝓷𝓽 (routeTable X (routeTyping X)) (𝔭).1.1 𝒲 𝓐 𝓡𝓐 (decoCapOf 𝓷𝓽 𝔇 𝔭) (.inl l, row) =
        occExpr k := by
      simp [nodeExprC, nodeExpr, hl1, hk]
    have hruns := forall₂_couponMembers 𝓢 𝓐 (decoRd 𝓷𝓽 𝔇 𝔭) row
    have hlen : (row.flatMap (portSegsAt 𝓢 𝓐)).length =
        (couponMembers 𝓢 𝓐 (decoRd 𝓷𝓽 𝔇 𝔭) row).flatten.length :=
      length_flatMap_of_forall₂ _ hruns
    have hcar : ∀ e ∈ carriedAt 𝒫 1 (row.flatMap (portSegsAt 𝓢 𝓐)) (couponMembers 𝓢 𝓐 (decoRd 𝓷𝓽 𝔇 𝔭) row).flatten,
        e.2.2 < 1 + (rowWord 𝒲 𝓐 row).length := by
      intro e he
      have h1 := (carriedAt_vars 𝒫 1 _ _ e he).2
      rwa [length_letterRefs_segDecoWord 𝒫 _ _ hlen,
        length_segDecoWord_row (routeEx X) 𝒫 𝒲 𝓢 𝓐 hws row (hL.ribbons _ hv)] at h1
    have hrd := readsCarried_nodup 𝒫 (portSegsAt 𝓢 𝓐) 𝒲 𝓁 𝑒 𝓔₀ 𝓐 row
      (couponMembers 𝓢 𝓐 (decoRd 𝓷𝓽 𝔇 𝔭) row) 𝑠
      (nodeExprC 𝓷𝓽 (routeTable X (routeTyping X)) (𝔭).1.1 𝒲 𝓐 𝓡𝓐 (decoCapOf 𝓷𝓽 𝔇 𝔭) (.inl l, row))
    have hnv : nVars (nodeExprC 𝓷𝓽 (routeTable X (routeTyping X)) (𝔭).1.1 𝒲 𝓐 𝓡𝓐 (decoCapOf 𝓷𝓽 𝔇 𝔭) (.inl l, row)) =
        1 + (rowWord 𝒲 𝓐 row).length := by
      have nv : nVars (occExpr (S := (routeRd X).signature) k) =
          ((routeRd X).signature.input k).length + (1 + ((routeRd X).signature.output k).length) := by
        simp [occExpr, nVars, CExpr.varKinds]
        omega
      rw [hc]
      refine nv.trans ?_
      rw [hin, hout, List.length_map, List.length_nil, Nat.zero_add]
    show ((carriedAt 𝒫 1 (row.flatMap (portSegsAt 𝓢 𝓐)) (couponMembers 𝓢 𝓐 (decoRd 𝓷𝓽 𝔇 𝔭) row).flatten ++
      readsCarried 𝒫 (portSegsAt 𝓢 𝓐) 𝒲 𝓁 𝑒 𝓔₀ 𝓐 row (couponMembers 𝓢 𝓐 (decoRd 𝓷𝓽 𝔇 𝔭) row) 𝑠
        (nodeExprC 𝓷𝓽 (routeTable X (routeTyping X)) (𝔭).1.1 𝒲 𝓐 𝓡𝓐 (decoCapOf 𝓷𝓽 𝔇 𝔭) (.inl l, row))).map
          fun e => e.2.2).Nodup
    rw [List.map_append, List.nodup_append]
    refine ⟨carriedAt_nodup 𝒫 1 _ _, hrd.1, ?_⟩
    intro a ha b hb hab
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp ha
    obtain ⟨e', he', rfl⟩ := List.mem_map.mp hb
    have h1 := hcar e he
    have h2 : 1 + (rowWord 𝒲 𝓐 row).length ≤ e'.2.2 := Eq.trans_le hnv.symm (hrd.2 e' he')
    omega
  exact fun e he e' he' hee => List.inj_on_of_nodup_map hnd he' he hee

/-- **The route's typed oracle reads a compatible turn tuple, from the carried positions**
(Lemmas 14.34 and 14.37): `compatZ_routeTD_ofCarried` at the decorated replay of the
route, at its respelled terminal state, the nodes in order at their lifts in the elimination (`routeNodes_stateOKL`), at
admissible values reading a tuple at the lift one at which the carried positions of the compiled state hold (`hC`). -/
theorem compatZ_route_ofCarried [RT.PrincipalReaders]
    {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length)
    (typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X))
    (hlabels : OwnerLabels (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hLC : LabelComponents (routeTable X (routeTyping X)) (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hcapR : ∀ v ∈ (respellState p).1.2.2, ∀ r, v.1 = .inr r →
      RecipeCapsRead ((routeDeco X p).words (respellState p)) ((routeDeco X p).raOf (respellState p)) (routeRail X)
        (routeEx X) letterCup r)
    (couponLettersL : ∀ (ρ : H) k (g : RT.Perms) (tu : TSel (routeRd X).readerCount),
      tu.letters = (routeRd X).signature.input k → (couponOutL ρ k g tu).letters = (routeRd X).signature.output k)
    (hnd : ((stateNodesW (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X p).progOf
      (routeDeco X p).addrOf (routeDeco X p).raOf (decoCapOf (routeTableSide X).NT (routeDeco X p))
      (decoNodePorts (routeTableSide X).NT (routeDeco X p))
      (decoNodeTurns (routeTableSide X).NT (routeDeco X p) tabVOf (routeRail X))
      (decoNodeCarried (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X p))
      (respellState p)).flatMap Prod.fst).Nodup)
    (hperm : ∀ v ∈ (respellState p).1.2.2, PermsL inProgram outP (nodeExprReadsC (routeEx X) (routeTableSide X).NT
      (routeTable X (routeTyping X)) (routeDeco X p).progOf (routeDeco X p).addrOf (routeDeco X p).raOf
      (decoCapOf (routeTableSide X).NT (routeDeco X p)) (respellState p) v))
    (htabs : ∀ v ∈ (𝔭).1.2.2, ∀ recipe, v.1 = .inr recipe →
      LiftedLetters.TablesOKL (routeEx X) 𝒲 letterCup tabC tabF 𝒪 𝒮 (ℭ recipe))
    (I : TDInputs TL lo tl loT hτ pv D₀ untyped ((routeDeco X p).prog (respellState p)) κ st)
    (hwv : ∀ (lam : H) (a : ℕ) (σ : DecoSel (routeRd X) (𝓡).M),
      𝓦 lam (.cap (a, false)) σ = (𝓡).den 𝒫 (capLiftR (H := H) outP lam (a, true)) σ)
    (sm : Fin (routeRd X).letters → Bool)
    (TableOK : ℕ → ℕ → ℕ → List AccTerm → List AccTerm → Option (DecoSel (routeRd X) AccTerm) → Prop)
    (hside : ∀ b : ℕ, ∀ v ∈ (𝔭).1.2.2, NodeBase (decoNodePorts (routeTableSide X).NT (routeDeco X p)) 𝔭 v b → ∀
      recipe, v.1 = .inr recipe → ∀ (leaf fr : ℕ → (𝓡).M),
      AdmShift 𝓡 𝒜 b (𝔩 v.2) (𝔑 v).1 leaf fr →
      SidesTypedLL TL lo tl loT hτ pv D₀ untyped hcount 𝒫 κ st 𝓷𝓽 𝒲 𝓡𝓐 𝓒 𝓢 (𝒸𝓌 v) (𝒸𝓋 v) outP (capLiftR outP)
        (AccTerm.eval leaf fr) (𝔩 v.2) recipe 0 0 [])
    (hcoupon : ∀ b : ℕ, ∀ v ∈ (𝔭).1.2.2, NodeBase (decoNodePorts (routeTableSide X).NT (routeDeco X p)) 𝔭 v b → ∀ l,
      v.1 = .inl l → (𝓷𝓽).listOne l = false ∧
      ∃ k, (𝓷𝓽).occNode l (rowWord 𝒲 (𝓐) v.2) = some k ∧ (routeRd X).signature.input k = [] ∧
        (routeRd X).signature.output k = (rowWord 𝒲 (𝓐) v.2).map (routeEx X).letterOf ∧ 𝒦 k = false ∧
        (∀ ρ g (τ : TSel (routeRd X).readerCount), TSel.letters τ = (routeRd X).signature.input k →
          (couponOutL ρ k g τ).length = ((routeRd X).signature.output k).length) ∧
        (∀ a ∈ (routeRd X).signature.output k, sm a = false) ∧
        ∀ (ρ : H) (leaf fr : ℕ → (𝓡).M) (y : List (Fin d)), ρ = 𝔩 v.2 →
          (AdmShift 𝓡 𝒜 b) ρ (withReads 𝓁 𝑒 𝓔₀ (𝓐) v.2 𝑠 (occExpr k)) leaf fr →
          𝒱 ρ leaf (withReads 𝓁 𝑒 𝓔₀ (𝓐) v.2 𝑠 (occExpr k)) y →
          (∀ e ∈ carriedAt 𝒫 1 (v.2.flatMap (portSegsAt (𝓢) (𝓐)))
                (couponMembers (𝓢) (𝓐) ((decoRd 𝓷𝓽 𝔇 𝔭)) v.2).flatten ++
              readsCarried 𝒫 (portSegsAt (𝓢) (𝓐)) 𝒲 𝓁 𝑒 𝓔₀ (𝓐) v.2
                (couponMembers (𝓢) (𝓐) ((decoRd 𝓷𝓽 𝔇 𝔭)) v.2) 𝑠 (occExpr k),
            𝒞 ρ (withReads 𝓁 𝑒 𝓔₀ (𝓐) v.2 𝑠 (occExpr k)) y e.2.1 e.2.2 (e.1.eval leaf fr)) →
          ∃ (yk : Fin d) (yo : List (Fin d)) (Y : StrandStart × (ℕ × ℕ × ℕ) → List (Fin d)),
            y = (yk :: yo) ++ (𝑠.filter fun st => decide (readPort 𝑒 st ∈ v.2)).flatMap Y ∧
            SlotsOf (ls := (routeRd X).signature.output k) yo
              (rowDenL 𝓡 𝒫 outP (𝓐) pl (fun e => segPairs (𝓢 (𝓐 e))) ρ v.2
                (couponMembers (𝓢) (𝓐) ((decoRd 𝓷𝓽 𝔇 𝔭)) v.2) (AccTerm.eval leaf fr)) ∧
            ∀ st ∈ 𝑠, readPort 𝑒 st ∈ v.2 →
              (Y st).length =
                nVars (readLayer (S := (routeRd X).signature) 𝓔₀ (𝓐) (readPort 𝑒 st)
                  (readPieceOf 𝓁 𝑒 st) v.2) ∧
              ReadsAtL 𝒲 sm (readLayer (S := (routeRd X).signature) 𝓔₀ (𝓐) (readPort 𝑒 st)
                  (readPieceOf 𝓁 𝑒 st) v.2)
                (Y st) ((routeRd X).signature.output k)
                (rowDenL 𝓡 𝒫 outP (𝓐) pl (fun e => segPairs (𝓢 (𝓐 e))) ρ v.2
                  (couponMembers (𝓢) (𝓐) ((decoRd 𝓷𝓽 𝔇 𝔭)) v.2) (AccTerm.eval leaf fr)))
    (howner : ∀ v ∈ (𝔭).1.2.2, ∀ recipe, v.1 = .inr recipe →
      WordsOK 𝓷𝓽 𝒲 (𝓡𝓐) (𝓒) (𝓢) 𝒫 (routeEx X) 𝒦 recipe ∧
      AtomsOK 𝓷𝓽 𝒲 (𝓡𝓐) (𝓒) (𝓢) ((𝒸𝓌 v)) ((𝒸𝓋 v)) ((tabVOf 𝔭 v)) (routeRail X) TableOK recipe 0 0 [] ∧
      recipe.segSrc (𝓢) (𝓡𝓐) = [] ∧
      (recipe.segTgt (𝓢) (𝓡𝓐)).map segKey = (v.2.flatMap (portSegsAt (𝓢) (𝓐))).map segKey)
    (hownerS : ∀ b : ℕ, ∀ v ∈ (𝔭).1.2.2, NodeBase (decoNodePorts (routeTableSide X).NT (routeDeco X p)) 𝔭 v b → ∀
      recipe, v.1 = .inr recipe →
      (∀ (ρ : H) (leaf fr : ℕ → (𝓡).M), ρ = 𝔩 v.2 → (AdmShift 𝓡 𝒜 b) ρ (𝔑 v).1 leaf fr →
        OracleFitsL outP (turnCoords (routeEx X) letterCup 𝒲) (SelAlg.explicit RT) (nodeOL 𝓡 outP 𝓦 ρ leaf fr (𝔑 v))
          (TurnLettersL TL inProgram outP (routeEx X) 𝒲 letterCup) ρ (𝔑 v).1 0) ∧
      (∀ a ∈ sideLetters (routeEx X) 𝒲 (tgtPorts (𝓡𝓐) recipe), sm a = false) ∧
      (∀ (ρ : H) (leaf fr : ℕ → (𝓡).M) (y : List (Fin d)), ρ = 𝔩 v.2 → (AdmShift 𝓡 𝒜 b) ρ (𝔑 v).1 leaf fr →
        𝒱 ρ leaf (𝔑 v).1 y →
        (∀ e ∈ 𝒫ℛ v recipe ++ ℛ𝒟 v, 𝒞 ρ (𝔑 v).1 y e.2.1 e.2.2 (e.1.eval leaf fr)) →
        RecipeFlowsFL TL hreaders code hr act inProgram outP (routeEx X) 𝒲 letterCup couponOutL 𝒦 tabC tabF sm
            ((routeCutPairs X letterCup p v).map Prod.snd) 𝓷𝓽
            (𝓡𝓐) (𝓒) (𝓢) ((𝒸𝓌 v)) ((𝒸𝓋 v)) 𝓡 𝒫 (addrLiftR outP) (AccTerm.eval leaf fr) y
            (nodeOL 𝓡 outP 𝓦 ρ leaf fr (𝔑 v)) ρ recipe 0 0 0 [] ∧
          nVars (recipeC 𝓷𝓽 𝒲 (𝓡𝓐) (𝓒) recipe) ≤ y.length ∧
          sideLetters (routeEx X) 𝒲 (srcPorts (𝓡𝓐) recipe) = [] ∧
          sideDenL 𝓡 𝒫 outP (addrLiftR outP) (𝓢) ρ (srcPorts (𝓡𝓐) recipe) [] (AccTerm.eval leaf fr) = [] ∧
          sideDenL 𝓡 𝒫 outP (addrLiftR outP) (𝓢) ρ (tgtPorts (𝓡𝓐) recipe)
              (memOut 𝓷𝓽 𝒲 (𝓡𝓐) (𝓒) (𝓢) ((𝒸𝓌 v)) ((𝒸𝓋 v)) recipe 0 0 [])
              (AccTerm.eval leaf fr) =
            rowDenL 𝓡 𝒫 outP (𝓐) pl (fun e => segPairs (𝓢 (𝓐 e))) ρ v.2 (𝔑 v).2.1
              (AccTerm.eval leaf fr) ∧
          ∃ Y : StrandStart × (ℕ × ℕ × ℕ) → List (Fin d),
            (∀ st ∈ 𝑠, readPort 𝑒 st ∈ v.2 →
              (Y st).length =
                nVars (readLayer (S := (routeRd X).signature) 𝓔₀ (𝓐) (readPort 𝑒 st)
                  (readPieceOf 𝓁 𝑒 st) v.2) ∧
              ReadsAtL 𝒲 sm (readLayer (S := (routeRd X).signature) 𝓔₀ (𝓐) (readPort 𝑒 st)
                  (readPieceOf 𝓁 𝑒 st) v.2)
                (Y st) (sideLetters (routeEx X) 𝒲 (tgtPorts (𝓡𝓐) recipe))
                (rowDenL 𝓡 𝒫 outP (𝓐) pl (fun e => segPairs (𝓢 (𝓐 e))) ρ v.2 (𝔑 v).2.1
                  (AccTerm.eval leaf fr))) ∧
            y = y.take (nVars (recipeC 𝓷𝓽 𝒲 (𝓡𝓐) (𝓒) recipe)) ++
              (𝑠.filter fun st => decide (readPort 𝑒 st ∈ v.2)).flatMap Y))
    (hyp : StepHypsL TL code act inProgram outP (routeEx X) 𝒲 𝒫 𝓡 𝒜 𝓦 pl ((routeDeco X p).segsOf 𝔭) 𝓔₀
      𝓐 𝒸𝓁 𝒱 𝒞)
    (capN : CapsRead (routeEx X) 𝒲 letterCup 𝓐 ((𝔭).1.2.2.flatMap (·.2)))
    (hag : AgreeAllL TL outP (routeEx X) 𝒲 𝒫 𝓡 𝒜 pl ((routeDeco X p).segsOf 𝔭) 𝓔₀ 𝓐 ((routeDeco X p).entOf 𝔭) 𝒸𝓁
      (decoRd 𝓷𝓽 𝔇 𝔭)
      (𝔭).1.ribbonNames.length (𝒮𝒩))
    (Tm : List (ℕ × DecoSel (routeRd X) ℕ)) (leaf fr : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H)
    (hTm : ∀ k, ((Tm.lookup k).getD (.lit [])).map pvO =
      nodeO leaf fr (𝒻𝒲) k)
    (hTyped : TypedRefsLM TL lo hτ pv pvO 𝒫 st Tm
      (slotLiftsC TL (routeEx X) 𝒲 wp outP 1 (𝒞𝓡))
      (𝒞𝓡))
    (hcc : ∀ k < nWord (𝒞𝓡),
      CupCapFollows TL lo 𝒫 (routeEx X) 𝒲 wp outP
        (keyNodeL outP 1 (𝒞𝓡) k).1
        (keyNodeL outP 1 (𝒞𝓡) k).2 ((Tm.lookup k).getD (.lit [])))
    (y : List (Fin d))
    (hA : 𝒜 1 (𝒞𝓡) leaf fr)
    (hR : 𝒱 1 leaf (𝒞𝓡) y)
    (hC : ∀ e ∈ (𝒻𝒲).2.2.2, 𝒞 1 (𝒞𝓡) y e.2.1 e.2.2 (e.1.eval leaf fr)) :
    TL.StrandCompatibleCL hreaders code act inProgram outP (routeEx X) 𝒲 letterCup couponOutL 𝒦 tabC tabF 1
      (𝒞𝓡) y
      (oracleTurns hr (decoAlg (typedDecoProgram TL lo tl 𝒫)
          (tdReading D₀ loT untyped hcount (fun h => (pv h).left) 𝒫 act κ))
        (tdOracleL TL lo hreaders 𝒫 (tableOracle Tm (fun m => (pvO m).left))
          (slotLiftsC TL (routeEx X) 𝒲 wp outP 1 (𝒞𝓡)))
        (𝒞𝓡) 0) [] ∧
    ∀ (iv : H → CExpr (routeRd X).signature → DecoSel (routeRd X) (𝓡).M → SelWord RT)
      (U : SelWord RT → TSel (routeRd X).readerCount),
    (∀ v ∈ (𝔭).1.2.2, ∀ b : ℕ, NodeBase (decoNodePorts (routeTableSide X).NT (routeDeco X p)) 𝔭 v b →
      ElimInputsOKL TL hreaders code hr act inProgram outP (routeEx X) 𝒲 letterCup couponOutL 𝒦 tabF
        (routeTable X (routeTyping X)).transportLabel 𝓡 (AdmShift 𝓡 𝒜 b) 𝓦 iv U 𝒱 𝒞 (𝔩 v.2) (𝒩 v) (𝒩𝓘 v)) →
    TL.FlowInputsL hreaders code act inProgram outP (routeEx X) 𝒲 letterCup couponOutL 𝒦 tabF
      (routeTable X (routeTyping X)).transportLabel
      (fun j => U (nodeOL 𝓡 outP iv 1 leaf fr (𝒻𝒲𝓘) j)) 1 (𝒞𝓡) y
      (oracleTurns hr (decoAlg (typedDecoProgram TL lo tl 𝒫)
          (tdReading D₀ loT untyped hcount (fun h => (pv h).left) 𝒫 act κ))
        (tdOracleL TL lo hreaders 𝒫 (tableOracle Tm (fun m => (pvO m).left))
          (slotLiftsC TL (routeEx X) 𝒲 wp outP 1 (𝒞𝓡)))
        (𝒞𝓡) 0) 0 [] := by
  have hT' := respellState_terminal (routeTable X (routeTyping X)) p hT hprobes
  have hN := routeNodes_stateOKL (X := X) (tabVOf := tabVOf) (TL := TL) (lo := lo) (tl := tl) (loT := loT) (hτ := hτ)
    (pv := pv) (D₀ := D₀) (untyped := untyped) (hcount := hcount) (κ := κ) (st := st) (code := code) (hr := hr)
    (inProgram := inProgram) (outP := outP) (wp := wp) (letterCup := letterCup) (couponOutL := couponOutL) (tabC := tabC)
    (tabF := tabF) (ν := ν) (pl := pl) hT hprobes typed hlabels hLC I hyp.act1 hyp.outPerm hyp.wordsEmpty couponLettersL
    hcapR htabs hwv sm TableOK hside hcoupon howner hownerS
  exact compatZ_routeTD_ofCarried (Xr := routeEx X) (NT := (routeTableSide X).NT) (TR := routeTable X (routeTyping X))
    (progOf := (routeDeco X p).progOf) (addrOf := (routeDeco X p).addrOf) (raOf := (routeDeco X p).raOf)
    (capOf := decoCapOf (routeTableSide X).NT (routeDeco X p)) (segsOf := (routeDeco X p).segsOf)
    (entOf := (routeDeco X p).entOf) (nodePorts := decoNodePorts (routeTableSide X).NT (routeDeco X p))
    (nodeTurns := decoNodeTurns (routeTableSide X).NT (routeDeco X p) tabVOf (routeRail X)) (nodeInputs :=
      CutGraph.decoInputsOf (routeTableSide X).NT (routeDeco X p) (routeTable X (routeTyping X)).transportLabel)
    (nodeCarried := decoNodeCarried (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X p))
    (T := TL) (lo := lo) (tl := tl) (loT := loT) (hτ := hτ) (pv := pv) (pvO := pvO) (D₀ := D₀) (untyped := untyped)
    (hcount := hcount) (κ := κ) (st := st) (code := code) (hr := hr) (inProgram := inProgram) (outP := outP) (wp := wp)
    (letterCup := letterCup) (couponOutL := couponOutL) (carries := 𝒦) (tabC := tabC) (tabF := tabF)
    (trLabel := (routeTable X (routeTyping X)).transportLabel) (ν := ν) (pl := pl)
    (rd := decoRd (routeTableSide X).NT (routeDeco X p)) (cl := 𝒸𝓁) (Cr := 𝒞) (respellState p) I hT' hyp capN hN hnd
    hperm hag Tm leaf fr hTm hTyped hcc y hA hR hC

/-- **The route's typed oracle reads a compatible turn tuple on `Z_*`** (Lemmas 14.34 and 14.37):
`compatZ_routeTD` at the decorated replay of the route, at
its respelled terminal state, with the carried positions `SlotAtTD` read at the carried lift `tdCl`, the decorations at
`pv` and the members of the oracle table at `pvO`. The nodes are in order at their lifts in the elimination
(`routeNodes_stateOKL`, owners off their cut pairs by `routeOwners_stateOKFL`) and live there (`routeLive_vertices`, its
coupon vertices in order by `routeNodes_stateOKL`): the carried variables hold slots carrying their positions when the
carried entries read the letters of their decorated letters at their variables, their ports are typed and no two share a
variable (`slotsAtTD_of_entries`), and the returns of the cuts are carried at the oracle values at the kind of the
letter of their cut (`retOracle_ownerL`, `hretO_tdD`). Moreover, at every reader `iv` and untyping `U` at which every
pair of runs of a node, the oracle values and the inputs of its transports (`CutGraph.decoInputsOf`), is in order for
the inputs at its lift, at that turn tuple the carried positions at the input of every transport are the words of the
run on the inputs read by `iv` and `U` (Lemma 14.34). The carried positions of the compiled state
hold there as well (the
last conjunct); from them the compatibility and the inputs follow (`compatZ_route_ofCarried`). -/
theorem compatZ_route [RT.PrincipalReaders] {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length)
    (typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X))
    (hlabels : OwnerLabels (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hLC : LabelComponents (routeTable X (routeTyping X)) (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    {Xf : (routeTable X (routeTyping X)).FoldedExtraction}
    (hshapes : RouteOwnerShapes (routeTable X (routeTyping X)) Xf (routeTableSide X).NT.listOne
      (routeTableSide X).NT.decoder (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel))
      (routeRail X) (routeTable X (routeTyping X)).transportLabel p)
    (hcapR : ∀ v ∈ (respellState p).1.2.2, ∀ r, v.1 = .inr r →
      RecipeCapsRead ((routeDeco X p).words (respellState p)) ((routeDeco X p).raOf (respellState p)) (routeRail X)
        (routeEx X) letterCup r)
    (hTin : ∀ v ∈ (respellState p).1.2.2, ∀ r, v.1 = .inr r → ∀ c ∈ recipeTriples r,
      (routeTableSide X).NT.listOne c.1 = true → ∀ j s,
      ((routeDeco X p).segsAt (respellState p) ((routeDeco X p).raOf (respellState p) c.2.1))[j]? = some s →
      segInFresh (routeTableSide X).NT ((routeDeco X p).segsAt (respellState p)) c.1
        ((routeDeco X p).raOf (respellState p) c.2.1) ((routeDeco X p).raOf (respellState p) c.2.2) j = true →
      s.2.2.1 = false → ∀ leaf fr : ℕ → (routeRd X).Perms,
        ((routeDeco X p).memOf (respellState p) v s).eval leaf fr = 1)
    (couponLettersL : ∀ (ρ : H) k (g : RT.Perms) (tu : TSel (routeRd X).readerCount),
      tu.letters = (routeRd X).signature.input k → (couponOutL ρ k g tu).letters = (routeRd X).signature.output k)
    (hnd : ((stateNodesW (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X p).progOf
      (routeDeco X p).addrOf (routeDeco X p).raOf (decoCapOf (routeTableSide X).NT (routeDeco X p))
      (decoNodePorts (routeTableSide X).NT (routeDeco X p))
      (decoNodeTurns (routeTableSide X).NT (routeDeco X p) tabVOf (routeRail X))
      (decoNodeCarried (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X p))
      (respellState p)).flatMap Prod.fst).Nodup)
    (hperm : ∀ v ∈ (respellState p).1.2.2, PermsL inProgram outP (nodeExprReadsC (routeEx X) (routeTableSide X).NT
      (routeTable X (routeTyping X)) (routeDeco X p).progOf (routeDeco X p).addrOf (routeDeco X p).raOf
      (decoCapOf (routeTableSide X).NT (routeDeco X p)) (respellState p) v))
    (hpos : ∀ a, 0 < (routeRd X).readerCount a)
    (hEntC : ∀ v ∈ (𝔭).1.2.2, ∀ l, v.1 = .inl l → ∀ e ∈ (𝒩 v).2.2.2,
      ∃ t', (decoWordAt 𝒫 e.2.1.1 e.2.1.2.2)[e.2.1.2.1]? = some t' ∧
        (CExpr.varKinds (𝒩 v).1)[e.2.2]? = some (some (lo t'.1)) ∧
        ∃ u, TypesPort TL lo st (fun h => (pv h).right) 𝒫 (e.2.1.1, e.2.1.2.2) u)
    (hDs : ∀ lab a, (Ds.start lab a : ℕ) = D₀.start lab a)
    (hStC : ∀ v ∈ (𝔭).1.2.2, ∀ l, v.1 = .inl l → ∀ b : ℕ, NodeBase (decoNodePorts (routeTableSide X).NT (routeDeco X
      p)) 𝔭 v b → ∀ leaf fr : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H,
      AdmShift 𝓡 𝒜 b (𝔩 v.2) (𝒩 v).1 leaf fr → ∀ s ∈ (𝔐 v).1, ∀ e ∈ (𝒩 v).2.2.2, e.2.2 = s.2 →
        ∃ t', (decoWordAt 𝒫 e.2.1.1 e.2.1.2.2)[e.2.1.2.1]? = some t' ∧
        (CExpr.varKinds (𝒩 v).1)[e.2.2]? = some (some (lo t'.1)) ∧ t'.2.1 = s.1 ∧
          e.1.eval leaf fr * decoPairU hτ.act hτ.mul pv t' = 1)
    (htabs : ∀ v ∈ (𝔭).1.2.2, ∀ recipe, v.1 = .inr recipe →
      LiftedLetters.TablesOKL (routeEx X) 𝒲 letterCup tabC tabF 𝒪 𝒮 (ℭ recipe))
    (hEntO : ∀ v ∈ (𝔭).1.2.2, ∀ recipe, v.1 = .inr recipe → ∀ e ∈ (𝒫ℛ v recipe) ++ ℛ𝒟 v,
      ∃ t', (decoWordAt 𝒫 e.2.1.1 e.2.1.2.2)[e.2.1.2.1]? = some t' ∧
        (CExpr.varKinds (𝒩 v).1)[e.2.2]? = some (some (lo t'.1)) ∧
        ∃ u, TypesPort TL lo st (fun h => (pv h).right) 𝒫 (e.2.1.1, e.2.1.2.2) u)
    (hUniqO : ∀ v ∈ (𝔭).1.2.2, ∀ recipe, v.1 = .inr recipe → ∀ e ∈ (𝒫ℛ v recipe) ++ ℛ𝒟 v,
      ∀ e' ∈ (𝒫ℛ v recipe) ++ ℛ𝒟 v, e'.2.2 = e.2.2 → e' = e)
    (hStO : ∀ v ∈ (𝔭).1.2.2, ∀ recipe, v.1 = .inr recipe → ∀ b : ℕ, NodeBase (decoNodePorts (routeTableSide X).NT
      (routeDeco X p)) 𝔭 v b →
      ∀ leaf fr : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H,
      AdmShift 𝓡 𝒜 b (𝔩 v.2) (𝒩 v).1 leaf fr →
      ∀ s ∈ (𝔐 v).1, ∀ e ∈ (𝒫ℛ v recipe) ++ ℛ𝒟 v, e.2.2 = s.2 →
        ∃ t', (decoWordAt 𝒫 e.2.1.1 e.2.1.2.2)[e.2.1.2.1]? = some t' ∧
          (CExpr.varKinds (𝒩 v).1)[e.2.2]? = some (some (lo t'.1)) ∧ t'.2.1 = s.1 ∧
            e.1.eval leaf fr * decoPairU hτ.act hτ.mul pv t' = 1)
    (hEntR : ∀ v ∈ (𝔭).1.2.2, ∀ recipe, v.1 = .inr recipe → ∀ q ∈ 𝒫𝒞 v recipe, ∀ u : DecoLetter,
      (decoWordAt 𝒫 q.1.2.1.1 q.1.2.1.2.2)[q.1.2.1.2.1]? = some u →
        (CExpr.varKinds (𝒩 v).1)[q.1.2.2]? = some (some (lo (dualLetter u.1))) ∧
          ∃ w, TypesPort TL lo st (fun h => (pv h).right) 𝒫 (q.1.2.1.1, q.1.2.1.2.2) w)
    (I : TDInputs TL lo tl loT hτ pv D₀ untyped ((routeDeco X p).prog (respellState p)) κ st)
    (hwv : ∀ (lam : H) (a : ℕ) (σ : DecoSel (routeRd X) (𝓡).M),
      𝓦 lam (.cap (a, false)) σ = (𝓡).den 𝒫 (capLiftR outP lam (a, true) : H) σ)
    (sm : Fin (routeRd X).letters → Bool)
    (TableOK : ℕ → ℕ → ℕ → List AccTerm → List AccTerm → Option (DecoSel (routeRd X) AccTerm) → Prop)
    (hside : ∀ b : ℕ, ∀ v ∈ (𝔭).1.2.2, NodeBase (decoNodePorts (routeTableSide X).NT (routeDeco X p)) 𝔭 v b → ∀
      recipe, v.1 = .inr recipe → ∀ (leaf fr : ℕ → (𝓡).M),
      AdmShift 𝓡 𝒜 b (𝔩 v.2) (𝔑 v).1 leaf fr →
      SidesTypedLL TL lo tl loT hτ pv D₀ untyped hcount 𝒫 κ st 𝓷𝓽 𝒲 𝓡𝓐 𝓒 𝓢 (𝒸𝓌 v) (𝒸𝓋 v) outP (capLiftR outP)
        (AccTerm.eval leaf fr) (𝔩 v.2) recipe 0 0 [])
    (hcoupon : ∀ b : ℕ, ∀ v ∈ (𝔭).1.2.2, NodeBase (decoNodePorts (routeTableSide X).NT (routeDeco X p)) 𝔭 v b → ∀ l,
      v.1 = .inl l → (𝓷𝓽).listOne l = false ∧
      ∃ k, (𝓷𝓽).occNode l (rowWord 𝒲 (𝓐) v.2) = some k ∧ (routeRd X).signature.input k = [] ∧
        (routeRd X).signature.output k = (rowWord 𝒲 (𝓐) v.2).map (routeEx X).letterOf ∧ 𝒦 k = false ∧
        (∀ ρ g (τ : TSel (routeRd X).readerCount), TSel.letters τ = (routeRd X).signature.input k →
          (couponOutL ρ k g τ).length = ((routeRd X).signature.output k).length) ∧
        (∀ a ∈ (routeRd X).signature.output k, sm a = false) ∧
        ∀ (ρ : H) (leaf fr : ℕ → (𝓡).M) (y : List (Fin d)), ρ = 𝔩 v.2 →
          (AdmShift 𝓡 𝒜 b) ρ (withReads 𝓁 𝑒 𝓔₀ (𝓐) v.2 𝑠 (occExpr k)) leaf fr →
          𝒱 ρ leaf (withReads 𝓁 𝑒 𝓔₀ (𝓐) v.2 𝑠 (occExpr k)) y →
          (∀ e ∈ carriedAt 𝒫 1 (v.2.flatMap (portSegsAt (𝓢) (𝓐)))
                (couponMembers (𝓢) (𝓐) ((decoRd 𝓷𝓽 𝔇 𝔭)) v.2).flatten ++
              readsCarried 𝒫 (portSegsAt (𝓢) (𝓐)) 𝒲 𝓁 𝑒 𝓔₀ (𝓐) v.2
                (couponMembers (𝓢) (𝓐) ((decoRd 𝓷𝓽 𝔇 𝔭)) v.2) 𝑠 (occExpr k),
            𝒞 ρ (withReads 𝓁 𝑒 𝓔₀ (𝓐) v.2 𝑠 (occExpr k)) y e.2.1 e.2.2 (e.1.eval leaf fr)) →
          ∃ (yk : Fin d) (yo : List (Fin d)) (Y : StrandStart × (ℕ × ℕ × ℕ) → List (Fin d)),
            y = (yk :: yo) ++ (𝑠.filter fun st => decide (readPort 𝑒 st ∈ v.2)).flatMap Y ∧
            SlotsOf (ls := (routeRd X).signature.output k) yo
              (rowDenL 𝓡 𝒫 outP (𝓐) pl (fun e => segPairs (𝓢 (𝓐 e))) ρ v.2
                (couponMembers (𝓢) (𝓐) ((decoRd 𝓷𝓽 𝔇 𝔭)) v.2) (AccTerm.eval leaf fr)) ∧
            ∀ st ∈ 𝑠, readPort 𝑒 st ∈ v.2 →
              (Y st).length =
                nVars (readLayer (S := (routeRd X).signature) 𝓔₀ (𝓐) (readPort 𝑒 st)
                  (readPieceOf 𝓁 𝑒 st) v.2) ∧
              ReadsAtL 𝒲 sm (readLayer (S := (routeRd X).signature) 𝓔₀ (𝓐) (readPort 𝑒 st)
                  (readPieceOf 𝓁 𝑒 st) v.2)
                (Y st) ((routeRd X).signature.output k)
                (rowDenL 𝓡 𝒫 outP (𝓐) pl (fun e => segPairs (𝓢 (𝓐 e))) ρ v.2
                  (couponMembers (𝓢) (𝓐) ((decoRd 𝓷𝓽 𝔇 𝔭)) v.2) (AccTerm.eval leaf fr)))
    (howner : ∀ v ∈ (𝔭).1.2.2, ∀ recipe, v.1 = .inr recipe →
      WordsOK 𝓷𝓽 𝒲 (𝓡𝓐) (𝓒) (𝓢) 𝒫 (routeEx X) 𝒦 recipe ∧
      AtomsOK 𝓷𝓽 𝒲 (𝓡𝓐) (𝓒) (𝓢) ((𝒸𝓌 v)) ((𝒸𝓋 v)) ((tabVOf 𝔭 v)) (routeRail X) TableOK recipe 0 0 [] ∧
      recipe.segSrc (𝓢) (𝓡𝓐) = [] ∧
      (recipe.segTgt (𝓢) (𝓡𝓐)).map segKey = (v.2.flatMap (portSegsAt (𝓢) (𝓐))).map segKey)
    (hownerS : ∀ b : ℕ, ∀ v ∈ (𝔭).1.2.2, NodeBase (decoNodePorts (routeTableSide X).NT (routeDeco X p)) 𝔭 v b → ∀
      recipe, v.1 = .inr recipe →
      (∀ (ρ : H) (leaf fr : ℕ → (𝓡).M), ρ = 𝔩 v.2 → (AdmShift 𝓡 𝒜 b) ρ (𝔑 v).1 leaf fr →
        OracleFitsL outP (turnCoords (routeEx X) letterCup 𝒲) (SelAlg.explicit RT) (nodeOL 𝓡 outP 𝓦 ρ leaf fr (𝔑 v))
          (TurnLettersL TL inProgram outP (routeEx X) 𝒲 letterCup) ρ (𝔑 v).1 0) ∧
      (∀ a ∈ sideLetters (routeEx X) 𝒲 (tgtPorts (𝓡𝓐) recipe), sm a = false) ∧
      (∀ (ρ : H) (leaf fr : ℕ → (𝓡).M) (y : List (Fin d)), ρ = 𝔩 v.2 → (AdmShift 𝓡 𝒜 b) ρ (𝔑 v).1 leaf fr →
        𝒱 ρ leaf (𝔑 v).1 y →
        (∀ e ∈ 𝒫ℛ v recipe ++ ℛ𝒟 v, 𝒞 ρ (𝔑 v).1 y e.2.1 e.2.2 (e.1.eval leaf fr)) →
        RecipeFlowsFL TL hreaders code hr act inProgram outP (routeEx X) 𝒲 letterCup couponOutL 𝒦 tabC tabF sm
            ((routeCutPairs X letterCup p v).map Prod.snd) 𝓷𝓽
            (𝓡𝓐) (𝓒) (𝓢) ((𝒸𝓌 v)) ((𝒸𝓋 v)) 𝓡 𝒫 (addrLiftR outP) (AccTerm.eval leaf fr) y
            (nodeOL 𝓡 outP 𝓦 ρ leaf fr (𝔑 v)) ρ recipe 0 0 0 [] ∧
          nVars (recipeC 𝓷𝓽 𝒲 (𝓡𝓐) (𝓒) recipe) ≤ y.length ∧
          sideLetters (routeEx X) 𝒲 (srcPorts (𝓡𝓐) recipe) = [] ∧
          sideDenL 𝓡 𝒫 outP (addrLiftR outP) (𝓢) ρ (srcPorts (𝓡𝓐) recipe) [] (AccTerm.eval leaf fr) = [] ∧
          sideDenL 𝓡 𝒫 outP (addrLiftR outP) (𝓢) ρ (tgtPorts (𝓡𝓐) recipe)
              (memOut 𝓷𝓽 𝒲 (𝓡𝓐) (𝓒) (𝓢) ((𝒸𝓌 v)) ((𝒸𝓋 v)) recipe 0 0 [])
              (AccTerm.eval leaf fr) =
            rowDenL 𝓡 𝒫 outP (𝓐) pl (fun e => segPairs (𝓢 (𝓐 e))) ρ v.2 (𝔑 v).2.1
              (AccTerm.eval leaf fr) ∧
          ∃ Y : StrandStart × (ℕ × ℕ × ℕ) → List (Fin d),
            (∀ st ∈ 𝑠, readPort 𝑒 st ∈ v.2 →
              (Y st).length =
                nVars (readLayer (S := (routeRd X).signature) 𝓔₀ (𝓐) (readPort 𝑒 st)
                  (readPieceOf 𝓁 𝑒 st) v.2) ∧
              ReadsAtL 𝒲 sm (readLayer (S := (routeRd X).signature) 𝓔₀ (𝓐) (readPort 𝑒 st)
                  (readPieceOf 𝓁 𝑒 st) v.2)
                (Y st) (sideLetters (routeEx X) 𝒲 (tgtPorts (𝓡𝓐) recipe))
                (rowDenL 𝓡 𝒫 outP (𝓐) pl (fun e => segPairs (𝓢 (𝓐 e))) ρ v.2 (𝔑 v).2.1
                  (AccTerm.eval leaf fr))) ∧
            y = y.take (nVars (recipeC 𝓷𝓽 𝒲 (𝓡𝓐) (𝓒) recipe)) ++
              (𝑠.filter fun st => decide (readPort 𝑒 st ∈ v.2)).flatMap Y))
    (hyp : StepHypsL TL code act inProgram outP (routeEx X) 𝒲 𝒫 𝓡 𝒜 𝓦 pl ((routeDeco X p).segsOf 𝔭) 𝓔₀
      𝓐 𝒸𝓁 𝒱 𝒞)
    (hypL : LiveHypsL TL code act inProgram outP (routeEx X) 𝒲 𝒫 𝓡 𝒜 pl ((routeDeco X p).segsOf 𝔭) 𝓔₀ 𝓐
      ((routeDeco X p).entOf 𝔭) ((routeDeco X p).rrOf 𝔭) 𝒱 𝒞)
    (capN : CapsRead (routeEx X) 𝒲 letterCup 𝓐 ((𝔭).1.2.2.flatMap (·.2)))
    (hag : AgreeAllL TL outP (routeEx X) 𝒲 𝒫 𝓡 𝒜 pl ((routeDeco X p).segsOf 𝔭) 𝓔₀ 𝓐 ((routeDeco X p).entOf 𝔭) 𝒸𝓁
      (decoRd 𝓷𝓽 𝔇 𝔭)
      (𝔭).1.ribbonNames.length (𝒮𝒩))
    (hlv : LiveAllL TL outP (routeEx X) 𝒲 𝒫 𝓡 𝒜 pl ((routeDeco X p).segsOf 𝔭) 𝓔₀ 𝓐 ((routeDeco X p).entOf 𝔭) 𝒞
      (𝔭).1.ribbonNames.length (𝒮𝒩))
    (Tm : List (ℕ × DecoSel (routeRd X) ℕ)) (leaf fr : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H)
    (hTm : ∀ k, ((Tm.lookup k).getD (.lit [])).map pvO =
      nodeO leaf fr (𝒻𝒲) k)
    (hTyped : TypedRefsLM TL lo hτ pv pvO 𝒫 st Tm
      (slotLiftsC TL (routeEx X) 𝒲 wp outP 1 (𝒞𝓡))
      (𝒞𝓡))
    (hcc : ∀ k < nWord (𝒞𝓡),
      CupCapFollows TL lo 𝒫 (routeEx X) 𝒲 wp outP
        (keyNodeL outP 1 (𝒞𝓡) k).1
        (keyNodeL outP 1 (𝒞𝓡) k).2 ((Tm.lookup k).getD (.lit [])))
    (y t' : List (Fin d))
    (hA : 𝒜 1 (𝒞𝓡) leaf fr)
    (hR : 𝒱 1 leaf (𝒞𝓡) y)
    (hS : StartPrem (routeEx X) 𝒲 letterCup Ds
      (𝒻𝓜).2
      (𝒞𝓡) y t')
    (ht' : t'.length = nTurns (routeEx X) 𝒲 letterCup (𝒞𝓡))
    (hc' : TL.StrandCompatibleCL hreaders code act inProgram outP (routeEx X) 𝒲 letterCup couponOutL 𝒦 tabC tabF 1
      (𝒞𝓡) y t' []) :
    TL.StrandCompatibleCL hreaders code act inProgram outP (routeEx X) 𝒲 letterCup couponOutL 𝒦 tabC tabF 1
      (𝒞𝓡) y
      (oracleTurns hr (decoAlg (typedDecoProgram TL lo tl 𝒫)
          (tdReading D₀ loT untyped hcount (fun h => (pv h).left) 𝒫 act κ))
        (tdOracleL TL lo hreaders 𝒫 (tableOracle Tm (fun m => (pvO m).left))
          (slotLiftsC TL (routeEx X) 𝒲 wp outP 1 (𝒞𝓡)))
        (𝒞𝓡) 0) [] ∧
    (∀ (iv : H → CExpr (routeRd X).signature → DecoSel (routeRd X) (𝓡).M → SelWord RT)
      (U : SelWord RT → TSel (routeRd X).readerCount),
    (∀ v ∈ (𝔭).1.2.2, ∀ b : ℕ, NodeBase (decoNodePorts (routeTableSide X).NT (routeDeco X p)) 𝔭 v b →
      ElimInputsOKL TL hreaders code hr act inProgram outP (routeEx X) 𝒲 letterCup couponOutL 𝒦 tabF
        (routeTable X (routeTyping X)).transportLabel 𝓡 (AdmShift 𝓡 𝒜 b) 𝓦 iv U 𝒱 𝒞 (𝔩 v.2) (𝒩 v) (𝒩𝓘 v)) →
    TL.FlowInputsL hreaders code act inProgram outP (routeEx X) 𝒲 letterCup couponOutL 𝒦 tabF
      (routeTable X (routeTyping X)).transportLabel
      (fun j => U (nodeOL 𝓡 outP iv 1 leaf fr (𝒻𝒲𝓘) j)) 1 (𝒞𝓡) y
      (oracleTurns hr (decoAlg (typedDecoProgram TL lo tl 𝒫)
          (tdReading D₀ loT untyped hcount (fun h => (pv h).left) 𝒫 act κ))
        (tdOracleL TL lo hreaders 𝒫 (tableOracle Tm (fun m => (pvO m).left))
          (slotLiftsC TL (routeEx X) 𝒲 wp outP 1 (𝒞𝓡)))
        (𝒞𝓡) 0) 0 []) ∧
    ∀ e ∈ (𝒻𝒲).2.2.2, 𝒞 1 (𝒞𝓡) y e.2.1 e.2.2 (e.1.eval leaf fr) := by
  have hT' := respellState_terminal (routeTable X (routeTyping X)) p hT hprobes
  have hN := routeNodes_stateOKL (X := X) (tabVOf := tabVOf) (TL := TL) (lo := lo) (tl := tl) (loT := loT) (hτ := hτ)
    (pv := pv) (D₀ := D₀) (untyped := untyped) (hcount := hcount) (κ := κ) (st := st) (code := code) (hr := hr)
    (inProgram := inProgram) (outP := outP) (wp := wp) (letterCup := letterCup) (couponOutL := couponOutL) (tabC := tabC)
    (tabF := tabF) (ν := ν) (pl := pl) hT hprobes typed hlabels hLC I hyp.act1 hyp.outPerm hyp.wordsEmpty
    couponLettersL hcapR htabs hwv sm TableOK hside hcoupon howner hownerS
  have hws : ∀ a, ((𝒫).word a).map Prod.fst = (𝒲).word a := fun a => word_eraseDecorated _ a
  have hretO : ∀ v ∈ (𝔭).1.2.2, ∀ recipe, v.1 = .inr recipe → ∀ b : ℕ, NodeBase (decoNodePorts (routeTableSide X).NT
    (routeDeco X p)) 𝔭 v b → ∀ q ∈ 𝒫𝒞 v recipe,
      ∀ (leaf fr : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H) (y : List (Fin d)),
        AdmShift 𝓡 𝒜 b (𝔩 v.2) (𝒩 v).1 leaf fr →
        slotVal y q.1.2.2 = slotVal (oracleTurns hr (SelAlg.explicit RT)
          (nodeOL 𝓡 outP 𝓦 (𝔩 v.2) leaf fr (𝒩 v)) (𝒩 v).1 0) q.2 →
        𝒞 (𝔩 v.2) (𝒩 v).1 y q.1.2.1 q.1.2.2 (q.1.1.eval leaf fr) := by
    intro v hv recipe hrc b hB q hq leaf fr y hA hy
    have hnv := (hN v hv b hB).2.2.2.1 q.1
    obtain ⟨kind, row⟩ := v
    obtain rfl : kind = .inr recipe := hrc
    obtain ⟨fits₀, -, -⟩ := hownerS b _ hv hB recipe rfl
    obtain ⟨hW, hA', hsrc, -⟩ := howner _ hv recipe rfl
    have fits : ∀ (ρ : H) (leaf fr : ℕ → (𝓡).M), (ρ = 𝔩 row ∧ AdmShift 𝓡 𝒜 b ρ (𝔑 (.inr recipe, row)).1 leaf fr) →
        OracleFitsL outP (turnCoords (routeEx X) letterCup 𝒲) (SelAlg.explicit RT)
          (nodeOL 𝓡 outP 𝓦 ρ leaf fr (𝔑 (.inr recipe, row))) (TurnLettersL TL inProgram outP (routeEx X) 𝒲 letterCup) ρ
          (𝔑 (.inr recipe, row)).1 0 :=
      fun ρ leaf fr hA => fits₀ ρ leaf fr hA.1 hA.2
    have hret := retOracle_ownerL (T := TL) (lo := lo) (tl := tl) (loT := loT) (hτ := hτ) (pv := pv) (D₀ := D₀)
      (untyped := untyped) (hcount := hcount) (P := 𝒫) (κ := κ) (st := st) (NT := 𝓷𝓽) (ws := 𝒲) (ra := 𝓡𝓐)
      (cutsAt := 𝓒) (segs := 𝓢) (cw := 𝒸𝓌 (.inr recipe, row)) (cv := 𝒸𝓋 (.inr recipe, row)) (outP := outP)
      (pl := capLiftR outP) (tabV := tabVOf 𝔭 (.inr recipe, row)) (rail := routeRail X) (X := routeEx X)
      (carries := 𝒦)
      (letterCup := letterCup) (hr := hr) (TableOK := TableOK) (wv := 𝓦) I hws (routeDeco_cutRail X p) hwv
      hyp.wordsEmpty recipe 𝓁 𝑒 𝓔₀ 𝓐 row 𝑠 (𝒩 (.inr recipe, row)) rfl rfl hW hA' hsrc
      (fun ρ c l f => ρ = 𝔩 row ∧ AdmShift 𝓡 𝒜 b ρ c l f)
      (fun ρ leaf fr hAd => by
        obtain ⟨rfl, hAd⟩ := hAd
        exact hside b _ hv hB recipe rfl leaf fr hAd) _ fits q hq
    exact hretO_tdD TL lo tl loT hτ pv D₀ untyped hcount 𝒫 κ st hr outP
      (fun ρ c l f => ρ = 𝔩 row ∧ AdmShift 𝓡 𝒜 b ρ c l f) 𝓦 I _ q.2 q.1 hret
      (fun ρ leaf' fr' _ u hu => ⟨(hEntR _ hv recipe rfl q hq u hu).1,
        getElem?_varLiftsL_isSome outP ρ _ (hnv (List.mem_append_left _
          (passCuts_sub _ _ _ _ _ _ _ _ _ _ recipe 0 0 0 [] q hq))),
        (hEntR _ hv recipe rfl q hq u hu).2⟩) _ leaf fr y ⟨rfl, hA⟩ hy
  have hlive := routeLive_vertices (X := X) (tabVOf := tabVOf) (TL := TL) (lo := lo) (tl := tl) (loT := loT)
    (hτ := hτ) (pv := pv) (D₀ := D₀) (untyped := untyped) (hcount := hcount) (κ := κ) (st := st) (code := code)
    (hr := hr) (inProgram := inProgram) (outP := outP) (wp := wp) (letterCup := letterCup) (couponOutL := couponOutL)
    (tabC := tabC) (tabF := tabF) (Ds := Ds) (ν := ν) (pl := pl) hT hprobes typed hlabels hLC hshapes hcapR hTin
    hyp.act1 couponLettersL hyp.letters hnd hpos (fun v hv _ _ b hB => (hN v hv b hB).2)
    (fun v hv l hl _ _ leaf fr _ => slotsAtTD_of_entries TL lo tl loT hτ pv D₀ untyped hcount 𝒫 κ st code hr outP I
      (𝒩 v).1 _ (𝔩 v.2) leaf fr (hEntC v hv l hl)
      (routeCoupon_carried_uniq X tabVOf hT hprobes typed hlabels hLC v hv l hl))
    (fun v hv l hl b hB leaf fr y₀ hA hC => startsAtTD_of_entries TL lo hτ pv D₀ 𝒫 st outP (𝒩 v).1 _ (𝔩 v.2)
      (AccTerm.eval leaf fr) (𝔐 v) Ds hDs (hStC v hv l hl b hB leaf fr hA) y₀ hC)
    (routeOwners_stateOKFL (X := X) (tabVOf := tabVOf) (TL := TL) (lo := lo) (tl := tl) (loT := loT) (hτ := hτ)
      (pv := pv) (D₀ := D₀) (untyped := untyped) (hcount := hcount) (κ := κ) (st := st) (code := code) (hr := hr)
      (inProgram := inProgram) (outP := outP) (wp := wp) (letterCup := letterCup) (couponOutL := couponOutL) (tabC := tabC)
      (tabF := tabF) (ν := ν) (pl := pl) hT hprobes typed hlabels hLC hyp.act1 hyp.outPerm hyp.wordsEmpty sm TableOK
      howner hownerS) htabs
    (fun v hv recipe hrc _ _ leaf fr _ => slotsAtTD_of_entries TL lo tl loT hτ pv D₀ untyped hcount 𝒫 κ st code hr
      outP I
      (𝒩 v).1 _ (𝔩 v.2) leaf fr (hEntO v hv recipe hrc) (hUniqO v hv recipe hrc))
    (fun v hv recipe hrc b hB leaf fr y₀ hA hC => startsAtTD_of_entries TL lo hτ pv D₀ 𝒫 st outP (𝒩 v).1 _ (𝔩 v.2)
      (AccTerm.eval leaf fr) (𝔐 v) Ds hDs (hStO v hv recipe hrc b hB leaf fr hA) y₀ hC)
    hretO
  exact compatZ_routeTD (Xr := routeEx X) (NT := (routeTableSide X).NT) (TR := routeTable X (routeTyping X))
    (progOf := (routeDeco X p).progOf) (addrOf := (routeDeco X p).addrOf) (raOf := (routeDeco X p).raOf)
    (capOf := decoCapOf (routeTableSide X).NT (routeDeco X p)) (segsOf := (routeDeco X p).segsOf)
    (entOf := (routeDeco X p).entOf) (nodePorts := decoNodePorts (routeTableSide X).NT (routeDeco X p))
    (nodeTurns := decoNodeTurns (routeTableSide X).NT (routeDeco X p) tabVOf (routeRail X))
    (nodeInputs := CutGraph.decoInputsOf (routeTableSide X).NT (routeDeco X p)
      (routeTable X (routeTyping X)).transportLabel)
    (nodeCarried := decoNodeCarried (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X p))
    (nodeMarks := decoTypingNodeMarks (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X p))
    (T := TL) (lo := lo) (tl := tl) (loT := loT) (hτ := hτ) (pv := pv) (pvO := pvO) (D₀ := D₀) (untyped := untyped)
    (hcount := hcount) (κ := κ) (st := st) (code := code) (hr := hr) (inProgram := inProgram) (outP := outP) (wp := wp)
    (letterCup := letterCup) (couponOutL := couponOutL) (carries := 𝒦) (tabC := tabC) (tabF := tabF) (Ds := Ds)
    (trLabel := (routeTable X (routeTyping X)).transportLabel)
    (ν := ν) (pl := pl) (rd := decoRd (routeTableSide X).NT (routeDeco X p)) (rr := (routeDeco X p).rrOf)
    (cl := 𝒸𝓁) (Cr := 𝒞) (respellState p) I hT' hyp hypL capN hN hlive hnd hperm hag hlv Tm leaf fr hTm hTyped hcc
    y t' hA hR hS ht' hc'

end RouteNodes

end SymPlGH.Record.Direct
