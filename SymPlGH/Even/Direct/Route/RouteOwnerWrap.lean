module

public import SymPlGH.Even.Direct.Route.RouteOwnerInv
public import SymPlGH.Even.Direct.Route.RouteOwnerTabs
public import SymPlGH.Even.Direct.Route.RouteOwnerTurns
public import SymPlGH.Even.Direct.Route.RouteOwnerFlags
public import SymPlGH.Even.Direct.Elim.ElimOwnerRanks
public import SymPlGH.Even.Direct.Elim.ElimOwnerReadRuns
public import SymPlGH.Even.Direct.Elim.ElimOwnerThreadG

/-!
# The owner nodes of the route are in order

Lemmas 12.1 and 14.37, at the typed datum (Lemmas 14.24 and 14.37).

The tables of list `1` of the owners of the route are untwisted when the currents and the rails do not move the lifts
(`routeOwner_tablesUntwisted`): a transport `X M → N′ X` between currents, COPY and the coupons of the enlarged COPY on
the rails, the closure `[Mᵛ] → [Aᵛ, A]` of a chart of a bank current, an enlarged strip `Aᵛ Aᵛ A → Y Aᵛ Aᵛ A Yᵛ` by the
mate law and an enlarged leaf `Aᵛ Z A → Z`. With the joined ends of the tables read together
(`routeOwner_tabJoined`) and the oracle values typed (`turnVals_routeOwner`), every owner node of the decorated replay
of the route is in order for the typing at the twists of the frames (`elimInv_routeOwners`, the premise `hown` of
`portsTypedL_routeNodes`): its members are the values of the target ends of their runs (`routeOwner_members`), its
read runs are typed (`routeOwner_readRuns`) and its entering runs anchoring leaving runs with a frame have the smaller
rank (`routeOwner_ranks`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted
  FieldReaderCycle SymPlGH.NativeOwner
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

/-- **The tables of list `1` of an owner of the route are untwisted** (Section 13, Theorem 14.1 and
Lemmas 14.24 and 14.37), the premise `htabU` of `elimInv_routeOwner`, when the currents and the
rails do not move the lifts: the words
of a table have one permutation. -/
theorem routeOwner_tablesUntwisted {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
    (typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X))
    {RT : RecordDatum (routeLetters X).K} {H : Type} [Group H] (TL : LiftedLetters RT (routeRd X).letters H)
    (hmate : ∀ x : Letter, TL.σ ((routeEx X).letterOf (dualLetter x)) = (TL.σ ((routeEx X).letterOf x))⁻¹)
    (hcur : ∀ M, (routeTyping X).cur M → TL.σ ((routeEx X).letterOf (M, false)) = 1)
    (hstrand : ∀ s b, TL.σ ((routeEx X).letterOf ((routeTable X (routeTyping X)).L.strand s, b)) = 1)
    {v : MacroVertex} (hv : v ∈ (respellState p).1.2.2) {r : Recipe} (hr : v.1 = .inr r) :
    ∀ c ∈ recipeTriples r, (routeTableSide X).NT.listOne c.1 = true →
      wordPerm TL.σ (((routeDecoWords X p).word ((routeDeco X p).raOf (respellState p) c.2.2)).map
        (routeEx X).letterOf) =
      wordPerm TL.σ (((routeDecoWords X p).word ((routeDeco X p).raOf (respellState p) c.2.1)).map
        (routeEx X).letterOf) := by
  intro c hc hl
  obtain ⟨hs, ht⟩ := recipeTriples_addresses r c hc
  rw [routeDeco_word X hv hr hs, routeDeco_word X hv hr ht]
  have typed' := MacroState.routeTyped_respell (routeTable X (routeTyping X)) (routeTyping X) hT.wellFormed typed
  have hnd := routeCoreNodup X (routeTyping X)
  have hL : c.1 ∈ routeCoreListOne (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).transportLabel
      (routeTable X (routeTyping X)).islandLabel := of_decide_eq_true hl
  have hone : ∀ w : Word, (∀ a ∈ w, TL.σ ((routeEx X).letterOf a) = 1) →
      wordPerm TL.σ (w.map (routeEx X).letterOf) = 1 := by
    intro w hw
    induction w with
    | nil => rfl
    | cons a w ih =>
        simp only [List.map_cons, wordPerm_cons]
        rw [ih (fun b hb => hw b (List.mem_cons_of_mem _ hb)), hw a List.mem_cons_self, one_mul]
  rcases listOne_owner_cases (routeTable X (routeTyping X))
      (routeTypes (routeTable X (routeTyping X)) (routeKeyData X (routeTyping X)).couponType
        (routeKeyData X (routeTyping X)).extraTypes) typed'.2.2.2 (fun _ _ _ h => h) hnd hv hr hc hL with
    htl | ⟨-, h1, s', hs'⟩ | ⟨k, hk, hks⟩
  · -- a transport between currents
    obtain ⟨Xw, M, -, hM, h1, h2⟩ := (typed'.2.2.2 v hv r hr c hc).1 htl
    have hcurT : ∀ Y : Word, (routeTyping X).cur (trW (routeTyping X).tr Y M) := by
      intro Y
      induction Y with
      | nil => exact hM
      | cons x Y ih => exact (routeTyping X).cur_closed _ ih x
    rw [h1, h2]
    simp only [List.map_append, List.map_cons, List.map_nil, wordPerm_append, wordPerm_cons, wordPerm_nil,
      hcur M hM, hcur _ (hcurT Xw), one_mul, mul_one]
  · -- COPY on one strand
    rw [h1, hone _ fun a ha => ?_]
    · rfl
    · obtain ⟨-, ha1⟩ := hs' a ha
      rw [show a = ((routeTable X (routeTyping X)).L.strand s', a.2) from Prod.ext ha1 rfl]
      exact hstrand s' a.2
  · cases k with
    | cl s' ch =>
        obtain ⟨⟨N, hN⟩, hty⟩ := hks
        simp only [Prod.mk.injEq, IslandShape.source, IslandShape.target] at hN
        have hch := mem_charts_of_cl (routeCoreOf_mem hk).2
        have key := (mem_keys_occ (routeKeyData X (routeTyping X))).mpr
          ⟨Or.inr (routeClosureExtra X (routeTyping X) s' ch hch), hty⟩
        obtain ⟨M, hu, -⟩ := routeClosure_key X (routeTyping X) key hN.2
        rw [hu, hN.2]
        have hb : (routeTyping X).cur ((routeLetters X).bankN s' M) :=
          (routeLetters X).mem_bankLetterList.mpr ⟨s', M, rfl⟩
        have h := hmate ((routeLetters X).bankN s' M, false)
        simp only [dualLetter, Bool.not_false] at h
        simp [h, hcur _ hb, hstrand]
    | cu s' =>
        simp only [coreShapeAt, Prod.mk.injEq] at hks
        rw [hks.1, hks.2]
        simp [IslandShape.source, IslandShape.target, enlargedLegWord, hstrand]
    | dp s' =>
        simp only [coreShapeAt, Prod.mk.injEq] at hks
        rw [hks.1, hks.2]
        simp [IslandShape.source, IslandShape.target, enlargedLegWord, hstrand]
    | sl s' =>
        obtain ⟨Y, -, hY⟩ := hks
        simp only [Prod.mk.injEq] at hY
        rw [hY.1, hY.2]
        simp [IslandShape.source, IslandShape.target, enlargedLegWord, hstrand, wordPerm_append,
          wordPerm_dualWord hmate]
    | dl s' =>
        obtain ⟨Z, -, hZ⟩ := hks
        simp only [Prod.mk.injEq] at hZ
        rw [hZ.1, hZ.2]
        simp [IslandShape.source, IslandShape.target, hstrand, wordPerm_append]

open Classical in
/-- **The read runs of an owner of the route are typed** (Section 14), the premise `hread` of `elimInv_routeOwner`: an
entering run of the owner node without a frame is a run of the typing flags, a read run whose letter carries a label
no node starts, with the unit as member; it is read by the reader of its start, one of the reads of the typing starts
of the node. -/
theorem routeOwner_readRuns {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length)
    (typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X))
    (hlabels : OwnerLabels (routeTableSide X).NT.listOne (CutGraph.routeTsrc X) p)
    (hLC : LabelComponents (routeTable X (routeTyping X)) (routeTableSide X).NT.listOne (CutGraph.routeTsrc X) p)
    (hpos : ∀ a, 0 < (routeRd X).readerCount a)
    {RT : RecordDatum (routeLetters X).K} {H : Type} [Group H] (TL : LiftedLetters RT (routeRd X).letters H)
    (st : ℕ × ℕ → H × Fin (routeRd X).letters) (tw : ℕ → H)
    (hmate : ∀ x : Letter, TL.σ ((routeEx X).letterOf (dualLetter x)) = (TL.σ ((routeEx X).letterOf x))⁻¹)
    (hdual : ∀ x : Letter,
      RT.letterSort (TL.lo (TL.σ ((routeEx X).letterOf x)) ((routeEx X).letterOf (dualLetter x))) =
        RT.letterSort (TL.lo 1 ((routeEx X).letterOf x)))
    {v : MacroVertex} (hv : v ∈ (respellState p).1.2.2) {r : Recipe} (hr : v.1 = .inr r) :
    ∀ (ρ : H) (leaf fr : ℕ → H),
    LeafAt TL (routeEx X) (routeDecoWords X p) (routeOwnerExpr X p v r) ρ leaf →
    ReadsAt TL (routeEx X) (routeDecoWords X p) st (routeDecoNodeMarks X p (respellState p) v)
      (routeOwnerExpr X p v r) ρ →
    ∀ k i, RunIdx v.2 (routeOwnerNode X hpos p v r) k i →
      RunEnt ((routeDeco X p).entOf (respellState p)) v.2 k i → ¬ RunFrame (routeOwnerNode X hpos p v r) k i →
      StRun TL (routeEx X) (routeDecoWords X p) st tw (routeDecoProg X p)
        (fun e => segPairs ((routeDeco X p).segsAt (respellState p) ((routeDeco X p).addrOf (respellState p) e)))
        ((routeDeco X p).addrOf (respellState p)) v.2 (routeOwnerNode X hpos p v r) ρ leaf fr k i := by
  intro ρ leaf fr _ hrd k i hidx hent hnf
  have hB := CutGraph.baseFacts_route X hT hprobes typed hlabels hLC
  have hL := routeDeco_laws X hT hprobes typed hlabels hLC
  obtain ⟨hk, hi'⟩ := hidx
  have hF := forall₂_enterFrames (portSegsAt ((routeDeco X p).segsAt (respellState p))
    ((routeDeco X p).addrOf (respellState p))) (routeDecoFlags X p (respellState p)) 0 v.2 _
    (forall₂_runsDeco ((routeDeco X p).segsAt (respellState p)) ((routeDeco X p).addrOf (respellState p))
      ((routeDeco X p).memOf (respellState p) v) v.2)
  have hN : (routeOwnerNode X hpos p v r).2.1 = enterFrames (portSegsAt ((routeDeco X p).segsAt (respellState p))
      ((routeDeco X p).addrOf (respellState p))) (routeDecoFlags X p (respellState p)) 0 v.2
      (runsDeco ((routeDeco X p).segsAt (respellState p)) ((routeDeco X p).addrOf (respellState p))
        ((routeDeco X p).memOf (respellState p) v) v.2) := rfl
  have hlenk : ((routeOwnerNode X hpos p v r).2.1.getD k []).length =
      (portSegsAt ((routeDeco X p).segsAt (respellState p))
        ((routeDeco X p).addrOf (respellState p)) v.2[k]).length := by
    rw [hN, List.getD_eq_getElem _ _ (by rw [← hF.length_eq]; exact hk)]
    exact (List.forall₂_iff_get.mp hF).2 k hk (by rw [← hF.length_eq]; exact hk)
  have hi : i < (portSegsAt ((routeDeco X p).segsAt (respellState p))
      ((routeDeco X p).addrOf (respellState p)) v.2[k]).length := hlenk ▸ hi'
  have hq : v.2[k]? = some v.2[k] := List.getElem?_eq_getElem hk
  have hs : (portSegsAt ((routeDeco X p).segsAt (respellState p)) ((routeDeco X p).addrOf (respellState p))
      v.2[k])[i]? = some (portSegsAt ((routeDeco X p).segsAt (respellState p))
        ((routeDeco X p).addrOf (respellState p)) v.2[k])[i] := List.getElem?_eq_getElem hi
  have hmem := enterFrames_getD (portSegsAt ((routeDeco X p).segsAt (respellState p))
    ((routeDeco X p).addrOf (respellState p))) (routeDecoFlags X p (respellState p)) 0 v.2
    (runsDeco ((routeDeco X p).segsAt (respellState p)) ((routeDeco X p).addrOf (respellState p))
      ((routeDeco X p).memOf (respellState p) v) v.2) k _ i _
    (forall₂_runsDeco ((routeDeco X p).segsAt (respellState p)) ((routeDeco X p).addrOf (respellState p))
      ((routeDeco X p).memOf (respellState p) v) v.2) hq hs
  -- the run enters
  have hdir : (portSegsAt ((routeDeco X p).segsAt (respellState p)) ((routeDeco X p).addrOf (respellState p))
      v.2[k])[i].2.2.1 = false := by
    have e := hent
    unfold RunEnt ReplayDeco.entOf at e
    rw [List.getD_eq_getElem _ _ hk, List.getD_eq_getElem _ _ (by simpa using hi)] at e
    simpa using e
  -- the run is a run of the typing flags
  have hflag : (routeDecoFlags X p (respellState p) v.2[k]).getD i false = true := by
    by_contra hf
    simp only [Bool.not_eq_true] at hf
    apply hnf
    show (frameOf (((routeOwnerNode X hpos p v r).2.1.getD k []).getD i .one)).isSome = true
    rw [hN, hmem, hdir, hf]
    simp [frameOf]
  have hone : (((routeOwnerNode X hpos p v r).2.1).getD k []).getD i .one = .one := by
    rw [hN, hmem, hdir, hflag]
    simp
  obtain ⟨-, hnot⟩ := typingFlags_getD (routeTableSide X).NT (routeDeco X p) (respellState p) v.2[k] i hflag
  have hnd : v.2.Nodup := List.nodup_flatMap.mp hB.ports |>.1 v hv
  have hstarts : ∀ s ∈ labelStarts (respellState p), (routeDeco X p).addrOf (respellState p) s.1 <
      ((routeDeco X p).progOf (respellState p)).length :=
    fun s _ => wrapperAddr_lt_derivedProg (fun _ => routeRecipeDatum X p) (respellState p) s.1
  have hnv : (varLifts TL (routeEx X) (routeDecoWords X p)
      (recipeC (routeTableSide X).NT (routeDecoWords X p) ((routeDeco X p).raOf (respellState p))
        ((routeDeco X p).cutsAt (respellState p)) r) ρ).length =
      nodeReadsBaseF (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X p).progOf
        (routeDeco X p).addrOf (routeDeco X p).raOf (routeDeco X p).cutsAt (respellState p) v := by
    rw [length_varLifts, length_liftVarKinds]
    simp only [nodeReadsBaseF, hr]
    rfl
  refine stRun_readRun TL (routeEx X) (routeDecoWords X p) st tw (routeDecoProg X p)
    ((routeDeco X p).progOf (respellState p)).length ((routeDeco X p).addrOf (respellState p))
    ((routeDeco X p).segsAt (respellState p)) hmate hdual hL.plain
    (portWordAt_empty (routeDeco X p).progOf (routeDeco X p).addrOf (respellState p) hstarts)
    (readLetterOf (routeEx X) (routeDeco X p).progOf (routeDeco X p).addrOf (respellState p))
    (readEnd (routeDecoProg X p)) (startPieces (routeDeco X p).progOf (routeDeco X p).addrOf (respellState p)) v.2 hnd
    ((routeDeco X p).entOf (respellState p)) (routeDecoFlags X p (respellState p))
    (fun q hq j hj he hrf => hL.readRuns v hv q hq j hj he
      (typingFlags_getD (routeTableSide X).NT (routeDeco X p) (respellState p) q j hrf).1)
    (fun s hs _ => routeDeco_readCuts X hT hprobes s hs) (fun q _ => routeDeco_segLetters X p q) _ _ _ _
    (routeDecoNodeMarks X p (respellState p) v) ρ
    (fun lab => !decide ((routeDeco X p).NodeStarted (routeTableSide X).NT (respellState p) lab))
    (fun m hm hqm => ?_) hrd hk hi ?_ hflag ?_ hone leaf fr
  · -- the reads of the labels no node starts are typing starts
    rw [hnv] at hm
    show m ∈ (typingMarks _ _ _).1
    rw [mem_typingMarks]
    refine ⟨?_, Or.inr hqm⟩
    rw [nodeMarksOfF_split]
    exact List.mem_append_right _ hm
  · rw [← List.getD_eq_getElem v.2 (0, false) hk]
    exact hent
  · intro t ht
    have h := hnot t
    rw [List.getD_eq_getElem _ _
      (show i < ((routeDeco X p).portSegs (respellState p) v.2[k]).length from hi)] at h
    simpa using h ht

/-- **The entering run anchoring a leaving run of an owner of the route has the smaller rank** (Section 12),
the premise `hrank` of `elimInv_routeOwner`: an entering run with a frame is no reset read, its typing flag being its
reset flag, so the member of the leaving run reads its frame (`CutGraph.rank_lt_of_anchor_terminal`). -/
theorem routeOwner_ranks {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length)
    (typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X))
    (hlabels : OwnerLabels (routeTableSide X).NT.listOne (CutGraph.routeTsrc X) p)
    (hLC : LabelComponents (routeTable X (routeTyping X)) (routeTableSide X).NT.listOne (CutGraph.routeTsrc X) p)
    (hshp : routeShapes X p) (hpos : ∀ a, 0 < (routeRd X).readerCount a)
    {v : MacroVertex} (hv : v ∈ (respellState p).1.2.2) {r : Recipe} (hr : v.1 = .inr r) :
    ∀ k i k' i' (hk : k < v.2.length),
      i < (portSegsAt ((routeDeco X p).segsAt (respellState p)) ((routeDeco X p).addrOf (respellState p))
        v.2[k]).length → ∀ (hk' : k' < v.2.length),
      i' < (portSegsAt ((routeDeco X p).segsAt (respellState p)) ((routeDeco X p).addrOf (respellState p))
        v.2[k']).length →
      ¬ RunEnt ((routeDeco X p).entOf (respellState p)) v.2 k i →
      RunEnt ((routeDeco X p).entOf (respellState p)) v.2 k' i' → RunFrame (routeOwnerNode X hpos p v r) k' i' →
      ownerAnchor (respellState p).1.1 (routeTableSide X).NT.listOne (CutGraph.routeTsrc X) (routeRail X)
          (ownerLab (routeTableSide X).NT.listOne (CutGraph.routeTsrc X) (respellState p) v) r
          (runEnd ((routeDeco X p).addrOf (respellState p)) ((routeDeco X p).segsAt (respellState p))
            (respellState p).1.1 r v.2 k i) =
        runEnd ((routeDeco X p).addrOf (respellState p)) ((routeDeco X p).segsAt (respellState p))
          (respellState p).1.1 r v.2 k' i' →
      runRank ((routeDeco X p).rrOf (respellState p)) v.2 k' i' <
        runRank ((routeDeco X p).rrOf (respellState p)) v.2 k i := by
  intro k i k' i' hk hi hk' hi' hnent hent' hfr ha
  have hB := CutGraph.baseFacts_route X hT hprobes typed hlabels hLC
  have hL := routeDeco_laws X hT hprobes typed hlabels hLC
  have hsegE : ∀ m j (hm : m < v.2.length), (hj : j < (portSegsAt ((routeDeco X p).segsAt (respellState p))
      ((routeDeco X p).addrOf (respellState p)) v.2[m]).length) →
      (RunEnt ((routeDeco X p).entOf (respellState p)) v.2 m j ↔
        (portSegsAt ((routeDeco X p).segsAt (respellState p)) ((routeDeco X p).addrOf (respellState p))
          v.2[m])[j].2.2.1 = false) := by
    intro m j hm hj
    unfold RunEnt ReplayDeco.entOf
    rw [List.getD_eq_getElem _ _ hm, List.getD_eq_getElem _ _ (by simpa using hj)]
    simp
  have hlv : (portSegsAt ((routeDeco X p).segsAt (respellState p)) ((routeDeco X p).addrOf (respellState p))
      v.2[k])[i].2.2.1 = true := by
    have h := (not_congr (hsegE k i hk hi)).mp hnent
    simpa using h
  have hen := (hsegE k' i' hk' hi').mp hent'
  -- the entering run with a frame is no run of the typing flags
  have hq' : v.2[k']? = some v.2[k'] := List.getElem?_eq_getElem hk'
  have hs' : (portSegsAt ((routeDeco X p).segsAt (respellState p)) ((routeDeco X p).addrOf (respellState p))
      v.2[k'])[i']? = some (portSegsAt ((routeDeco X p).segsAt (respellState p))
        ((routeDeco X p).addrOf (respellState p)) v.2[k'])[i'] := List.getElem?_eq_getElem hi'
  have hmem := enterFrames_getD (portSegsAt ((routeDeco X p).segsAt (respellState p))
    ((routeDeco X p).addrOf (respellState p))) (routeDecoFlags X p (respellState p)) 0 v.2
    (runsDeco ((routeDeco X p).segsAt (respellState p)) ((routeDeco X p).addrOf (respellState p))
      ((routeDeco X p).memOf (respellState p) v) v.2) k' _ i' _
    (forall₂_runsDeco ((routeDeco X p).segsAt (respellState p)) ((routeDeco X p).addrOf (respellState p))
      ((routeDeco X p).memOf (respellState p) v) v.2) hq' hs'
  have hN : (routeOwnerNode X hpos p v r).2.1 = enterFrames (portSegsAt ((routeDeco X p).segsAt (respellState p))
      ((routeDeco X p).addrOf (respellState p))) (routeDecoFlags X p (respellState p)) 0 v.2
      (runsDeco ((routeDeco X p).segsAt (respellState p)) ((routeDeco X p).addrOf (respellState p))
        ((routeDeco X p).memOf (respellState p) v) v.2) := rfl
  have htf : (routeDecoFlags X p (respellState p) v.2[k']).getD i' false = false := by
    cases h : (routeDecoFlags X p (respellState p) v.2[k']).getD i' false
    · rfl
    · exfalso
      have e : (frameOf (((routeOwnerNode X hpos p v r).2.1.getD k' []).getD i' .one)).isSome = true := hfr
      rw [hN, hmem, hen, h] at e
      simp [frameOf] at e
  have hrs : ((routeDeco X p).resetFlags (routeTableSide X).NT (respellState p) v.2[k']).getD i' false = false := by
    rw [← routeOwner_typingFlags_reset X hT hprobes typed hlabels hLC hshp hv hr v.2[k'] (List.getElem_mem hk') i'
      hi' (by rw [ReplayDeco.entOf, List.getD_eq_getElem _ _ (by simpa using hi')]; simp [hen])]
    exact htf
  have h := CutGraph.rank_lt_of_anchor_terminal hB.segs hB.coupons hB.ports hL.passage hv hr hk hi hk' hi' hlv hen
    hrs ha
  unfold runRank
  rw [List.getD_eq_getElem _ _ hk, List.getD_eq_getElem _ _ hk']
  exact h

open SymPlGH.Record.Direct.CutGraph in
/-- **The members of an owner of the route are the values of the target ends of their runs** (Section 12),
the premise `hmem` of `elimInv_routeOwner`: the runs of the typing flags of the owner are its reset runs, and at the
reset flags the member threaded to every run is the value of the target end of its port position
(`CutGraph.member_owner_terminalG`). -/
theorem routeOwner_members {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length)
    (typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X))
    (hlabels : OwnerLabels (routeTableSide X).NT.listOne (CutGraph.routeTsrc X) p)
    (hLC : LabelComponents (routeTable X (routeTyping X)) (routeTableSide X).NT.listOne (CutGraph.routeTsrc X) p)
    (hshp : routeShapes X p) {H : Type} [Group H]
    {v : MacroVertex} (hv : v ∈ (respellState p).1.2.2) {r : Recipe} (hr : v.1 = .inr r) :
    ∀ k i (hk : k < v.2.length),
      i < (portSegsAt ((routeDeco X p).segsAt (respellState p)) ((routeDeco X p).addrOf (respellState p))
        v.2[k]).length → ∀ leaf fr : ℕ → H,
      (((nodePortsDeco (routeDeco X p).addrOf (routeDeco X p).segsAt (routeDeco X p).memOf (routeDecoFlags X p)
        (respellState p) v).getD k []).getD i .one).eval leaf fr =
        (routeOwnerVal X p v r (runEnd ((routeDeco X p).addrOf (respellState p))
          ((routeDeco X p).segsAt (respellState p)) (respellState p).1.1 r v.2 k i)).eval leaf fr := by
  intro k i hk hi leaf fr
  have hB := CutGraph.baseFacts_route X hT hprobes typed hlabels hLC
  have hq : v.2[k]? = some v.2[k] := List.getElem?_eq_getElem hk
  have hs : (portSegsAt ((routeDeco X p).segsAt (respellState p)) ((routeDeco X p).addrOf (respellState p))
      v.2[k])[i]? = some (portSegsAt ((routeDeco X p).segsAt (respellState p)) ((routeDeco X p).addrOf (respellState p))
        v.2[k])[i] :=
    List.getElem?_eq_getElem hi
  -- the members at the typing flags are those at the reset flags
  have hflags : ((nodePortsDeco (routeDeco X p).addrOf (routeDeco X p).segsAt (routeDeco X p).memOf
      (routeDecoFlags X p) (respellState p) v).getD k []).getD i .one =
      ((nodePortsDeco (routeDeco X p).addrOf (routeDeco X p).segsAt (routeDeco X p).memOf
        ((routeDeco X p).resetFlags (routeTableSide X).NT) (respellState p) v).getD k []).getD i .one := by
    unfold nodePortsDeco
    have hR := forall₂_runsDeco ((routeDeco X p).segsAt (respellState p)) ((routeDeco X p).addrOf (respellState p))
      ((routeDeco X p).memOf (respellState p) v) v.2
    rw [enterFrames_getD _ _ 0 v.2 _ k _ i _ hR hq hs, enterFrames_getD _ _ 0 v.2 _ k _ i _ hR hq hs]
    cases hd : (portSegsAt ((routeDeco X p).segsAt (respellState p)) ((routeDeco X p).addrOf (respellState p))
      v.2[k])[i].2.2.1
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [routeOwner_typingFlags_reset X hT hprobes typed hlabels hLC hshp hv hr v.2[k] (List.getElem_mem hk) i hi
        (by rw [ReplayDeco.entOf, List.getD_eq_getElem _ _ (by simpa using hi)]; simp [hd])]
    · rfl
  rw [hflags]
  -- the vertex of the owner
  obtain ⟨n, hn, hvn⟩ := List.getElem_of_mem hv
  have hvert : vertexAt (respellState p) n = v := (vertexAt_eq (respellState p) hn).trans hvn
  have hkn : k < (vertexAt (respellState p) n).2.length := by rw [hvert]; exact hk
  have hport : portOf (respellState p) n k = v.2[k] := by
    rw [portOf_eq (respellState p) hkn]
    simp only [hvert]
  have hrib := CutGraph.port_mem_ribbons hB.segs hn hkn
  have hlenP : ((routeDeco X p).portSegs (respellState p) (portOf (respellState p) n k)).length =
      portLen (respellState p) (portOf (respellState p) n k) :=
    CutGraph.length_portSegs_terminal' hB.segs hrib
  have hoff : portOffset (respellState p) n k =
      ((v.2.take k).map fun a => ((routeDeco X p).portSegs (respellState p) a).length).sum := by
    have h := CutGraph.sum_portSegs_terminal (rail := routeRail X) (NT := (routeTableSide X).NT) hB.segs hn k
    rw [hvert] at h
    exact h.symm
  have hlenT : (Expr.tgtEnds (respellState p).1.1 r).length =
      (v.2.flatMap ((routeDeco X p).portSegs (respellState p))).length :=
    CutGraph.length_tgtEnds_terminal (rail := routeRail X) hB.segs (routeEx X) _ hB.coupons hv hr
  have hKlt : ((v.2.take k).map fun a => ((routeDeco X p).portSegs (respellState p) a).length).sum + i <
      (Expr.tgtEnds (respellState p).1.1 r).length := by
    rw [hlenT]
    have hsplit : v.2.flatMap ((routeDeco X p).portSegs (respellState p)) =
        (v.2.take k).flatMap ((routeDeco X p).portSegs (respellState p)) ++
          ((routeDeco X p).portSegs (respellState p) v.2[k] ++
            (v.2.drop (k + 1)).flatMap ((routeDeco X p).portSegs (respellState p))) := by
      conv_lhs => rw [← List.take_append_drop k v.2, List.drop_eq_getElem_cons hk, List.flatMap_append,
        List.flatMap_cons]
    rw [hsplit]
    simp only [List.length_append, List.length_flatMap]
    have : i < ((routeDeco X p).portSegs (respellState p) v.2[k]).length := hi
    omega
  have h := CutGraph.member_owner_terminalG (rail := routeRail X) hB.segs (routeEx X) _ hB.coupons hB.once hB.ports hn
    (r := r) (by rw [hvert]; exact hr) hkn (j := i) (by rw [← hlenP, hport]; exact hi) (by rw [hoff]; exact hKlt)
    H leaf fr
  simp only [hvert, hoff] at h
  refine h.trans ?_
  have he : (Expr.tgtEnds (respellState p).1.1 r)[((v.2.take k).map fun a =>
      ((routeDeco X p).portSegs (respellState p) a).length).sum + i] =
      runEnd ((routeDeco X p).addrOf (respellState p)) ((routeDeco X p).segsAt (respellState p))
        (respellState p).1.1 r v.2 k i := by
    unfold runEnd
    rw [List.getD_eq_getElem _ _ (by simpa [List.length_flatMap] using hKlt)]
    simp [List.length_flatMap]
  rw [he]
  rfl

/-- **Every owner node of the route is in order for the typing at the twists of the frames** (Lemma 12.1 and Sections
13 and 14), the premise `hown` of `portsTypedL_routeNodes`, at lifted letters whose dual letters permute by the
inverse and keep their sorts and on which the rails and the currents do not move the lifts, when the cups of the
owners close words off the rails: the members of every owner are the values of the target ends of their runs
(`routeOwner_members`), its read runs are typed (`routeOwner_readRuns`) and its entering runs anchoring leaving runs
with a frame have the smaller rank (`routeOwner_ranks`). -/
theorem elimInv_routeOwners {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length)
    (typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X))
    (hlabels : OwnerLabels (routeTableSide X).NT.listOne (CutGraph.routeTsrc X) p)
    (hLC : LabelComponents (routeTable X (routeTyping X)) (routeTableSide X).NT.listOne (CutGraph.routeTsrc X) p)
    (hshp : routeShapes X p) (hcups : CupsOffAt (routeRail X) p) (hpos : ∀ a, 0 < (routeRd X).readerCount a)
    {RT : RecordDatum (routeLetters X).K} {H : Type} [Group H] (TL : LiftedLetters RT (routeRd X).letters H)
    (st : ℕ × ℕ → H × Fin (routeRd X).letters) (tw : ℕ → H)
    (hmate : ∀ x : Letter, TL.σ ((routeEx X).letterOf (dualLetter x)) = (TL.σ ((routeEx X).letterOf x))⁻¹)
    (hdual : ∀ x : Letter,
      RT.letterSort (TL.lo (TL.σ ((routeEx X).letterOf x)) ((routeEx X).letterOf (dualLetter x))) =
        RT.letterSort (TL.lo 1 ((routeEx X).letterOf x)))
    (hσ : ∀ j : Fin (routeRd X).letters, RouteCoupons.IsRail (κ := routeKeyData X (routeTyping X)) j → TL.σ j = 1)
    (hstrand : ∀ s b, TL.σ ((routeEx X).letterOf ((routeTable X (routeTyping X)).L.strand s, b)) = 1)
    (hcur : ∀ M, (routeTyping X).cur M → TL.σ ((routeEx X).letterOf (M, false)) = 1)
    :
    ∀ v ∈ (respellState p).1.2.2, ∀ r, v.1 = .inr r → ∀ b,
      ElimInv TL (routeEx X) (routeDecoWords X p) (routeTurnCoords X p) st tw (routeDecoProg X p)
        ((routeDeco X p).segsOf (respellState p)) ((routeDeco X p).addrOf (respellState p))
        ((routeDeco X p).entOf (respellState p)) ((routeDeco X p).rrOf (respellState p))
        (v.2, (substW (AccTerm.shiftFrame b) (routeDecoNodeW X hpos p v),
          routeDecoNodeMarks X p (respellState p) v)) := by
  intro v hv r hr b
  exact elimInv_routeOwner X hT hprobes typed hlabels hLC hshp hpos TL st tw hmate hdual hv hr
    (routeOwner_tabJoined X hT hprobes typed hlabels hLC hshp TL hmate hcur hstrand hv hr)
    (routeOwner_tablesUntwisted X hT typed TL hmate hcur hstrand hv hr)
    (routeOwner_members X hT hprobes typed hlabels hLC hshp hv hr)
    (routeOwner_readRuns X hT hprobes typed hlabels hLC hpos TL st tw hmate hdual hv hr)
    (routeOwner_ranks X hT hprobes typed hlabels hLC hshp hpos hv hr)
    (fun ρ leaf fr _ => turnVals_routeOwner X hT hprobes typed hlabels hLC hshp hcups hpos TL st tw hmate hσ hstrand
      hv hr ρ leaf fr) b

end Route

end SymPlGH.Record.Direct
