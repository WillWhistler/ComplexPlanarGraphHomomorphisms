module

public import SymPlGH.Even.Direct.Elim.ElimOwnerState
public import SymPlGH.Even.Direct.Elim.ElimShiftFrames
public import SymPlGH.Even.Direct.StripPositions
public import SymPlGH.Even.Direct.NodeTurnsData

/-!
# An owner node in order for the typing at the twists of the frames

Lemmas 14.34, 14.35 and 14.37, at the typed datum (Lemmas 13.25 and 14.37).

An owner node is its compiled recipe with the reads of its strand starts, the members of its runs, the oracle values of
its recipe and its carried positions, its frames placed after those of the nodes before it (`substW_nodeW_owner`). It
is typed (`typedSt_owner`, kept by the shift `typedSt_shiftFramesNode`); its top label is its twist, its letters
composing and its leaves untwisted, its input empty; its output is the word of its row; its oracle values sit at
distinct word nodes (`passTurns_keys`, `passTurns_nodup`); it has one member per segment of every port; and its values
reference segments of one letter (`oneLetterRefs_passTurns`, at the route `oneLetterRefs_routeTabVOf`). So it is in
order for the typing (`stOK_owner`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Record.EvenProg
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

section Refs

variable {L : ExactFieldPresentation} {R₀ : RecordDatum L} (P : DecoProgram)

/-- A selection of the decorated words of segments of one letter references one letter at a time. -/
theorem oneLetterRefs_segSel {G : Type} :
    ∀ (l : List (ℕ × Bool × Bool × ℕ)) (ms : List G), (∀ s ∈ l, P.len s.1 ≤ 1) →
      OneLetterRefs (R₀ := R₀) P (segSel l ms)
  | [], _, _ => by simp [segSel, catSels, OneLetterRefs]
  | _ :: _, [], _ => by simp [segSel, catSels, OneLetterRefs]
  | s :: l, m :: ms, h => by
      have ih := oneLetterRefs_segSel l ms fun s' hs' => h s' (List.mem_cons_of_mem _ hs')
      simp only [segSel, List.zipWith_cons_cons, catSels] at ih ⊢
      exact ⟨by simpa [OneLetterRefs] using h s List.mem_cons_self, ih⟩

/-- The segments of a dual word are those of the word. -/
theorem fst_mem_dualSegs {l : List (ℕ × Bool × Bool × ℕ)} {s : ℕ × Bool × Bool × ℕ} (h : s ∈ dualSegs l) :
    ∃ s' ∈ l, s'.1 = s.1 := by
  simp only [dualSegs, List.mem_reverse, List.mem_map] at h
  obtain ⟨s', hs', rfl⟩ := h
  exact ⟨s', hs', rfl⟩

variable {n : ℕ} {S : CouponSignature n} (NT : NodeTables S) (ws : WordProgram) (ra : ℕ → ℕ)
  (cutsAt : ℕ → List (ℕ × ℕ × ℕ × ℕ)) (segs : ℕ → List (ℕ × Bool × Bool × ℕ)) (cw cv : ℕ → List AccTerm)
  (tabV : ℕ → ℕ → ℕ → List AccTerm → List AccTerm → Option (DecoSel R₀ AccTerm)) (rail : Letter → Bool)

/-- **The oracle values of a recipe reference segments of one letter** when the segments of its words have one letter
and so do the references of its table values. -/
theorem oneLetterRefs_passTurns : ∀ (r : Recipe) (offW offV : ℕ) (ms : List AccTerm),
    (∀ a ∈ r.addresses, ∀ s ∈ segs (ra a), P.len s.1 ≤ 1) →
    (∀ c ∈ recipeTriples r, NT.listOne c.1 = true → ∀ msIn msOut V,
      tabV c.1 (ra c.2.1) (ra c.2.2) msIn msOut = some V → OneLetterRefs P V) →
    ∀ t ∈ passTurns NT ws ra cutsAt segs cw cv tabV rail r offW offV ms, OneLetterRefs P t.2
  | .coupon l s t, offW, offV, ms, _, htab, e, he => by
      cases hL : NT.listOne l
      · simp [passTurns, hL] at he
      · simp only [passTurns, hL, ite_true] at he
        cases hv : tabV l (ra s) (ra t) ms (cw (offW + inWords NT ws l (ra s) (ra t))) with
        | none => simp [hv] at he
        | some V =>
            simp only [hv, Option.map_some, Option.toList_some, List.mem_singleton] at he
            subst he
            exact htab (l, s, t) (by simp [recipeTriples]) hL _ _ V hv
  | .identity _, _, _, _, _, _, e, he => by simp [passTurns] at he
  | .cup w, offW, _, _, hone, _, e, he => by
      simp only [passTurns, List.mem_singleton] at he
      subst he
      refine oneLetterRefs_segSel P _ _ fun s hs => ?_
      have hw := hone w (by simp [Expr.addresses])
      rcases List.mem_append.mp hs with hs | hs
      · exact hw s hs
      · obtain ⟨s', hs', e⟩ := fst_mem_dualSegs hs
        rw [← e]
        exact hw s' hs'
  | .cap w, offW, _, ms, hone, _, e, he => by
      simp only [passTurns] at he
      split_ifs at he
      · simp at he
      · simp only [List.mem_singleton] at he
        subst he
        refine oneLetterRefs_segSel P _ _ fun s hs => ?_
        have hw := hone w (by simp [Expr.addresses])
        rcases List.mem_append.mp hs with hs | hs
        · obtain ⟨s', hs', e⟩ := fst_mem_dualSegs hs
          rw [← e]
          exact hw s' hs'
        · exact hw s hs
  | .comp f g, offW, offV, ms, hone, htab, e, he => by
      simp only [passTurns, List.mem_append] at he
      rcases he with he | he
      · exact oneLetterRefs_passTurns f _ _ _ (fun a ha => hone a (by simp [Expr.addresses, ha]))
          (fun c hc => htab c (by simp [recipeTriples, hc])) e he
      · exact oneLetterRefs_passTurns g _ _ _ (fun a ha => hone a (by simp [Expr.addresses, ha]))
          (fun c hc => htab c (by simp [recipeTriples, hc])) e he
  | .tensor f g, offW, offV, ms, hone, htab, e, he => by
      simp only [passTurns, List.mem_append] at he
      rcases he with he | he
      · exact oneLetterRefs_passTurns f _ _ _ (fun a ha => hone a (by simp [Expr.addresses, ha]))
          (fun c hc => htab c (by simp [recipeTriples, hc])) e he
      · exact oneLetterRefs_passTurns g _ _ _ (fun a ha => hone a (by simp [Expr.addresses, ha]))
          (fun c hc => htab c (by simp [recipeTriples, hc])) e he

/-- The segments of the slots of a leaf are segments of its target. -/
theorem fst_mem_leafSegs {l : List (ℕ × Bool × Bool × ℕ)} {s : ℕ × Bool × Bool × ℕ} (h : s ∈ leafSegs l) :
    ∃ s' ∈ l, s'.1 = s.1 := by
  simp only [leafSegs, List.mem_flatMap] at h
  obtain ⟨s', hs', h⟩ := h
  refine ⟨s', hs', ?_⟩
  simp only [List.mem_append, List.mem_singleton] at h
  rcases h with ((rfl | h) | h) | rfl
  · rfl
  · obtain ⟨_, h1, h2⟩ := fst_mem_dualSegs h
    rw [List.mem_singleton.mp h1] at h2
    exact h2
  · obtain ⟨_, h1, h2⟩ := fst_mem_dualSegs h
    rw [List.mem_singleton.mp h1] at h2
    exact h2
  · rfl

/-- **The oracle values of the tables of the route reference segments of one letter** when the segments of the target
word have one letter and the target of a transport is not empty. -/
theorem oneLetterRefs_routeTabVOf (hpos : ∀ a, 0 < R₀.readerCount a) (X : CompressedExpansion R₀.signature)
    (progOf : MacroState → DecoProgram) (addrOf : MacroState → ℕ → ℕ)
    (segsAt : MacroState → ℕ → List (ℕ × Bool × Bool × ℕ)) (transportLabel : ℕ) (coreOf : ℕ → Option CoreKind)
    (p : MacroState) (v : MacroVertex) (l a b : ℕ) (msIn msOut : List AccTerm) (V : DecoSel R₀ AccTerm)
    (hone : ∀ s ∈ segsAt p b, P.len s.1 ≤ 1) (hne : l = transportLabel → segsAt p b ≠ [])
    (h : routeTabVOf hpos X progOf addrOf segsAt transportLabel coreOf (stripLetterVal segsAt) p v l a b msIn msOut =
      some V) : OneLetterRefs P V := by
  unfold routeTabVOf at h
  split_ifs at h with htl
  · simp only [Option.some.injEq] at h
    subst h
    refine oneLetterRefs_segSel P _ _ fun s hs => ?_
    rw [List.mem_singleton] at hs
    subst hs
    cases hl : segsAt p b with
    | nil => exact absurd hl (hne htl)
    | cons x xs => exact hone x (by rw [hl]; exact List.mem_cons_self)
  · split at h
    · simp only [stripLetterVal, Option.some.injEq] at h
      subst h
      refine ⟨oneLetterRefs_segSel P _ _ fun s hs => hone s (List.mem_of_mem_take hs),
        oneLetterRefs_segSel P _ _ fun s hs => ?_⟩
      obtain ⟨s', hs', e⟩ := fst_mem_dualSegs hs
      rw [← e]
      exact hone s' (List.mem_of_mem_take hs')
    · simp only [Option.some.injEq] at h
      subst h
      refine oneLetterRefs_segSel P _ _ fun s hs => ?_
      obtain ⟨s', hs', e⟩ := fst_mem_leafSegs hs
      rw [← e]
      exact hone s' hs'
    · obtain ⟨e, -, rfl⟩ := Option.map_eq_some_iff.mp h
      trivial

end Refs


section Owner

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  {T : LiftedLetters RT R₀.letters H} {X : CompressedExpansion R₀.signature} {ws : WordProgram}
  {NT : NodeTables R₀.signature} {ra : ℕ → ℕ} {cutsAt : ℕ → List (ℕ × ℕ × ℕ × ℕ)}
  {st : ℕ × ℕ → H × Fin R₀.letters} {tw : ℕ → H} {P : DecoProgram}
  {segs : ℕ → List (ℕ × Bool × Bool × ℕ)} {addr : ℕ → ℕ} {segsAt : ℕ → List (ℕ × Bool × Bool × ℕ)}
  {ws0 : WordProgram} {listOne : ℕ → Bool} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ} {Cut : ℕ × ℕ → Prop}
  {rail : Letter → Bool}

/-- **An owner is in order for the typing** Lemmas 13.25, 14.34, 14.35 and 14.37, its frames placed
after `b`: typed (`typedSt_owner`), its top label its twist (its letters composing, its leaves untwisted, its input
empty), its output the word of its row, its oracle values at distinct word nodes, one member per segment, the read cups
and caps at its ports reading at the lifts before their letters (`hslots`), and its values referencing segments of one
letter (`htab`). -/
theorem stOK_owner (hmate : ∀ x, T.σ (X.letterOf (dualLetter x)) = (T.σ (X.letterOf x))⁻¹)
    (letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
    (letterCap : ∀ a : Letter, OExpr R₀.signature [X.letterOf (dualLetter a), X.letterOf a] [])
    (hcupX : ∀ w, X.cup w = some (readCup X.letterOf letterCup w))
    (hcapX : ∀ w, railWord rail w = false → X.cap w = some (readCap X.letterOf letterCap w))
    (hwc : ∀ w, readSlots (wordCap X.letterOf letterCap w) = [])
    {r : Recipe} {row : List (ℕ × Bool)}
    (hS : OwnerWalkShape T X ws NT ra cutsAt P segs addr segsAt ws0 listOne tsrc rail r row)
    (hsrc : Expr.srcPos ws0 r = [])
    (letter : ℕ × Bool → Fin R₀.letters) (endOf : ℕ → Bool) (e0 : ℕ) (he0 : portWordAt ws (e0, false) = [])
    (pieces : List (StrandStart × (ℕ × ℕ × ℕ)))
    (hpieces : ∀ s ∈ pieces, readPort endOf s ∈ row → ReadCut X ws addr letter endOf s)
    (cw cv : ℕ → List AccTerm)
    (tabV : ℕ → ℕ → ℕ → List AccTerm → List AccTerm → Option (DecoSel R₀ AccTerm))
    (mss : List (List AccTerm)) (carried : List (AccTerm × (ℕ × ℕ × Bool) × ℕ))
    (hlenM : List.Forall₂ (fun q m => m.length = (portSegsAt segsAt addr q).length) row mss)
    (ent : ℕ × Bool → List Bool) (rr : ℕ × Bool → ℕ → ℕ) (mk : StartMarks)
    (vT : (ℕ × ℕ) × Bool → AccTerm)
    (hvT : ∀ u x y, Expr.cutPartner ws0 listOne tsrc Cut r u x = some y → ∀ leaf fr : ℕ → H,
      (vT y).eval leaf fr = (if u then 1 else (joinFactor NT ws ra cutsAt segs ws0 listOne tsrc r 0 x).eval leaf fr) *
        (vT x).eval leaf fr)
    (hmem : ∀ k i (hk : k < row.length), i < (portSegsAt segsAt addr row[k]).length → ∀ leaf fr : ℕ → H,
      ((mss.getD k []).getD i .one).eval leaf fr = (vT (runEnd addr segsAt ws0 r row k i)).eval leaf fr)
    (hoffR : ∀ k i (hk : k < row.length), i < (portSegsAt segsAt addr row[k]).length →
      rail ((ws.word (ra (runEnd addr segsAt ws0 r row k i).1.1)).getD (runEnd addr segsAt ws0 r row k i).1.2
        (0, false)) = false)
    (anc : (ℕ × ℕ) × Bool → (ℕ × ℕ) × Bool) (Inner : (ℕ × ℕ) × Bool → Prop)
    (hanc : ∀ e, e.1 ∈ Expr.positions ws0 r → rail ((ws.word (ra e.1.1)).getD e.1.2 (0, false)) = false →
      Expr.CutFree ws0 listOne tsrc Cut r (anc e) ∧ Expr.CutLinked ws0 listOne tsrc Cut r (anc e) e ∧
        (anc e).1 ∈ Expr.positions ws0 r ∧
        ((∃ k i, ∃ hk : k < row.length, i < (portSegsAt segsAt addr row[k]).length ∧ RunEnt ent row k i ∧
          anc e = runEnd addr segsAt ws0 r row k i) ∨ Inner (anc e)))
    (hinner : ∀ (ρ : H) (leaf fr : ℕ → H),
      LeafAt T X ws (withReads letter endOf e0 addr row pieces (recipeC NT ws ra cutsAt r)) ρ leaf →
      ReadsAt T X ws st mk (withReads letter endOf e0 addr row pieces (recipeC NT ws ra cutsAt r)) ρ →
      ∀ a, Inner a → EndTyped T X ws NT ra cutsAt st tw P segs r ρ ((vT a).eval leaf fr) a)
    (hread : ∀ (ρ : H) (leaf fr : ℕ → H),
      LeafAt T X ws (withReads letter endOf e0 addr row pieces (recipeC NT ws ra cutsAt r)) ρ leaf →
      ReadsAt T X ws st mk (withReads letter endOf e0 addr row pieces (recipeC NT ws ra cutsAt r)) ρ →
      ∀ k i, RunIdx row (withReads letter endOf e0 addr row pieces (recipeC NT ws ra cutsAt r), mss,
          passTurns NT ws ra cutsAt segs cw cv tabV rail r 0 0 [], carried) k i → RunEnt ent row k i →
        ¬ RunFrame (withReads letter endOf e0 addr row pieces (recipeC NT ws ra cutsAt r), mss,
          passTurns NT ws ra cutsAt segs cw cv tabV rail r 0 0 [], carried) k i →
        StRun T X ws st tw P (fun e => segPairs (segsAt (addr e))) addr row
          (withReads letter endOf e0 addr row pieces (recipeC NT ws ra cutsAt r), mss,
            passTurns NT ws ra cutsAt segs cw cv tabV rail r 0 0 [], carried) ρ leaf fr k i)
    (hrank : ∀ k i k' i' (hk : k < row.length), i < (portSegsAt segsAt addr row[k]).length →
      ∀ (hk' : k' < row.length), i' < (portSegsAt segsAt addr row[k']).length → ¬ RunEnt ent row k i →
      RunEnt ent row k' i' → RunFrame (withReads letter endOf e0 addr row pieces (recipeC NT ws ra cutsAt r), mss,
        passTurns NT ws ra cutsAt segs cw cv tabV rail r 0 0 [], carried) k' i' →
      anc (runEnd addr segsAt ws0 r row k i) = runEnd addr segsAt ws0 r row k' i' →
      runRank rr row k' i' < runRank rr row k i)
    (hturns : ∀ (ρ : H) (leaf fr : ℕ → H),
      LeafAt T X ws (withReads letter endOf e0 addr row pieces (recipeC NT ws ra cutsAt r)) ρ leaf →
      TurnVals T X ws NT ra cutsAt segs cw cv tabV rail (turnCoords X letterCup ws) st tw P ws0
        (fun e => (vT e).eval leaf fr) leaf fr ρ r 0 0 [])
    (hslots : ∀ q ∈ row, SlotsAt T X ws (turnCoords X letterCup ws) (portAt addr q))
    (htab : ∀ t ∈ passTurns NT ws ra cutsAt segs cw cv tabV rail r 0 0 [], OneLetterRefs P t.2) (b : ℕ) :
    StOK T X ws (turnCoords X letterCup ws) st tw P (fun e => segPairs (segsAt (addr e))) addr ent rr
      (row, (shiftFramesNode b (withReads letter endOf e0 addr row pieces (recipeC NT ws ra cutsAt r), mss,
        passTurns NT ws ra cutsAt segs cw cv tabV rail r 0 0 [], carried), mk)) := by
  have hout' : outLettersC X ws (withReads letter endOf e0 addr row pieces (recipeC NT ws ra cutsAt r)) =
      rowWordLetters X ws addr row :=
    outLettersC_withReads X ws e0 addr letter endOf row he0 pieces _ hpieces hS.out
  refine ⟨typedSt_shiftFramesNode T X ws _ st tw P _ addr ent rr row _ mk b
    (typedSt_owner hmate letterCup letterCap hcupX hcapX hwc hS letter endOf e0 pieces cw cv tabV mss carried hlenM
      ent rr mk vT hvT hmem hoffR anc Inner hanc hinner hread hrank hturns), ?_, hout', ⟨?_, ?_⟩, ?_, hslots, ?_⟩
  · refine twistOK_of_letters T X ws addr hout' ?_ ?_ ?_
    · show inLettersC X ws (withReads letter endOf e0 addr row pieces (recipeC NT ws ra cutsAt r)) = []
      rw [inLettersC_withReads]
      have h := length_inLettersC_recipeC ws0 r hS.len hS.words
      rw [hsrc] at h
      exact List.eq_nil_of_length_eq_zero h
    · exact letTyped_withReads X ws letter endOf e0 addr row he0 pieces _ hpieces
        (hS.out.trans (by simp [rowWordLetters])) hS.letTyped
    · exact leavesUntwisted_withReads T X ws e0 addr letter endOf row pieces _ hS.untwisted
  · simp only [shiftFramesNode, List.map_map]
    exact passTurns_nodup NT ws ra cutsAt segs cw cv tabV rail r 0 0 []
  · intro t ht
    simp only [shiftFramesNode, List.mem_map] at ht
    obtain ⟨t₀, ht₀, rfl⟩ := ht
    have h1 := passTurns_keys NT ws ra cutsAt segs cw cv tabV rail r 0 0 [] t₀ ht₀
    have h2 := wordCount_le_withReads letter endOf e0 addr row pieces (recipeC NT ws ra cutsAt r)
    show t₀.1 < wordCount (withReads letter endOf e0 addr row pieces (recipeC NT ws ra cutsAt r))
    omega
  · show List.Forall₂ _ row (mss.map (List.map (AccTerm.shiftFrame b)))
    rw [List.forall₂_map_right_iff]
    refine hlenM.imp fun {q m} h => ?_
    rw [List.length_map, h]
    simp only [segPairs, List.length_map]
    unfold portSegsAt
    split_ifs <;> simp [dualSegs]
  · intro t ht _
    simp only [shiftFramesNode, List.mem_map] at ht
    obtain ⟨t₀, ht₀, rfl⟩ := ht
    rw [oneLetterRefs_map]
    exact htab t₀ ht₀

end Owner

section DecoOwner

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {K : Type} [Field K] [StarRing K]
  (X : CompressedExpansion R₀.signature) (NT : NodeTables R₀.signature) (Tb : ReplayTable K) (Dd : ReplayDeco)
  (hpos : ∀ a, 0 < R₀.readerCount a) (transportLabel : ℕ) (coreOf : ℕ → Option CoreKind) (rail : Letter → Bool)
  (rdF : MacroState → ℕ × Bool → List Bool)

/-- **The instrumented node of an owner of a decorated replay**, its frames placed after `b`: its compiled recipe with
the reads of its strand starts, the members of its runs read off the decorations, the oracle values of its recipe and
its carried positions. -/
theorem substW_nodeW_owner (p : MacroState) (v : MacroVertex) {r : Recipe} (hr : v.1 = .inr r) (b : ℕ) :
    substW (AccTerm.shiftFrame b)
        (nodeW X NT Tb Dd.progOf Dd.addrOf Dd.raOf (decoCapOf NT Dd)
          (nodePortsDeco Dd.addrOf Dd.segsAt Dd.memOf rdF)
          (nodeTurnsOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt
            (cwDecoOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf)
            (cvDecoOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf)
            (routeTabVOf hpos X Dd.progOf Dd.addrOf Dd.segsAt transportLabel coreOf (stripLetterVal Dd.segsAt)) rail)
          (nodeCarriedOf X NT Tb Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt
            (cwDecoOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf)
            (cvDecoOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf) (Dd.resetFlags NT)) p v) =
      shiftFramesNode b
        (withReads (readLetterOf X Dd.progOf Dd.addrOf p) (readEnd (Dd.prog p)) (Dd.progOf p).length (Dd.addrOf p) v.2
            (startPieces Dd.progOf Dd.addrOf p) (recipeC NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) r),
          nodePortsDeco Dd.addrOf Dd.segsAt Dd.memOf rdF p v,
          passTurns NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) (Dd.segsAt p)
            (cwDecoOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf p v)
            (cvDecoOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf p v)
            (routeTabVOf hpos X Dd.progOf Dd.addrOf Dd.segsAt transportLabel coreOf (stripLetterVal Dd.segsAt) p v)
            rail r 0 0 [],
          nodeCarriedOf X NT Tb Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt
            (cwDecoOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf)
            (cvDecoOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf) (Dd.resetFlags NT) p v) := by
  obtain ⟨kind, row⟩ := v
  simp only at hr
  subst hr
  rfl

end DecoOwner

end SymPlGH.Record.Direct
