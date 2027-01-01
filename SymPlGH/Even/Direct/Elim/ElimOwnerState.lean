module

public import SymPlGH.Even.Direct.Elim.ElimOwnerTyped

/-!
# The typed state of an owner

Lemmas 14.34 and 14.35 (the rank counts the passages
of a strand), Lemma 14.37, at the typed datum (Lemma 14.37).

The node of an owner is its compiled recipe with the read layers of its strand starts, the members of its runs, the
oracle values of its recipe and its carried positions. Every end of a letter off the rails lies on a cut strand with an
anchor: the target end of an entering run of the owner, or an inner start of the recipe (`OwnerAnchors`). At every
reading of the leaves at the twists of their occurrences and of the start variables at the start readers, the typing
passes along the strands from the anchors (`endTyped_of_anchor`), so the owner is a typed state (`typedSt_owner`): its
read runs are typed by their reads; a leaving run is typed when the entering run anchoring its strand is, which has a
smaller rank when its member is a frame; and its oracle values are typed when its entering runs are.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Record.EvenProg
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

section Owner

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (X : CompressedExpansion R₀.signature) (ws : WordProgram)
  (NT : NodeTables R₀.signature) (ra : ℕ → ℕ) (cutsAt : ℕ → List (ℕ × ℕ × ℕ × ℕ))
  (st : ℕ × ℕ → H × Fin R₀.letters) (tw : ℕ → H) (P : DecoProgram)
  (segs : ℕ → List (ℕ × Bool × Bool × ℕ)) (addr : ℕ → ℕ) (segsAt : ℕ → List (ℕ × Bool × Bool × ℕ))
  (ws0 : WordProgram) (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (Cut : ℕ × ℕ → Prop)
  (rail : Letter → Bool)

/-- **The shape of an owner for its typed strands**: its recipe reads distinct addresses with tables continuing every
letter once, its compiled atoms read the letters of their words, its words have one segment per letter spelling them,
its tables read their joined ends off the rails `rail` together, its joins keep the rails, ends joined across a
composite have one port, its compiled recipe has composing letters and untwisted leaves and its output is the word of
its row, its target segments are the segments of its ports by address, orientation and direction, and the segments of
its ports are one letter each spelling their words. -/
structure OwnerWalkShape (r : Recipe) (row : List (ℕ × Bool)) : Prop where
  nodup : r.addresses.Nodup
  once : r.TablesOnce ws0 listOne tsrc
  len : ∀ a ∈ r.addresses, (ws.word (ra a)).length = (ws0.word a).length
  segLen : ∀ a ∈ r.addresses, (segs (ra a)).length = (ws0.word a).length
  words : RecipeWordsC X ws NT ra cutsAt r
  tab : ∀ c ∈ recipeTriples r, ∀ e e', Expr.joinPartner ws0 listOne tsrc (.coupon c.1 c.2.1 c.2.2) e = some e' →
    rail ((ws.word (ra e.1.1)).getD e.1.2 (0, false)) = false → TabJoined T X ws NT ra cutsAt P segs c e e'
  railJoin : ∀ e e', Expr.joinPartner ws0 listOne tsrc r e = some e' →
    rail ((ws.word (ra e'.1.1)).getD e'.1.2 (0, false)) = rail ((ws.word (ra e.1.1)).getD e.1.2 (0, false))
  piece : ∀ x ∈ Expr.positions ws0 r, segLetters X.letterOf P (((segs (ra x.1)).getD x.2 (0, false, false, 0)).1,
    ((segs (ra x.1)).getD x.2 (0, false, false, 0)).2.1) = [X.letterOf ((ws.word (ra x.1)).getD x.2 (0, false))]
  port : ∀ e e', Expr.joinPartner ws0 listOne tsrc r e = some e' →
    (∀ c ∈ recipeTriples r, Expr.joinPartner ws0 listOne tsrc (.coupon c.1 c.2.1 c.2.2) e ≠ some e') →
    endPort ra segs r e' = endPort ra segs r e
  letTyped : LetTyped X ws (recipeC NT ws ra cutsAt r)
  untwisted : LeavesUntwisted T X ws (recipeC NT ws ra cutsAt r)
  out : outLettersC X ws (recipeC NT ws ra cutsAt r) = rowWordLetters X ws addr row
  keys : (r.segTgt segs ra).map segKey = (row.flatMap (portSegsAt segsAt addr)).map segKey
  spell : ∀ q ∈ row, segsLetters X.letterOf P (portSegsW (fun e => segPairs (segsAt (addr e))) q) =
    portWordLetters X ws addr q
  one : ∀ q ∈ row, ∀ s ∈ portSegsAt segsAt addr q, P.len s.1 = 1
  spellR : ∀ a ∈ r.addresses, (segDecoWord P (segs (ra a))).map Prod.fst = ws.word (ra a)
  oneR : ∀ a ∈ r.addresses, ∀ s ∈ segs (ra a), P.len s.1 = 1

/-- The target end of the run `i` of the port `k` of a row: the end at the place of its letter in the target. -/
abbrev runEnd (r : Recipe) (row : List (ℕ × Bool)) (k i : ℕ) : (ℕ × ℕ) × Bool :=
  (Expr.tgtEnds ws0 r).getD (((row.take k).flatMap (portSegsAt segsAt addr)).length + i) ((0, 0), false)

end Owner

section Typed

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  {T : LiftedLetters RT R₀.letters H} {X : CompressedExpansion R₀.signature} {ws : WordProgram}
  {NT : NodeTables R₀.signature} {ra : ℕ → ℕ} {cutsAt : ℕ → List (ℕ × ℕ × ℕ × ℕ)}
  {st : ℕ × ℕ → H × Fin R₀.letters} {tw : ℕ → H} {P : DecoProgram}
  {segs : ℕ → List (ℕ × Bool × Bool × ℕ)} {addr : ℕ → ℕ} {segsAt : ℕ → List (ℕ × Bool × Bool × ℕ)}
  {ws0 : WordProgram} {listOne : ℕ → Bool} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ} {Cut : ℕ × ℕ → Prop}
  {rail : Letter → Bool}

/-- **Every end of an owner off the rails is typed by its value** Lemmas 14.34, 14.35 and 14.37: at a
reading of the leaves at the twists of their occurrences, the values `vT` carried along the steps of the cut strands
by the factors of the steps, every end off the rails lies on a cut strand anchored at the target end of an entering run
or at an inner start; when the anchors are typed by their values, the walk along the strands types every end. -/
theorem endTyped_owner (hmate : ∀ x, T.σ (X.letterOf (dualLetter x)) = (T.σ (X.letterOf x))⁻¹)
    {r : Recipe} {row : List (ℕ × Bool)}
    (hS : OwnerWalkShape T X ws NT ra cutsAt P segs addr segsAt ws0 listOne tsrc rail r row)
    (ent : ℕ × Bool → List Bool) (vT : (ℕ × ℕ) × Bool → AccTerm) {ρ : H} {leaf fr : ℕ → H}
    (hleaf : ∀ j < (CExpr.varKinds (recipeC NT ws ra cutsAt r)).length,
      leaf (0 + j) = varTwist T ((CExpr.occLifts (outPC T X ws) ρ (recipeC NT ws ra cutsAt r)).getD j none))
    (hvT : ∀ u x y, Expr.cutPartner ws0 listOne tsrc Cut r u x = some y →
      (vT y).eval leaf fr = (if u then 1 else (joinFactor NT ws ra cutsAt segs ws0 listOne tsrc r 0 x).eval leaf fr) *
        (vT x).eval leaf fr)
    (anc : (ℕ × ℕ) × Bool → (ℕ × ℕ) × Bool) (Inner : (ℕ × ℕ) × Bool → Prop)
    (hanc : ∀ e, e.1 ∈ Expr.positions ws0 r → rail ((ws.word (ra e.1.1)).getD e.1.2 (0, false)) = false →
      Expr.CutFree ws0 listOne tsrc Cut r (anc e) ∧ Expr.CutLinked ws0 listOne tsrc Cut r (anc e) e ∧
        (anc e).1 ∈ Expr.positions ws0 r ∧
        ((∃ k i, ∃ hk : k < row.length, i < (portSegsAt segsAt addr row[k]).length ∧ RunEnt ent row k i ∧
          anc e = runEnd addr segsAt ws0 r row k i) ∨ Inner (anc e)))
    (hinner : ∀ a, Inner a → EndTyped T X ws NT ra cutsAt st tw P segs r ρ ((vT a).eval leaf fr) a)
    (hent : ∀ k i (hk : k < row.length), i < (portSegsAt segsAt addr row[k]).length → RunEnt ent row k i →
      EndTyped T X ws NT ra cutsAt st tw P segs r ρ ((vT (runEnd addr segsAt ws0 r row k i)).eval leaf fr)
        (runEnd addr segsAt ws0 r row k i)) :
    ∀ e, e.1 ∈ Expr.positions ws0 r → rail ((ws.word (ra e.1.1)).getD e.1.2 (0, false)) = false →
      EndTyped T X ws NT ra cutsAt st tw P segs r ρ ((vT e).eval leaf fr) e := by
  intro e hpos hoff
  refine endTyped_of_anchor hmate ws0 listOne tsrc Cut hS.nodup hS.once hS.len hS.segLen hS.words rail hS.tab
    hleaf hS.letTyped hS.untwisted hS.piece hS.port hS.railJoin
    (fun e => (vT e).eval leaf fr) (fun u x y h => hvT u x y h) (hanc e hpos hoff).1 (hanc e hpos hoff).2.2.1 ?_
    (hanc e hpos hoff).2.1 hoff
  rcases (hanc e hpos hoff).2.2.2 with ⟨k, i, hk, hi, hent', heq⟩ | hin
  · rw [heq]
    exact hent k i hk hi hent'
  · exact hinner _ hin

/-- **An owner is a typed state** Lemmas 14.34, 14.35 and 14.37: its node is its compiled recipe
with the read layers `pieces`, the members `mss` of its runs, the oracle values of its recipe and the carried positions
`carried`. The values `vT` of the ends of its letters are carried along the steps of the cut strands by the factors of
the steps and are the members of the runs at their target ends; every end off the rails lies on a cut strand anchored at
the target end of an entering run or at an inner start, typed at every admissible reading (`hinner`); the read runs are
typed (`hread`); an entering run with a frame anchoring a leaving run has the smaller rank (`hrank`); the ends of the
runs are off the rails; and the conditions of the oracle values hold (`hturns`). -/
theorem typedSt_owner (hmate : ∀ x, T.σ (X.letterOf (dualLetter x)) = (T.σ (X.letterOf x))⁻¹)
    (letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
    (letterCap : ∀ a : Letter, OExpr R₀.signature [X.letterOf (dualLetter a), X.letterOf a] [])
    (hcupX : ∀ w, X.cup w = some (readCup X.letterOf letterCup w))
    (hcapX : ∀ w, railWord rail w = false → X.cap w = some (readCap X.letterOf letterCap w))
    (hwc : ∀ w, readSlots (wordCap X.letterOf letterCap w) = [])
    {r : Recipe} {row : List (ℕ × Bool)}
    (hS : OwnerWalkShape T X ws NT ra cutsAt P segs addr segsAt ws0 listOne tsrc rail r row)
    (letter : ℕ × Bool → Fin R₀.letters) (endOf : ℕ → Bool) (e0 : ℕ) (pieces : List (StrandStart × (ℕ × ℕ × ℕ)))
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
        (fun e => (vT e).eval leaf fr) leaf fr ρ r 0 0 []) :
    TypedSt T X ws (turnCoords X letterCup ws) st tw P (fun e => segPairs (segsAt (addr e))) addr ent rr row
      (withReads letter endOf e0 addr row pieces (recipeC NT ws ra cutsAt r), mss,
        passTurns NT ws ra cutsAt segs cw cv tabV rail r 0 0 [], carried) mk := by
  intro ρ leaf fr hleafX hrd
  have hleaf := leafAt_recipe_of_withReads T X ws letter endOf e0 addr row pieces _ ρ leaf hleafX
  set val : (ℕ × ℕ) × Bool → H := fun e => (vT e).eval leaf fr with hvaldef
  have hval : ∀ u x y, Expr.cutPartner ws0 listOne tsrc Cut r u x = some y →
      val y = (if u then 1 else (joinFactor NT ws ra cutsAt segs ws0 listOne tsrc r 0 x).eval leaf fr) * val x :=
    fun u x y h => hvT u x y h leaf fr
  -- the run indices
  have hidx : ∀ {k i : ℕ}, RunIdx row (withReads letter endOf e0 addr row pieces (recipeC NT ws ra cutsAt r), mss,
      passTurns NT ws ra cutsAt segs cw cv tabV rail r 0 0 [], carried) k i →
      ∃ hk : k < row.length, i < (portSegsAt segsAt addr row[k]).length := by
    intro k i h
    refine ⟨h.1, ?_⟩
    have h2 := h.2
    have hl := hlenM.get h.1 (by rw [← hlenM.length_eq]; exact h.1)
    simp only [List.get_eq_getElem] at hl
    rwa [List.getD_eq_getElem _ _ (by rw [← hlenM.length_eq]; exact h.1), hl] at h2
  -- a run is typed exactly when the target end of its letter is
  have hrunEnd : ∀ k i (hk : k < row.length), i < (portSegsAt segsAt addr row[k]).length →
      (StRun T X ws st tw P (fun e => segPairs (segsAt (addr e))) addr row
          (withReads letter endOf e0 addr row pieces (recipeC NT ws ra cutsAt r), mss,
            passTurns NT ws ra cutsAt segs cw cv tabV rail r 0 0 [], carried) ρ leaf fr k i ↔
        EndTyped T X ws NT ra cutsAt st tw P segs r ρ (val (runEnd addr segsAt ws0 r row k i))
          (runEnd addr segsAt ws0 r row k i)) := by
    intro k i hk hi
    unfold StRun
    simp only
    rw [List.getD_eq_getElem _ _ hk, hmem k i hk hi leaf fr]
    exact (segTyped_iff_endTyped T X ws P addr segsAt NT ra cutsAt st tw segs ws0 hS.nodup hS.len hS.segLen
      hS.words row hS.out hS.keys hS.spell hS.one hk hi ρ _).symm
  -- the walk from an anchor
  have walk : ∀ e (hpos : e.1 ∈ Expr.positions ws0 r)
      (hoff : rail ((ws.word (ra e.1.1)).getD e.1.2 (0, false)) = false),
      EndTyped T X ws NT ra cutsAt st tw P segs r ρ (val (anc e)) (anc e) →
        EndTyped T X ws NT ra cutsAt st tw P segs r ρ (val e) e := fun e hpos hoff h =>
    endTyped_of_anchor hmate ws0 listOne tsrc Cut hS.nodup hS.once hS.len hS.segLen hS.words rail hS.tab hleaf
      hS.letTyped hS.untwisted hS.piece hS.port hS.railJoin val hval (hanc e hpos hoff).1 (hanc e hpos hoff).2.2.1 h
      (hanc e hpos hoff).2.1 hoff
  -- the target ends of the runs are ends of the recipe
  have hposRun : ∀ k i (hk : k < row.length), i < (portSegsAt segsAt addr row[k]).length →
      (runEnd addr segsAt ws0 r row k i).1 ∈ Expr.positions ws0 r := by
    intro k i hk hi
    have hlt : ((row.take k).flatMap (portSegsAt segsAt addr)).length + i < (Expr.tgtEnds ws0 r).length := by
      have h1 := length_outLettersC_recipeC ws0 r hS.len hS.words
      rw [hS.out, ← length_flatMap_portSegs X ws P addr segsAt row hS.spell hS.one] at h1
      have hsplit : row.flatMap (portSegsAt segsAt addr) = (row.take k).flatMap (portSegsAt segsAt addr) ++
          (portSegsAt segsAt addr row[k] ++ (row.drop (k + 1)).flatMap (portSegsAt segsAt addr)) := by
        conv_lhs => rw [← List.take_append_drop k row, List.drop_eq_getElem_cons hk, List.flatMap_append,
          List.flatMap_cons]
      simp only [Expr.tgtEnds, List.length_map]
      rw [← h1, hsplit]
      simp only [List.length_append]
      omega
    refine Expr.mem_positions_of_tgtEnds ws0 ?_
    unfold runEnd
    rw [List.getD_eq_getElem _ _ hlt]
    exact List.getElem_mem hlt
  refine ⟨hread ρ leaf fr hleafX hrd, ?_, ?_⟩
  · -- the leaving runs
    intro rk hent k i hki hnent hrk
    obtain ⟨hk, hi⟩ := hidx hki
    rw [hrunEnd k i hk hi]
    have hpos := hposRun k i hk hi
    have hoff := hoffR k i hk hi
    apply walk _ hpos hoff
    rcases (hanc _ hpos hoff).2.2.2 with ⟨k', i', hk', hi', hent', heq⟩ | hin
    · rw [heq, ← hrunEnd k' i' hk' hi']
      have hki' : RunIdx row (withReads letter endOf e0 addr row pieces (recipeC NT ws ra cutsAt r), mss,
          passTurns NT ws ra cutsAt segs cw cv tabV rail r 0 0 [], carried) k' i' := by
        refine ⟨hk', ?_⟩
        have hl := hlenM.get hk' (by rw [← hlenM.length_eq]; exact hk')
        simp only [List.get_eq_getElem] at hl
        show i' < (mss.getD k' []).length
        rwa [List.getD_eq_getElem _ _ (by rw [← hlenM.length_eq]; exact hk'), hl]
      by_cases hfr : RunFrame (withReads letter endOf e0 addr row pieces (recipeC NT ws ra cutsAt r), mss,
          passTurns NT ws ra cutsAt segs cw cv tabV rail r 0 0 [], carried) k' i'
      · exact hent k' i' hki' hent' hfr (lt_of_lt_of_le (hrank k i k' i' hk hi hk' hi' hnent hent' hfr heq) hrk)
      · exact hread ρ leaf fr hleafX hrd k' i' hki' hent' hfr
    · exact hinner ρ leaf fr hleafX hrd _ hin
  · -- the oracle values
    intro hentAll t ht
    have hT : ∀ e, e.1 ∈ Expr.positions ws0 r → rail ((ws.word (ra e.1.1)).getD e.1.2 (0, false)) = false →
        EndTyped T X ws NT ra cutsAt st tw P segs r ρ (val e) e := by
      refine endTyped_owner hmate hS ent vT hleaf (fun u x y h => hvT u x y h leaf fr) anc Inner hanc
        (hinner ρ leaf fr hleafX hrd) ?_
      intro k' i' hk' hi' hent'
      rw [← hrunEnd k' i' hk' hi']
      have hki' : RunIdx row (withReads letter endOf e0 addr row pieces (recipeC NT ws ra cutsAt r), mss,
          passTurns NT ws ra cutsAt segs cw cv tabV rail r 0 0 [], carried) k' i' := by
        refine ⟨hk', ?_⟩
        have hl := hlenM.get hk' (by rw [← hlenM.length_eq]; exact hk')
        simp only [List.get_eq_getElem] at hl
        show i' < (mss.getD k' []).length
        rwa [List.getD_eq_getElem _ _ (by rw [← hlenM.length_eq]; exact hk'), hl]
      by_cases hfr : RunFrame (withReads letter endOf e0 addr row pieces (recipeC NT ws ra cutsAt r), mss,
          passTurns NT ws ra cutsAt segs cw cv tabV rail r 0 0 [], carried) k' i'
      · exact hentAll k' i' hki' hent' hfr
      · exact hread ρ leaf fr hleafX hrd k' i' hki' hent' hfr
    have h := passTurns_typed hmate letterCup letterCap hcupX hcapX hwc r ρ 0 0 [] hS.nodup hS.len hS.segLen
      hS.words hS.spellR hS.oneR (hturns ρ leaf fr hleafX) hT t ht
    have hk := passTurns_keys NT ws ra cutsAt segs cw cv tabV rail r 0 0 [] t ht
    unfold slotLift
    show TypedSelLH T X.letterOf st tw P (t.2.map fun a => a.eval leaf fr)
      ((slotLiftsC T X ws (turnCoords X letterCup ws) (outPC T X ws) ρ
        (withReads letter endOf e0 addr row pieces (recipeC NT ws ra cutsAt r))).getD t.1 [])
    rw [getD_slotLiftsC_withReads T X ws (turnCoords X letterCup ws) letter endOf e0 addr row ρ pieces _
      (by rw [nWord_eq_wordCount]; omega)]
    simpa using h

end Typed

end SymPlGH.Record.Direct
