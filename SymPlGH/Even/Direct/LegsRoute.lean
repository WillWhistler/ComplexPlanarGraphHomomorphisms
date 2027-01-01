module

public import SymPlGH.Even.Direct.LegsProgram

/-!
# The free legs of the route by the program

Lemmas 14.23 and 14.34. The test of a candidate end computes the free legs at which
strands start (`legTestP_run`): the free numbers of the band system of the recipe are the ends without a partner, the
numbers of the ends of the target are the ends of the target, the letter is read off the drawing and the direction by
the search of the strand. At the route, the program of the free legs lists exactly the free legs, each with the
representative of its strand, at which the letter and the start read from the representative are those of the
decorated replay (`legsRP_route`): every free leg lies in the window of a coupon (`legStart_window`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Algorithm.Bands

namespace StrandProg

open SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (NB BB PB ifProgram ifProgram_run andP andP_run decoLetterAtProgram_run
  drawingProgProgram_run)
open SymPlGH.Record.Direct.CoreProg (entProgram entProgram_run inProgram inProgram_run flatMapWithProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (singleProgram_run)

variable (piecesP : Program (ℕ × (ℕ × ℕ)) (List Piece) (prodBitEncoding NB (prodBitEncoding NB NB))
  (listBitEncoding JoinProg.PieceB)) (listOneP : Program ℕ Bool NB BB) (argP : Program ℕ Bool NB BB)
  (railP : Program (ℕ × Bool) Bool (prodBitEncoding NB BB) BB)

/-- A letter of a recipe word lies at an address of the word program. -/
theorem addr_lt_of_mem_positions {ws : WordProgram} {r : Expr} {x : ℕ × ℕ} (hx : x ∈ Expr.positions ws r) :
    x.1 < ws.length := by
  have hj := (mem_addresses_of_mem hx).2
  by_contra hge
  rw [WordProgram.word_of_le _ (by omega)] at hj
  exact absurd hj (Nat.not_lt_zero _)

/-- Under `he`, running the program `candCoordProgram` on `(e, p)` returns `Expr.stateCoord p.1.1 (fun _
=> false) (addrRecipe p e.1.1) (e, false)`. -/
theorem candCoordProgram_run {e : (ℕ × ℕ) × Bool} {p : MacroState}
    (he : e.1 ∈ Expr.positions p.1.1 (addrRecipe p e.1.1)) :
    candCoordProgram.run (e, p) = Expr.stateCoord p.1.1 (fun _ => false) (addrRecipe p e.1.1) (e, false) := by
  unfold candCoordProgram
  rw [endCoordProgram_run (ctxP.comp candKin) (projectFirst _ _) false (e, p) (ws := p.1.1) (r := addrRecipe p e.1.1)
    (by simp) (by simpa using he)]
  rfl

/-- Under `he`, running the program `candLetterProgram` on `(e, p)` returns `Expr.letterOf p.1.1 e.1`. -/
theorem candLetterProgram_run (e : (ℕ × ℕ) × Bool) {p : MacroState} (he : e.1.1 < p.1.1.length) :
    candLetterProgram.run (e, p) = Expr.letterOf p.1.1 e.1 := by
  obtain ⟨⟨w, j⟩, b⟩ := e
  simp only [candLetterProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    optionGetD_run, decoLetterAtProgram_run, drawingProgProgram_run]
  exact drawing_letter p he j

/-- A direction turned at a second end points away exactly when it differs from the end. -/
theorem ite_not_eq_true_iff (d b : Bool) : (if b = true then !d else d) = true ↔ (d == b) = false := by
  cases b <;> cases d <;> decide

variable {listOne : ℕ → Bool} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ} (TP : TablePieces listOne tsrc)

/-- **The test of a candidate end computes the free legs at which strands start** (Lemmas 14.23 and 14.34). -/
theorem legTestP_run (hP : ∀ l n m, piecesP.run (l, (n, m)) = TP.pieces l n m)
    (hL : ∀ l, listOneP.run l = listOne l)
    (hA : ∀ l, argP.run l = true ↔ listOne l = true ∧ ∀ n m j, tsrc l n m j = if j = 0 then none else some (j - 1))
    {rail : Letter → Bool} (hr_p : ∀ a, railP.run a = rail a) {p : MacroState} (hF : SegFacts listOne tsrc p)
    {v : MacroVertex} (hv : v ∈ p.1.2.2) {r : Expr} (hr : v.1 = .inr r) (hct : r.CircleTyped p.1.1 listOne tsrc)
    {e : (ℕ × ℕ) × Bool} (he : e.1 ∈ Expr.positions p.1.1 r) :
    (legTestProgram piecesP listOneP argP railP).run (e, p) =
      decide (Expr.joinPartner p.1.1 listOne tsrc r e = none ∧ e ∉ Expr.tgtEnds p.1.1 r ∧
        rail (Expr.letterOf p.1.1 e.1) = false ∧ Expr.endOut (ownerLab listOne tsrc p v) e = false) := by
  have ha := addrRecipe_eq hF.nodup hv hr (mem_addresses_of_mem he).1
  have he' : e.1 ∈ Expr.positions p.1.1 (addrRecipe p e.1.1) := by rw [ha]; exact he
  have hbands := bandsP_run piecesP listOneP TP hP hL p e.1
  have hdir := ownerDirProgram_run piecesP listOneP argP TP hP hL hA hF hv hr hct he
  simp only [legTestProgram, andP_run, ifProgram_run, CompileProg.notP_run, Program.comp_run, projectSecond_run,
    projectFirst_run, candKin_run]
  rw [inBlocksProgram_run, inBlocksProgram_run, Program.comp_run, Program.comp_run, Program.comp_run, candKin_run, hbands,
    markedBlocksProgram_run, tcbProgram_run, candCoordProgram_run he', candLetterProgram_run e (addr_lt_of_mem_positions he), hr_p, hdir, ha]
  rw [show blockCoords (Expr.endBands p.1.1 (fun _ => false) TP r).markedBlocks = Expr.freeCoords p.1.1 TP r from rfl,
    Expr.blockCoords_tgtCoordBlocks]
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_iff]
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not,
    Expr.stateCoord_mem_freeCoords_iff TP hct he, Expr.stateCoord_mem_tgtEndCoords_iff he, Expr.endOut, and_assoc]
  exact and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ite_not_eq_true_iff _ _

/-- Running the leg output program returns the free leg when the test holds and nothing otherwise. -/
theorem legOutProgram_run (e : (ℕ × ℕ) × Bool) (p : MacroState) :
    (legOutProgram piecesP listOneP argP railP).run (e, p) =
      if (legTestProgram piecesP listOneP argP railP).run (e, p) then
        [(.own e.1 e.2, (repOfProgram piecesP listOneP).run (p, e.1))] else [] := by
  simp only [legOutProgram, ifProgram_run, singleProgram_run, Program.fanout_run, CutGraph.ownEndProgram_run, Program.comp_run,
    projectFirst_run, projectSecond_run, candKin_run, constant_run]

/-- Running the program `legsRP piecesP listOneP argP railP K TL` on `p` returns the value of
`p.1.2.2.flatMap` given in the statement. -/
theorem legsRP_run (K TL : ℕ) (p : MacroState) :
    (legsRP piecesP listOneP argP railP K TL).run p = p.1.2.2.flatMap fun v =>
      (recipeTriples (CutGraph.recipeOf v)).flatMap fun c =>
        (legCands K TL p c).flatMap fun e => (legOutProgram piecesP listOneP argP railP).run (e, p) := by
  simp only [legsRP, flatMapWithProgram_run, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    triplesP_run, CutGraph.recipeOfProgram_run, entProgram_run, inProgram_run, legCandsProgram_run]

/-- The candidate ends of a coupon are ends of letters of its two words. -/
theorem mem_legCands {K TL : ℕ} {p : MacroState} {c : ℕ × ℕ × ℕ} {e : (ℕ × ℕ) × Bool}
    (he : e ∈ legCands K TL p c) :
    (e.1.1 = c.2.1 ∨ e.1.1 = c.2.2) ∧ e.1.2 < (p.1.1.word e.1.1).length := by
  unfold legCands at he
  simp only [List.mem_append, List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq] at he
  rcases he with (((⟨j, ⟨-, hj⟩, rfl⟩ | ⟨j, ⟨-, hj⟩, rfl⟩) | ⟨j, ⟨-, hj⟩, rfl⟩) | ⟨j, ⟨-, hj⟩, rfl⟩) | he
  · exact ⟨Or.inr rfl, hj⟩
  · exact ⟨Or.inr rfl, hj⟩
  · exact ⟨Or.inl rfl, hj⟩
  · exact ⟨Or.inl rfl, hj⟩
  · split_ifs at he with h
    · simp only [List.mem_singleton] at he
      subst he
      exact ⟨Or.inl rfl, by simp only; omega⟩
    · simp at he

section Route

open SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

set_option quotPrecheck false

local notation "TT" => routeTable X (routeTyping X)
local notation "LO" => (routeTableSide X).NT.listOne
local notation "TS" => letterSrcAt (routeTable X (routeTyping X)).transportLabel
  (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)

/-- **The free legs of the route by the program** (Lemmas 14.23 and 14.34): at the respelled terminal state,
the first entries of the list are exactly the free legs at which strands start, and at each listed leg a first letter
of its representative is a letter of a recipe word and the letter and the start read from the representative are
those of the decorated replay. -/
theorem legsRP_route {p : MacroState} (hT : TerminalState TT p) (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length)
    (typed : p.RouteTyped TT (routeTyping X)) (hlabels : OwnerLabels LO TS p) (hLC : LabelComponents TT LO TS p)
    (hL : ∀ l, listOneP.run l = LO l) (TP : TablePieces LO TS)
    (hP : ∀ l n m, piecesP.run (l, (n, m)) = TP.pieces l n m) (hr_p : ∀ a, railP.run a = routeRail X a) :
    (∀ s, s ∈ ((legsRP piecesP listOneP (routeArgProgram X listOneP) railP (CutGraph.legWindow X) (TT).transportLabel).run
        (respellState p)).map Prod.fst ↔ CutGraph.LegStart LO TS (routeRail X) (respellState p) s) ∧
      ∀ sr ∈ (legsRP piecesP listOneP (routeArgProgram X listOneP) railP (CutGraph.legWindow X) (TT).transportLabel).run
          (respellState p),
        (∀ y, sr.2 = .virt y → y.1 ∈ recipeAddrs (respellState p) ∧ y.2 < ((respellState p).1.1.word y.1).length) ∧
        CutGraph.startLetterOf (respellState p) sr.1 sr.2 =
          ((CutGraph.endLetter (routeDeco X p) (respellState p) sr.1).1,
            (CutGraph.endLetter (routeDeco X p) (respellState p) sr.1).2.1) := by
  have hF := route_seg_facts X hT hprobes typed hlabels
  have hct := routeOwner_circleTyped X hT hprobes typed hlabels
  have hA := routeArgProgram_spec X listOneP hL
  -- the members of the list
  have hmem : ∀ sr, sr ∈ (legsRP piecesP listOneP (routeArgProgram X listOneP) railP (CutGraph.legWindow X)
      (TT).transportLabel).run (respellState p) ↔ ∃ v ∈ (respellState p).1.2.2, ∃ r, v.1 = .inr r ∧
        ∃ c ∈ recipeTriples r, ∃ e ∈ legCands (CutGraph.legWindow X) (TT).transportLabel (respellState p) c,
          (legTestProgram piecesP listOneP (routeArgProgram X listOneP) railP).run (e, respellState p) = true ∧
          sr = (.own e.1 e.2, (repOfProgram piecesP listOneP).run (respellState p, e.1)) := by
    intro sr
    rw [legsRP_run]
    simp only [List.mem_flatMap, legOutProgram_run]
    constructor
    · rintro ⟨v, hv, c, hc, e, he, hsr⟩
      cases hk : v.1 with
      | inl l =>
          simp [CutGraph.recipeOf, hk, recipeTriples] at hc
      | inr r =>
          have hrc : CutGraph.recipeOf v = r := by simp [CutGraph.recipeOf, hk]
          rw [hrc] at hc
          split_ifs at hsr with ht
          · exact ⟨v, hv, r, hk, c, hc, e, he, ht, List.mem_singleton.mp hsr⟩
          · simp at hsr
    · rintro ⟨v, hv, r, hk, c, hc, e, he, ht, rfl⟩
      have hrc : CutGraph.recipeOf v = r := by simp [CutGraph.recipeOf, hk]
      exact ⟨v, hv, c, by rw [hrc]; exact hc, e, he, by rw [ite_eq_left ht]; exact List.mem_singleton_self _⟩
  -- the candidate ends are letters of the recipe
  have hpos : ∀ {r : Expr} {c : ℕ × ℕ × ℕ}, c ∈ recipeTriples r →
      ∀ e ∈ legCands (CutGraph.legWindow X) (TT).transportLabel (respellState p) c,
        e.1 ∈ Expr.positions (respellState p).1.1 r := by
    intro r c hc e he
    obtain ⟨hw, hj⟩ := mem_legCands he
    have ha := recipeTriples_addresses r c hc
    refine List.mem_flatMap.mpr ⟨e.1.1, ?_, (Expr.mem_posWord _).mpr ⟨rfl, hj⟩⟩
    rcases hw with h | h <;> rw [h]
    exacts [ha.1, ha.2]
  refine ⟨fun s => ⟨fun hs => ?_, fun hs => ?_⟩, fun sr hsr => ?_⟩
  · obtain ⟨sr, hsr, rfl⟩ := List.mem_map.mp hs
    obtain ⟨v, hv, r, hr, c, hc, e, he, ht, rfl⟩ := (hmem sr).mp hsr
    have hep := hpos hc e he
    rw [legTestP_run piecesP listOneP (routeArgProgram X listOneP) railP TP hP hL hA hr_p hF hv hr (hct v hv r hr) hep]
      at ht
    obtain ⟨hj, htg, hrl, hout⟩ := of_decide_eq_true ht
    obtain ⟨vi, hvi, rfl⟩ := List.getElem_of_mem hv
    exact ⟨vi, r, e.1, e.2, hvi, by rw [CutGraph.vertexAt_eq _ hvi]; exact hr, rfl, hep, hrl, hj, htg,
      by rw [CutGraph.vertexAt_eq _ hvi]; exact hout⟩
  · obtain ⟨vi, r, x, b, hvi, hr, rfl, hx, hrl, hj, htg, hout⟩ := hs
    obtain ⟨c, hc, hwin⟩ := CutGraph.freeLeg_window X hT hprobes typed hlabels hLC hvi hr hx hrl hj htg
    have hv := CutGraph.vertexAt_mem (respellState p) hvi
    have hxj := (mem_addresses_of_mem hx).2
    have hcand : (x, b) ∈ legCands (CutGraph.legWindow X) (TT).transportLabel (respellState p) c := by
      unfold legCands
      simp only [List.mem_append, List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq]
      rcases hwin with ⟨h1 | h1, hK⟩ | ⟨htl, h1, hlast, rfl⟩
      · cases b
        · exact Or.inl (Or.inl (Or.inr ⟨x.2, ⟨hK, h1 ▸ hxj⟩, by rw [← h1]⟩))
        · exact Or.inl (Or.inr ⟨x.2, ⟨hK, h1 ▸ hxj⟩, by rw [← h1]⟩)
      · cases b
        · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨x.2, ⟨hK, h1 ▸ hxj⟩, by rw [← h1]⟩)))
        · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨x.2, ⟨hK, h1 ▸ hxj⟩, by rw [← h1]⟩)))
      · by_cases hK : CutGraph.legWindow X < ((respellState p).1.1.word c.2.1).length
        · refine Or.inr ?_
          rw [ite_eq_left ⟨htl, hK⟩, List.mem_singleton, Prod.mk.injEq, Prod.ext_iff]
          exact ⟨⟨h1, by omega⟩, rfl⟩
        · exact Or.inl (Or.inr ⟨x.2, ⟨by omega, by omega⟩, by rw [← h1]⟩)
    have ht : (legTestProgram piecesP listOneP (routeArgProgram X listOneP) railP).run ((x, b), respellState p) = true := by
      rw [legTestP_run piecesP listOneP (routeArgProgram X listOneP) railP TP hP hL hA hr_p hF hv hr (hct _ hv r hr) hx]
      exact decide_eq_true ⟨hj, htg, hrl, hout⟩
    exact List.mem_map.mpr ⟨_, (hmem _).mpr ⟨_, hv, r, hr, c, hc, (x, b), hcand, ht, rfl⟩, rfl⟩
  · obtain ⟨v, hv, r, hr, c, hc, e, he, -, rfl⟩ := (hmem sr).mp hsr
    have h := repOfProgram_route piecesP listOneP X hT hprobes typed hlabels hL TP hP hv hr (hpos hc e he) e.2
    dsimp only
    exact h

end Route

end StrandProg

end SymPlGH.Record.Direct
