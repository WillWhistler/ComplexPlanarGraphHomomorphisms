module

public import SymPlGH.Even.Direct.LetterFitRouteTables
public import SymPlGH.Even.Direct.RouteStrip.RouteStripPositions

/-!
# The letter fit of the compact oracle at the route

Lemmas 14.23, 14.34 and 14.37.

At the respelled terminal state of the route the decorated replay holds its laws (`routeDeco_laws`). Its ribbons spell
their words, so the runs of the ports carry the letters of their words (`runLettersRow_of_ribbons`); its owner recipes
are typed by segments from the empty word; the expansion with unread rail caps reads its caps off the rail words
(`recipeCapsRead_datumExpansionAt`); and at every list-1 coupon of an owner the value of the table carries the letters
read by its entry: the transports by the transport reads of the transport table, the strips and the leaves of the
island cores by their entries (`routeTableSide_table`), the segments of the recipe words being letter nodes. So every
node of the state carries its letters, and, when the caps at the ports of the state read their words, so does the
final node of the instrumented elimination (`lettersW_decoFinalW_route`), and the compact oracle of an output keeping
its letters has the letter fit at every word node of the compiled expression (`routeLetterFit_of_caps`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted
  FieldReaderCycle SymPlGH.NativeOwner
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

/-! ## The runs of the ports and the caps of a recipe -/

section Generic

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- **The runs of the ports carry the letters of their words when the ribbons spell their words** (Lemma 14.34): the
run selection of a port is the selection of the segments of its ribbon, dualized at the dual end. -/
theorem runLettersRow_of_ribbons {X : CompressedExpansion R.signature} {ws : WordProgram} {P : DecoProgram}
    (hws : ∀ a, (P.word a).map Prod.fst = ws.word a) (segsAt : ℕ → List (ℕ × Bool × Bool × ℕ)) (addr : ℕ → ℕ)
    (row : List (ℕ × Bool)) (hrib : ∀ q ∈ row, segDecoWord P (segsAt (addr q.1)) = P.word (addr q.1)) :
    RunLettersRow X ws P (fun e => segPairs (segsAt (addr e))) addr row := by
  have key : ∀ q : ℕ × Bool, segDecoWord P (segsAt (addr q.1)) = P.word (addr q.1) →
      RunLettersAt X ws P (fun e => segPairs (segsAt (addr e))) addr q := by
    rintro ⟨e, b⟩ hq ms hms
    have hl : (segsAt (addr e)).length = ms.length := by simpa [segPairs] using hms.symm
    rw [runSel_eq_segSel]
    cases b
    · show decoSelLetters X.letterOf P (segSel (segsAt (addr e)) ms) = (ws.word (addr e)).map X.letterOf
      exact decoSelLetters_labelled hws hq ms hl
    · show decoSelLetters X.letterOf P (segSel (dualSegs (segsAt (addr e))) ms) =
        (WordNode.dualWord (ws.word (addr e))).map X.letterOf
      exact decoSelLetters_labelled_dual hws hq ms (by simp [dualSegs, hl])
  exact fun q hq => ⟨key q (hrib q hq), key (q.1, !q.2) (hrib q hq)⟩

/-- **The expansion with unread rail caps reads the caps of every recipe off the rail words** (Lemmas 14.23 and 14.37):
the cap of a word that is not a rail word is its read cap, reading its dual and the word, and the cap of a rail word is
the genuine cap, reading no slot. -/
theorem recipeCapsRead_datumExpansionAt (lo : Letter → Fin R.letters) (hdual : ∀ a, lo (dualLetter a) = R.dual (lo a))
    (rail : Letter → Bool) (table : ℕ → (u v : Word) → Option (OExpr R.signature (u.map lo) (v.map lo)))
    (ws : WordProgram) (ra : ℕ → ℕ) (letterCup : ∀ a : Letter, OExpr R.signature [] [lo a, lo (dualLetter a)]) :
    ∀ r : Recipe, RecipeCapsRead ws ra rail (datumExpansionAt lo hdual rail table) letterCup r
  | .coupon _ _ _ => trivial
  | .identity _ => trivial
  | .cup _ => trivial
  | .cap w => by
      show (readSlots (wordCapAt lo (letterCapOf lo hdual) rail (portWordAt ws (ra w, false)))).length = _
      split_ifs with hrw
      · rw [readSlots_wordCapAt_rail lo hdual rail _ hrw]
        rfl
      · exact readSlots_wordCapAt_length lo hdual rail _ (by simpa using hrw)
  | .comp f g => ⟨recipeCapsRead_datumExpansionAt lo hdual rail table ws ra letterCup f,
      recipeCapsRead_datumExpansionAt lo hdual rail table ws ra letterCup g⟩
  | .tensor f g => ⟨recipeCapsRead_datumExpansionAt lo hdual rail table ws ra letterCup f,
      recipeCapsRead_datumExpansionAt lo hdual rail table ws ra letterCup g⟩

end Generic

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

/-- **The table of the route is the table with the island cores** (Lemmas 14.34 and 14.37): the core entries at the
labels of the island cores, the strips from the read gates of the far words and the leaves from the passages of the
rails. -/
theorem routeTableSide_table :
    (routeTableSide X).table = (routeCouponsAt X (routeTyping X)).routeCoreTable (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K) (routeNames_nodup X (routeTyping X))
      (routeChartAt X (routeTyping X) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K))
      (slAtOf (routeDatumAt X (routeTyping X)) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)
        (routeNames_nodup X (routeTyping X)) (routeTable X (routeTyping X)) (routeRotIdx X (routeTyping X))
        (route_rot_in X (routeTyping X)) (route_rot_out X (routeTyping X)) (routeLine X (routeTyping X))
        ((routeDatumAt X (routeTyping X)).lo ((routeTable X (routeTyping X)).L.host, false)))
      (dlAtOf (routeDatumAt X (routeTyping X)) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)
        (routeTable X (routeTyping X)) (routeRotIdx X (routeTyping X)) (route_rot_in X (routeTyping X))
        (route_rot_out X (routeTyping X)))
      ((routeCouponsAt X (routeTyping X)).clAtOf (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)
        (routeTable X (routeTyping X)).islandLabel)
      (routeRail X) (routeTable X (routeTyping X)).transportLabel
      (routeStripAt X (routeTyping X) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K))
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) :=
  rfl

/-- **The instrumented elimination of the decorated replay of the route carries its letters**
(Lemmas 14.34 and 14.37): at the
respelled terminal state, under the hypotheses of `routeDeco_laws`, when the caps at the ports of the state read their
words, the oracle value at every word node of the final node of the elimination has the letters read by the expansion
of the node. -/
theorem lettersW_decoFinalW_route {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length)
    (typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X))
    (hlabels : OwnerLabels (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hLC : LabelComponents (routeTable X (routeTyping X)) (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hpos : ∀ a, 0 < ((routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
        (starRingEnd (routeLetters X).K.K)).readerCount a)
    (capN : CapsRead ((routeDatumAt X (routeTyping X)).routeExpansion (rangeSection (routeLetters X).K)
        (starRingEnd (routeLetters X).K.K) (routeRail X) (routeTableSide X).table)
      ((routeDeco X p).words (respellState p))
      (letterCupOf (R := (routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
        (starRingEnd (routeLetters X).K.K)) (routeDatumAt X (routeTyping X)).lo
        (routeDatumAt X (routeTyping X)).lo_dual_datum)
      ((routeDeco X p).addrOf (respellState p)) ((respellState p).1.2.2.flatMap (·.2))) :
    LettersW ((routeDatumAt X (routeTyping X)).routeExpansion (rangeSection (routeLetters X).K)
        (starRingEnd (routeLetters X).K.K) (routeRail X) (routeTableSide X).table)
      ((routeDeco X p).words (respellState p)) ((routeDeco X p).prog (respellState p))
      (decoFinalW ((routeDatumAt X (routeTyping X)).routeExpansion (rangeSection (routeLetters X).K)
        (starRingEnd (routeLetters X).K.K) (routeRail X) (routeTableSide X).table) (routeTableSide X).NT
        (routeTable X (routeTyping X)) (routeDeco X p) hpos (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeRail X)
        (respellState p)) := by
  have laws := routeDeco_laws X hT hprobes typed hlabels hLC
  have hone := (routeRecipeDatum_laws X hT hprobes typed hlabels hLC).recipes.oneLetter
  have hws : ∀ a, (((routeDeco X p).prog (respellState p)).word a).map Prod.fst =
      ((routeDeco X p).words (respellState p)).word a := fun a => word_eraseDecorated _ a
  -- the entries of the island cores
  have hsl : ∀ l sh us vs e,
      routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel l = some (.sl sh) →
      (routeTableSide X).table l us vs = some e →
        ∃ F : Word, vs = F ++ (us ++ WordNode.dualWord F) ∧
          Expr.readLetters e = (F ++ WordNode.dualWord F).map (routeDatumAt X (routeTyping X)).lo := by
    intro l sh us vs e hk he
    rw [routeTableSide_table, RouteCoupons.routeCoreTable_of_some _ _ _ _ _ _ _ _ _ _ _ _ hk] at he
    exact coreAt_sl_letters (L := (routeLetters X).K) _ he
  have hdl : ∀ l sh us vs e,
      routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel l = some (.dl sh) →
      (routeTableSide X).table l us vs = some e →
        Expr.readLetters e = vs.flatMap fun y => [(routeDatumAt X (routeTyping X)).lo y,
          (routeDatumAt X (routeTyping X)).lo (dualLetter y), (routeDatumAt X (routeTyping X)).lo (dualLetter y),
          (routeDatumAt X (routeTyping X)).lo y] := by
    intro l sh us vs e hk he
    rw [routeTableSide_table, RouteCoupons.routeCoreTable_of_some _ _ _ _ _ _ _ _ _ _ _ _ hk] at he
    exact coreAt_dl_letters (L := (routeLetters X).K) _ he
  refine finalW_letters _ _ _ _ _ _ _ _ _ _ _ _ _ (respellState p) ?_
    (cupLetters_datumExpansionAt _ _ _ _) (capLettersRead_datumExpansionAt _ _ _ _) capN ?_
  · -- the runs of the ports
    refine runLettersRow_of_ribbons hws ((routeDeco X p).segsAt (respellState p))
      ((routeDeco X p).addrOf (respellState p)) _ fun q hq => ?_
    obtain ⟨v, hv, hqv⟩ := List.mem_flatMap.mp hq
    exact laws.ribbons v hv q hqv
  · -- the nodes of the state
    intro v hv
    refine nodeLetters (segsAt := (routeDeco X p).segsAt) (rdOf := ((routeDeco X p).resetFlags (routeTableSide X).NT))
      (carries := (routeCouponsAt X (routeTyping X)).routeCarries (rangeSection (routeLetters X).K)
        (starRingEnd (routeLetters X).K.K))
      (letterCup := letterCupOf (R := (routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
        (starRingEnd (routeLetters X).K.K)) (routeDatumAt X (routeTyping X)).lo
        (routeDatumAt X (routeTyping X)).lo_dual_datum) _ _ _ _ _ _ _ _ _ _ _
      (cupLetters_datumExpansionAt _ _ _ _) (capLettersRead_datumExpansionAt _ _ _ _) (respellState p) v
      (routeDeco_coupon X hT v hv) fun recipe hr => ?_
    obtain ⟨hW, hsrc, -⟩ := laws.owners v hv recipe hr
    refine ⟨recipeCapsRead_datumExpansionAt _ _ _ _ _ _ _ recipe, hW, hsrc, ?_⟩
    refine tablesLetters_of_triples _ _ _ _ _ _ _ _ recipe fun c hc _ msIn => ?_
    obtain ⟨hs, ht⟩ := recipeTriples_addresses recipe c hc
    exact lettersRead_routeTabVOf hpos _ _ _ _ _ _ (respellState p) v hws (routeTableSide X).transportTableShape
      (fun _ => rfl) hsl hdl (wordsOK_atom recipe hW c.2.1 hs) (wordsOK_atom recipe hW c.2.2 ht)
      (hone v hv recipe hr c.2.2 ht)
      (fun htl => by
        obtain ⟨Xs, μ, ν, -, hb⟩ := laws.transports v hv recipe hr c hc htl
        rw [hb]
        exact List.cons_ne_nil _ _)
      (fun sh hk => laws.strips v hv recipe hr c hc (by simp only [routeStripL, decide_eq_true_eq]; exact ⟨sh, hk⟩))
      msIn _ (by simp)

end Route

end SymPlGH.Record.Direct
