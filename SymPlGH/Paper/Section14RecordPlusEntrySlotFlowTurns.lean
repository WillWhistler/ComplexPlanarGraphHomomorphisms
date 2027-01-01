module

public import SymPlGH.Paper.Section14RecordPlusEntryDecoProgram
public import SymPlGH.Paper.Section14RecordPlusEntryDecoAppend
public import SymPlGH.Paper.Section14RecordPlusDatumData
public import SymPlGH.Even.Direct.Route.RouteOracleExt
public import SymPlGH.Even.Direct.Route.RouteSlotKinds
public import SymPlGH.Even.Direct.LetterFitBridge

/-!
# The oracle table of the walk on `D⁺` with read caps (Section 14.10, Lemma 14.47; Lemma 14.37)

In the expansion `D⁺` every cap is a read cap: it reads the dual of the word of its port and that word, then caps
them. The oracle table names, at every word node, the letters that its expansion reads (`wordTurnAt`):

* a cup reads the word of its port and its dual, a cap the dual of the word of its port and that word: a reference to
  the node of the port and to its dual, under the member of the offset; a port of one letter is read at a leaf of its
  own, appended to the decorated program (`wordExtras`);
* a transport entry (at the label `trL`) reads one letter, its new current, the first letter of its target: the
  leaf of its own;
* the other table entries (the crossings of the colours, which are summed and read nowhere) and the identities read
  nothing.

On the decorated program `Pd` of `ws` followed by these leaves the oracle table carries at every word node the
letters read by its expansion (`lettersReadAt_wordTurns`). At `D⁺` the leaves of the cups and caps are labelled by
the start of the run of their first letter, the leaf of a transport by the start of the run of its new current
(`Record.wordExtraLab`); the decorated
program is `Record.plusP0R`, the oracle table `Record.plusTurnsR`, and the oracle of the walk reads the expansion with
read caps (`plusOracleR`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## The oracle table with read caps -/

section Table

variable {L : ExactFieldPresentation} {R₀ : RecordDatum L} (ws : WordProgram)

/-- The letter of the leaf of its own of a word node: the first letter of the port of a cup or a cap, the first letter
of the target of a table entry. -/
def wordExtraLetter : CExpr R₀.signature → Letter
  | .cup q => (portWordAt ws (q.1, false)).headD (0, false)
  | .cap q => (portWordAt ws (q.1, false)).headD (0, false)
  | .table _ _ t => (portWordAt ws t).headD (0, false)
  | _ => (0, false)

/-- **The leaves of their own of the word nodes** of `c`, one at every offset, the leaf of the word node `e` labelled
`lab e`. -/
def wordExtras (lab : NodeLab R₀) (c : CExpr R₀.signature) : DecoProgram :=
  (wordNodesFrom c 0 0).map fun e => .letter (wordExtraLetter ws e.2.2, lab e)

/-- **The value of the oracle table at a word node** at the offset `off`, the member named by `off`: the port word and
its dual at a cup, the dual of the port word and the port word at a cap, the new current at a transport entry (the
label `trL`), nothing elsewhere. -/
def wordTurnAt (trL base off : ℕ) : CExpr R₀.signature → DecoSel R₀ ℕ
  | .cup q => cupSegs [(segNode ws base off q, q.2, off)]
  | .cap q => cupSegs [(segNode ws base off q, !q.2, off)]
  | .table l _ _ => if l = trL then .ref (base + off) off true else .lit []
  | _ => .lit []

/-- **The oracle table of an expression**: the value of every word node at its offset. -/
def wordTurns (trL base : ℕ) (c : CExpr R₀.signature) : List (ℕ × DecoSel R₀ ℕ) :=
  (wordNodesFrom c 0 0).map fun e => (e.1, wordTurnAt ws trL base e.1 e.2.2)

theorem lookup_wordTurns (trL base : ℕ) (c : CExpr R₀.signature) {e : ℕ × ℕ × CExpr R₀.signature}
    (he : e ∈ wordNodesFrom c 0 0) :
    (wordTurns ws trL base c).lookup e.1 = some (wordTurnAt ws trL base e.1 e.2.2) := by
  have hnd : ((wordNodesFrom c 0 0).map Prod.fst).Nodup := by
    rw [offsets_wordNodesFrom]; exact List.nodup_range'
  exact lookup_map_of_mem (fun x : ℕ × ℕ × CExpr R₀.signature => wordTurnAt ws trL base x.1 x.2.2) _ hnd he

variable {ws}

/-- **The word of the leaf of its own** of the word node at an offset. -/
theorem word_wordExtras (Pd : DecoProgram) (lab : NodeLab R₀) (c : CExpr R₀.signature)
    {e : ℕ × ℕ × CExpr R₀.signature} (he : e ∈ wordNodesFrom c 0 0) :
    ((Pd ++ wordExtras ws lab c).word (Pd.length + e.1)).map Prod.fst = [wordExtraLetter ws e.2.2] := by
  obtain ⟨hl, hg⟩ := getElem_wordNodesFrom c he
  have h : (Pd ++ wordExtras ws lab c)[Pd.length + e.1]? = some (.letter (wordExtraLetter ws e.2.2, lab e)) := by
    rw [List.getElem?_append_right (by omega), show Pd.length + e.1 - Pd.length = e.1 by omega]
    unfold wordExtras
    rw [List.getElem?_map, List.getElem?_eq_getElem hl, hg]
    rfl
  rw [word_letter_at _ _ _ h]
  rfl

/-- **The words of the nodes of the decorated program** of `ws` are kept by the leaves appended to it. -/
theorem word_wordExtras_left (Pd : DecoProgram) (lab : NodeLab R₀) (c : CExpr R₀.signature)
    (hPd : eraseDecorated Pd = ws) {i : ℕ} (hi : i < ws.length) :
    ((Pd ++ wordExtras ws lab c).word i).map Prod.fst = ws.word i := by
  have hl : ws.length = Pd.length := by rw [← hPd]; simp [eraseDecorated]
  rw [DecoProgram.word_append _ _ (by omega), word_eraseDecorated, hPd]

/-- **The node read at a cup or a cap has the word of its port node**: the leaf of its own at a port of one letter
on a literal letter node (whose letter is the first letter of the port), the node of the port otherwise. -/
theorem word_segNode (Pd : DecoProgram) (lab : NodeLab R₀) (c : CExpr R₀.signature) (hPd : eraseDecorated Pd = ws)
    {e : ℕ × ℕ × CExpr R₀.signature} (he : e ∈ wordNodesFrom c 0 0) {q : ℕ × Bool}
    (hx : wordExtraLetter ws e.2.2 = (portWordAt ws (q.1, false)).headD (0, false)) (hql : q.1 < ws.length) :
    ((Pd ++ wordExtras ws lab c).word (segNode ws Pd.length e.1 q)).map Prod.fst = ws.word q.1 := by
  unfold segNode
  split_ifs with h1
  · rw [word_wordExtras Pd lab c he, hx]
    simp only [portWordAt, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨a, ha⟩ : ∃ a, ws.word q.1 = [a] := by
      rcases hw : ws.word q.1 with _ | ⟨a, _ | ⟨b, w⟩⟩
      · rw [hw] at h1; simp at h1
      · exact ⟨a, rfl⟩
      · rw [hw] at h1; simp at h1
    rw [ha]; rfl
  · exact word_wordExtras_left Pd lab c hPd hql

variable (X : CompressedExpansion R₀.signature)
  {letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)]}
  {letterCap : ∀ a : Letter, OExpr R₀.signature [X.letterOf (dualLetter a), X.letterOf a] []}

/-- **At a cup the oracle table names the word of the port and its dual**, the letters that the read cup reads. -/
theorem lettersRead_wordTurnAt_cup (trL : ℕ) (hcupX : ∀ w, X.cup w = some (readCup X.letterOf letterCup w))
    (hcup_r : ∀ a, readSlots (letterCup a) = []) (Pd : DecoProgram) (lab : NodeLab R₀) (c : CExpr R₀.signature)
    (hPd : eraseDecorated Pd = ws) {e : ℕ × ℕ × CExpr R₀.signature} (he : e ∈ wordNodesFrom c 0 0)
    {q : ℕ × Bool} (hq : e.2.2 = .cup q) (hql : q.1 < ws.length) :
    LettersRead X (eraseDecorated (Pd ++ wordExtras ws lab c)) (Pd ++ wordExtras ws lab c) (.cup q)
      (wordTurnAt ws trL Pd.length e.1 (.cup q)) := by
  intro E ps hE
  have hpw : portWordAt (eraseDecorated (Pd ++ wordExtras ws lab c)) q = portWordAt ws q := by
    rw [eraseDecorated_append, hPd]
    exact portWordAt_append ws _ hql
  simp only [CExpr.expandVars, hcupX, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hE
  obtain ⟨rfl, -⟩ := hE
  have hW := word_segNode Pd lab c hPd he (by rw [hq]; rfl) hql
  simp only [wordTurnAt]
  rw [decoSelLetters_cupSegs_one X.letterOf _ _ _ _ hW]
  show _ = Expr.readLetters (wordCup X.letterOf letterCup _) ++ Expr.readLetters (readsOn _)
  rw [readLetters_eq_nil (readSlots_wordCup_of hcup_r _), readLetters_readsOn, List.nil_append, hpw]
  cases hb : q.2 <;> simp [portWordAt, hb]

/-- **At a cap the oracle table names the dual of the word of the port and that word**, the letters that the read
cap reads, when every cap is a read cap. -/
theorem lettersRead_wordTurnAt_cap (trL : ℕ) (hcapX : ∀ w, X.cap w = some (wordCapAt X.letterOf letterCap (fun _ => false) w))
    (hcapR : ∀ a, readSlots (letterCap a) = []) (Pd : DecoProgram) (lab : NodeLab R₀) (c : CExpr R₀.signature)
    (hPd : eraseDecorated Pd = ws) {e : ℕ × ℕ × CExpr R₀.signature} (he : e ∈ wordNodesFrom c 0 0)
    {q : ℕ × Bool} (hq : e.2.2 = .cap q) (hql : q.1 < ws.length) :
    LettersRead X (eraseDecorated (Pd ++ wordExtras ws lab c)) (Pd ++ wordExtras ws lab c) (.cap q)
      (wordTurnAt ws trL Pd.length e.1 (.cap q)) := by
  intro E ps hE
  have hpw : portWordAt (eraseDecorated (Pd ++ wordExtras ws lab c)) q = portWordAt ws q := by
    rw [eraseDecorated_append, hPd]
    exact portWordAt_append ws _ hql
  simp only [CExpr.expandVars, hcapX, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hE
  obtain ⟨rfl, -⟩ := hE
  have hW := word_segNode Pd lab c hPd he (by rw [hq]; rfl) hql
  have hr : railWord (fun _ => false) (portWordAt (eraseDecorated (Pd ++ wordExtras ws lab c)) q) = false := by
    unfold railWord
    cases portWordAt (eraseDecorated (Pd ++ wordExtras ws lab c)) q <;> simp
  simp only [wordTurnAt]
  rw [decoSelLetters_cupSegs_one X.letterOf _ _ _ _ hW]
  show _ = Expr.readLetters (wordCapAt X.letterOf letterCap (fun _ => false) _)
  rw [wordCapAt_of_not_railWord hr]
  show _ = Expr.readLetters (readsOn _) ++ Expr.readLetters (wordCap X.letterOf letterCap _)
  rw [readLetters_eq_nil (readSlots_wordCap_of hcapR _), readLetters_readsOn, List.append_nil, hpw]
  cases hb : q.2 <;> simp [portWordAt, hb, dualWord_dualWord]

/-- **At an identity the oracle table names no letter**, as the identity reads none. -/
theorem lettersRead_wordTurnAt_identity (trL : ℕ) (Pd : DecoProgram) (lab : NodeLab R₀) (c : CExpr R₀.signature) (off : ℕ)
    (q : ℕ × Bool) :
    LettersRead X (eraseDecorated (Pd ++ wordExtras ws lab c)) (Pd ++ wordExtras ws lab c) (.identity q)
      (wordTurnAt ws trL Pd.length off (.identity q)) := by
  intro E ps hE
  simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at hE
  obtain ⟨rfl, -⟩ := hE
  rfl

/-- **At a transport entry the oracle table names its new current**, when the expansion of the entry reads that
letter, **and at the other table entries nothing**, when their expansions read none. -/
theorem lettersRead_wordTurnAt_table (trL : ℕ) (Pd : DecoProgram) (lab : NodeLab R₀) (c : CExpr R₀.signature)
    (hPd : eraseDecorated Pd = ws) {e : ℕ × ℕ × CExpr R₀.signature} (he : e ∈ wordNodesFrom c 0 0)
    {l : ℕ} {s t : ℕ × Bool} (hJ : e.2.2 = .table l s t) (hsl : s.1 < ws.length) (htl : t.1 < ws.length)
    (htab : ∀ (E : Σ u v, OExpr R₀.signature u v) (ps : List ℕ),
      CExpr.expandVars X ws (.table l s t) = some (E, ps) →
        Expr.readLetters E.2.2 = if l = trL then [X.letterOf ((portWordAt ws t).headD (0, false))] else []) :
    LettersRead X (eraseDecorated (Pd ++ wordExtras ws lab c)) (Pd ++ wordExtras ws lab c) (.table l s t)
      (wordTurnAt ws trL Pd.length e.1 (.table l s t)) := by
  intro E ps hE
  have hE' : CExpr.expandVars X ws (.table l s t) = some (E, ps) := by
    rw [← hE, eraseDecorated_append, hPd]
    exact (expandVars_append X ws _ (.table l s t) ⟨hsl, htl⟩).symm
  rw [htab E ps hE']
  by_cases hl : l = trL
  · simp only [wordTurnAt, hl, ↓reduceIte, decoSelLetters_ref]
    rw [word_wordExtras Pd lab c he, hJ]
    rfl
  · simp only [wordTurnAt, hl, ↓reduceIte]
    rfl

/-- **The oracle table carries at every word node the letters read by its expansion**, when the ports
of the expression stand at nodes of `ws`, the cups are read cups, the caps read caps, the transport entries read their
new currents and the other table entries read no letter. -/
theorem lettersReadAt_wordTurns (trL : ℕ) (hcupX : ∀ w, X.cup w = some (readCup X.letterOf letterCup w))
    (hcup_r : ∀ a, readSlots (letterCup a) = [])
    (hcapX : ∀ w, X.cap w = some (wordCapAt X.letterOf letterCap (fun _ => false) w))
    (hcapR : ∀ a, readSlots (letterCap a) = []) (Pd : DecoProgram) (lab : NodeLab R₀) (c : CExpr R₀.signature)
    (hPd : eraseDecorated Pd = ws) (hports : c.PortsBelow ws.length)
    (htab : ∀ l s t, ∀ (E : Σ u v, OExpr R₀.signature u v) (ps : List ℕ),
      CExpr.expandVars X ws (.table l s t) = some (E, ps) →
        Expr.readLetters E.2.2 = if l = trL then [X.letterOf ((portWordAt ws t).headD (0, false))] else []) :
    LettersReadAt X (eraseDecorated (Pd ++ wordExtras ws lab c)) (Pd ++ wordExtras ws lab c)
      (fun k => ((wordTurns ws trL Pd.length c).lookup k).getD (.lit [])) c 0 := by
  apply shapesAt_of_wordNodes _ c 0 0
  intro e he
  show LettersRead X _ _ e.2.2 (((wordTurns ws trL Pd.length c).lookup e.1).getD (.lit []))
  rw [lookup_wordTurns ws trL Pd.length c he, Option.getD_some]
  have hp := portsBelow_of_mem_wordNodes ws.length c 0 0 hports e he
  rcases isWord_of_mem_wordNodes c 0 0 e he with ⟨l, s, t, hJ⟩ | ⟨q, hJ⟩ | ⟨q, hJ⟩ | ⟨q, hJ⟩ <;> rw [hJ] at hp ⊢
  · exact lettersRead_wordTurnAt_table X trL Pd lab c hPd he hJ hp.1 hp.2 (htab l s t)
  · exact lettersRead_wordTurnAt_identity X trL Pd lab c e.1 q
  · exact lettersRead_wordTurnAt_cup X trL hcupX hcup_r Pd lab c hPd he hJ hp
  · exact lettersRead_wordTurnAt_cap X trL hcapX hcapR Pd lab c hPd he hJ hp

/-- **The oracle table refers to one letter at every table node.** -/
theorem refsOneLetter_wordTurnAt (trL : ℕ) (Pd : DecoProgram) (lab : NodeLab R₀) (c : CExpr R₀.signature)
    {e : ℕ × ℕ × CExpr R₀.signature} (he : e ∈ wordNodesFrom c 0 0) (l : ℕ) (s t : ℕ × Bool) :
    RefsOneLetter (R₀ := R₀) (Pd ++ wordExtras ws lab c) (wordTurnAt ws trL Pd.length e.1 (.table l s t)) := by
  by_cases hl : l = trL
  · simp only [wordTurnAt, hl, ↓reduceIte]
    show (decoWordAt (Pd ++ wordExtras ws lab c) (Pd.length + e.1) true).length ≤ 1
    have h := congrArg List.length (word_wordExtras (ws := ws) Pd lab c he)
    simp only [List.length_map, List.length_singleton] at h
    simp [decoWordAt, h]
  · simp only [wordTurnAt, hl, ↓reduceIte]
    trivial

/-- **The oracle table refers to one letter at every table node**, read at every right lift. -/
theorem hone_wordTurns {R₀' RT' : RecordDatum L} {H : Type} [Group H]
    (T' : LiftedLetters RT' R₀'.letters H) (X' : CompressedExpansion R₀'.signature) (ws ws' : WordProgram)
    (trL : ℕ) (Pd : DecoProgram) (lab : NodeLab R₀') (c : CExpr R₀'.signature) (ρ : H) :
    WordNodesFit T' X' ws' (fun _ J off => ∀ l s t, J = .table l s t →
      RefsOneLetter (Pd ++ wordExtras ws lab c) (((wordTurns ws trL Pd.length c).lookup off).getD (.lit [])))
      ρ c 0 := by
  apply wordNodesFit_of_shapesAt T' X' ws' _ ρ c 0
  apply shapesAt_of_wordNodes _ c 0 0
  intro e he l s t hJ
  rw [lookup_wordTurns ws trL Pd.length c he, Option.getD_some, hJ]
  exact refsOneLetter_wordTurnAt (ws := ws) trL Pd lab c he l s t

end Table

/-! ## The decorated program and the oracle table of `D⁺` -/

section Record

variable {P : PlusData} (Cat : PlusCatalogue P) (wl : ℕ → Word) (K : RecordKit)

/-- **The labels of the leaves of their own of the word nodes** of `D⁺`: the label of the start found for the letter
of the leaf (`Record.extraSeed`), the variable of a reader (`Record.startLabel`). -/
def Record.wordExtraLab (r : Record) (e : ℕ × ℕ × CExpr P.R.signature) : ℕ × ℕ :=
  (Record.startLabel Cat K r ((Record.extraSeed Cat K r e).getD (0, 0)), 0)

/-- **The decorated program of the walk on the expansion of a closed record**, with leaves of their own for the cups
and the caps. -/
def Record.plusP0R (r : Record) : DecoProgram :=
  Record.plusDecoProgram Cat wl K r ++
    wordExtras (Cat.plusProgram r.program) (Record.wordExtraLab Cat K r) (Record.plusD Cat K r)

/-- **The oracle table of the walk on the expansion of a closed record**, with read caps. -/
def Record.plusTurnsR (r : Record) : List (ℕ × DecoSel P.R ℕ) :=
  wordTurns (Cat.plusProgram r.program) Cat.transLabel (Record.plusDecoProgram Cat wl K r).length
    (Record.plusD Cat K r)

theorem eraseDecorated_plusP0R (r : Record) (hflat : Cat.flat r.program = flatD wl r.program) :
    eraseDecorated (Record.plusP0R Cat wl K r) = Cat.plusProgram r.program ++
      (wordExtras (Cat.plusProgram r.program) (Record.wordExtraLab Cat K r) (Record.plusD Cat K r)).mapIdx
        fun k n => n.eraseAt (k + (Record.plusDecoProgram Cat wl K r).length) := by
  unfold Record.plusP0R
  rw [eraseDecorated_append, eraseDecorated_recordPlusDeco Cat wl K r hflat]

/-- **The expansion `D⁺` read over the decorated program of its walk is the expansion `D⁺`** (the field `hexp`). -/
theorem expandVars_plusP0R (r : Record) (hflat : Cat.flat r.program = flatD wl r.program) (hwt : r.WellTyped K)
    (hcov : r.Covered Cat K) :
    CExpr.expandVars P.X (eraseDecorated (Record.plusP0R Cat wl K r)) (Record.plusD Cat K r) =
      CExpr.expandVars P.X (Record.plusWith Cat (Record.runStarts Cat K r) K r).1 (Record.plusD Cat K r) := by
  rw [eraseDecorated_plusP0R Cat wl K r hflat]
  exact expandVars_append P.X _ _ _ (Record.plusWith_portsBelow Cat _ K r hwt hcov)

end Record

end SymPlGH.Paper.Section14Record
