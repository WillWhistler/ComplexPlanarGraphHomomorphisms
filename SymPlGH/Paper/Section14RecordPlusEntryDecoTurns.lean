module

public import SymPlGH.Paper.Section14RecordPlusEntryDecoAppend
public import SymPlGH.Paper.Section14RecordPlusRuns
public import SymPlGH.Paper.Section14RecordPlusEntryDecoFlat
public import SymPlGH.Even.Direct.LetterFitBridge
public import SymPlGH.Even.Direct.Lifted.LiftedCupCapRoute

/-!
# The oracle table of the walk on the expansion `D⁺` (Section 14.10, Lemma 14.47)

The word nodes of a compressed expression are numbered by their offsets, from the left (`wordNodesFrom`, with the
number of the leaf of each). The oracle table names, at every word node, the letters that its expansion reads
(`turnAt`):

* a cup on a port reads the word of its port and its dual: the reference to the node of the port and to its dual,
  under the member of the offset; a port of one letter is read at a leaf of its own, appended to the decorated
  program (`extrasOf`), labelled by the run of its letter;
* a table entry reads one letter, the colour at the end of its source: the leaf of its own;
* a cap, an identity read nothing.

The decorated program is a decorated program `Pd` of the program `ws` followed by these leaves. On it the oracle
table carries at every word node the letters read by its expansion (`lettersReadAt_turnsOf`), when the expressions of
the caps and identities read nothing and those of the tables read the colour at the end of their source.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R₀ : RecordDatum L}

/-! ## The word nodes -/

section Nodes

variable {n : ℕ} {S : CouponSignature n}

/-- **The word nodes of an expression** with their offsets and the numbers of their leaves, from the offset `off` and
the leaf `o`. -/
def wordNodesFrom : CExpr S → ℕ → ℕ → List (ℕ × ℕ × CExpr S)
  | .comp f g, off, o => wordNodesFrom f off o ++ wordNodesFrom g (off + nWord f) (o + leafCount f)
  | .tensor f g, off, o => wordNodesFrom f off o ++ wordNodesFrom g (off + nWord f) (o + leafCount f)
  | .table l s t, off, o => [(off, o, .table l s t)]
  | .identity q, off, o => [(off, o, .identity q)]
  | .cup q, off, o => [(off, o, .cup q)]
  | .cap q, off, o => [(off, o, .cap q)]
  | _, _, _ => []

/-- **The offsets of the word nodes are consecutive.** -/
theorem offsets_wordNodesFrom : ∀ (c : CExpr S) (off o : ℕ),
    (wordNodesFrom c off o).map Prod.fst = List.range' off (nWord c)
  | .comp f g, off, o => by
      simp only [wordNodesFrom, List.map_append, offsets_wordNodesFrom f, offsets_wordNodesFrom g, nWord]
      have h := List.range'_append (s := off) (m := nWord f) (n := nWord g) (step := 1)
      simp only [Nat.one_mul] at h
      exact h
  | .tensor f g, off, o => by
      simp only [wordNodesFrom, List.map_append, offsets_wordNodesFrom f, offsets_wordNodesFrom g, nWord]
      have h := List.range'_append (s := off) (m := nWord f) (n := nWord g) (step := 1)
      simp only [Nat.one_mul] at h
      exact h
  | .table _ _ _, _, _ => rfl
  | .identity _, _, _ => rfl
  | .cup _, _, _ => rfl
  | .cap _, _, _ => rfl
  | .occ _, _, _ => rfl
  | .read _, _, _ => rfl
  | .select _, _, _ => rfl

/-- **A condition at every listed word node holds at every word node.** -/
theorem shapesAt_of_wordNodes {R : RecordDatum L} (Q : CExpr R.signature → ℕ → Prop) :
    ∀ (c : CExpr R.signature) (off o : ℕ), (∀ e ∈ wordNodesFrom c off o, Q e.2.2 e.1) → ShapesAt Q c off
  | .comp f g, off, o, h => ⟨shapesAt_of_wordNodes Q f off o fun e he => h e (List.mem_append_left _ he),
      shapesAt_of_wordNodes Q g _ _ fun e he => h e (List.mem_append_right _ he)⟩
  | .tensor f g, off, o, h => ⟨shapesAt_of_wordNodes Q f off o fun e he => h e (List.mem_append_left _ he),
      shapesAt_of_wordNodes Q g _ _ fun e he => h e (List.mem_append_right _ he)⟩
  | .table _ _ _, _, _, h => h _ (List.mem_singleton_self _)
  | .identity _, _, _, h => h _ (List.mem_singleton_self _)
  | .cup _, _, _, h => h _ (List.mem_singleton_self _)
  | .cap _, _, _, h => h _ (List.mem_singleton_self _)
  | .occ _, _, _, _ => trivial
  | .read _, _, _, _ => trivial
  | .select _, _, _, _ => trivial

/-- The word nodes of an expression have offsets below the offset plus their number. -/
theorem lt_of_mem_wordNodesFrom (c : CExpr S) (off o : ℕ) {e : ℕ × ℕ × CExpr S} (he : e ∈ wordNodesFrom c off o) :
    off ≤ e.1 ∧ e.1 < off + nWord c := by
  have h : e.1 ∈ (wordNodesFrom c off o).map Prod.fst := List.mem_map_of_mem he
  rw [offsets_wordNodesFrom, List.mem_range'_1] at h
  exact h

/-- **The word node at an offset** is the entry of its offset. -/
theorem getElem_wordNodesFrom (c : CExpr S) {e : ℕ × ℕ × CExpr S} (he : e ∈ wordNodesFrom c 0 0) :
    ∃ h : e.1 < (wordNodesFrom c 0 0).length, (wordNodesFrom c 0 0)[e.1] = e := by
  have hnd : ((wordNodesFrom c 0 0).map Prod.fst).Nodup := by
    rw [offsets_wordNodesFrom]; exact List.nodup_range'
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
  have hfi : ((wordNodesFrom c 0 0).map Prod.fst)[i]'(by simpa using hi) = i := by
    simp only [offsets_wordNodesFrom, List.getElem_range']; omega
  simp only [List.getElem_map] at hfi
  refine ⟨by rw [hfi]; exact hi, ?_⟩
  simp only [hfi]

end Nodes

/-! ## The oracle table -/

/-- A labelling of the word nodes `(offset, leaf, node)` of an expression. -/
abbrev NodeLab (R : RecordDatum L) : Type := ℕ × ℕ × CExpr R.signature → ℕ × ℕ

variable (ws : WordProgram)

/-- The letter of the leaf of its own of a word node: the letter of the port of a cup, the colour at the end of the
source of a table entry. -/
def extraLetter : CExpr R₀.signature → Letter
  | .cup q => (portWordAt ws (q.1, false)).headD (0, false)
  | .table _ s _ => (portWordAt ws s).getLastD (0, false)
  | _ => (0, false)

/-- **The leaves of their own of the word nodes** of `c`, one at every offset, the leaf of the word node `e` labelled
`lab e`. -/
def extrasOf (lab : NodeLab R₀) (c : CExpr R₀.signature) : DecoProgram :=
  (wordNodesFrom c 0 0).map fun e => .letter (extraLetter ws e.2.2, lab e)

/-- **A literal letter node**, as a test: the node is a letter of the program, not a spelling of one. -/
def isLitNode (n : ℕ) : Bool :=
  match ws.getD n .empty with
  | .letter _ _ => true
  | _ => false

/-- **The node read at a cup on a port** at the offset `off`, the leaves of their own appended at `base`: the leaf of
its own at a port on a literal letter node (of one letter), the node of the port otherwise. -/
def segNode (base off : ℕ) (q : ℕ × Bool) : ℕ :=
  if isLitNode ws q.1 = true ∧ (ws.word q.1).length = 1 then base + off else q.1

/-- **The value of the oracle table at a word node** at the offset `off`, the member named by `off`. -/
def turnAt (base off : ℕ) : CExpr R₀.signature → DecoSel R₀ ℕ
  | .cup q => cupSegs [(segNode ws base off q, q.2, off)]
  | .table _ _ _ => .ref (base + off) off true
  | _ => .lit []

/-- **The oracle table of an expression**: the value of every word node at its offset. -/
def turnsOf (base : ℕ) (c : CExpr R₀.signature) : List (ℕ × DecoSel R₀ ℕ) :=
  (wordNodesFrom c 0 0).map fun e => (e.1, turnAt ws base e.1 e.2.2)

theorem lookup_map_of_mem {α β : Type} (f : ℕ × α → β) : ∀ (l : List (ℕ × α)) {e : ℕ × α}, (l.map Prod.fst).Nodup →
    e ∈ l → (l.map fun x => (x.1, f x)).lookup e.1 = some (f e)
  | [], _, _, he => absurd he List.not_mem_nil
  | a :: l, e, hnd, he => by
      simp only [List.map_cons, List.lookup_cons]
      rcases List.mem_cons.mp he with h | h
      · subst h; simp
      · have hne : a.1 ≠ e.1 := by
          intro hae
          simp only [List.map_cons, List.nodup_cons] at hnd
          exact hnd.1 (hae ▸ List.mem_map_of_mem h)
        have : (e.1 == a.1) = false := by simpa using fun h' => hne h'.symm
        rw [this]
        exact lookup_map_of_mem f l (List.nodup_cons.mp hnd).2 h

theorem lookup_turnsOf (base : ℕ) (c : CExpr R₀.signature) {e : ℕ × ℕ × CExpr R₀.signature}
    (he : e ∈ wordNodesFrom c 0 0) : (turnsOf ws base c).lookup e.1 = some (turnAt ws base e.1 e.2.2) := by
  have hnd : ((wordNodesFrom c 0 0).map Prod.fst).Nodup := by
    rw [offsets_wordNodesFrom]; exact List.nodup_range'
  exact lookup_map_of_mem (fun x : ℕ × ℕ × CExpr R₀.signature => turnAt ws base x.1 x.2.2) _ hnd he

/-! ## The words of the decorated program with its leaves -/

theorem word_letter_at (ps : DecoProgram) (i : ℕ) (p : Letter × (ℕ × ℕ)) (h : ps[i]? = some (.letter p)) :
    ps.word i = [(p.1, p.2, [])] := by
  have hi : i < ps.length := by
    by_contra hc; rw [List.getElem?_eq_none (by omega)] at h; cases h
  have hsplit : ps = List.take i ps ++ [DecoNode.letter p] ++ List.drop (i + 1) ps := by
    conv_lhs => rw [← List.take_append_drop i ps]
    rw [List.append_assoc]
    congr 1
    rw [List.drop_eq_getElem_cons hi]
    simp only [List.getElem?_eq_getElem hi, Option.some.injEq] at h
    rw [h]; rfl
  have hl : (List.take i ps).length = i := by simp; omega
  have hp := DecoProgram.word_push (List.take i ps) (.letter p)
  rw [hl] at hp
  rw [hsplit, DecoProgram.word_append _ _ (by simp [hl]), hp]
  rfl

variable {ws}

/-- **The word of the leaf of its own** of the word node at an offset. -/
theorem word_extras (Pd : DecoProgram) (lab : NodeLab R₀) (c : CExpr R₀.signature)
    {e : ℕ × ℕ × CExpr R₀.signature} (he : e ∈ wordNodesFrom c 0 0) :
    ((Pd ++ extrasOf ws lab c).word (Pd.length + e.1)).map Prod.fst = [extraLetter ws e.2.2] := by
  obtain ⟨hl, hg⟩ := getElem_wordNodesFrom c he
  have h : (Pd ++ extrasOf ws lab c)[Pd.length + e.1]? = some (.letter (extraLetter ws e.2.2, lab e)) := by
    rw [List.getElem?_append_right (by omega), show Pd.length + e.1 - Pd.length = e.1 by omega]
    unfold extrasOf
    rw [List.getElem?_map, List.getElem?_eq_getElem hl, hg]
    rfl
  rw [word_letter_at _ _ _ h]
  rfl

/-- **The words of the nodes of the decorated program** of `ws` are kept by the leaves appended to it. -/
theorem word_extras_left (Pd : DecoProgram) (lab : NodeLab R₀) (c : CExpr R₀.signature)
    (hPd : eraseDecorated Pd = ws) {i : ℕ} (hi : i < ws.length) :
    ((Pd ++ extrasOf ws lab c).word i).map Prod.fst = ws.word i := by
  have hl : ws.length = Pd.length := by rw [← hPd]; simp [eraseDecorated]
  rw [DecoProgram.word_append _ _ (by omega), word_eraseDecorated, hPd]

theorem fst_decoWordAt (P : DecoProgram) (j : ℕ) (b : Bool) :
    (decoWordAt P j b).map Prod.fst =
      if b then (P.word j).map Prod.fst else WordNode.dualWord ((P.word j).map Prod.fst) := by
  cases b
  · simp only [decoWordAt, Bool.false_eq_true, ↓reduceIte]
    exact plain_dual _
  · rfl

/-! ## The letters read at the word nodes -/

theorem decoSelLetters_ref (lo : Letter → Fin R₀.letters) (P : DecoProgram) (j m : ℕ) (b : Bool) :
    decoSelLetters lo P (DecoSel.ref j m b : DecoSel R₀ ℕ) =
      (if b then (P.word j).map Prod.fst else WordNode.dualWord ((P.word j).map Prod.fst)).map lo := by
  simp only [decoSelLetters, fst_decoWordAt]

theorem decoSelLetters_cupSegs_one (lo : Letter → Fin R₀.letters) (P : DecoProgram) (j m : ℕ) (b : Bool)
    {W : Word} (hW : (P.word j).map Prod.fst = W) :
    decoSelLetters lo P (cupSegs [(j, b, m)] : DecoSel R₀ ℕ) =
      ((if b then WordNode.dualWord W else W) ++ WordNode.dualWord (if b then WordNode.dualWord W else W)).map lo := by
  simp only [cupSegs, List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.singleton_append, DecoSel.catAll, decoSelLetters, List.append_nil, List.map_append]
  rw [fst_decoWordAt, fst_decoWordAt, hW]
  cases b <;> simp [dualWord_dualWord]

variable (X : CompressedExpansion R₀.signature)
  {letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)]}

/-- **At a cup on a port of `ws` the oracle table names the word of the port and its dual**, the letters that the
read cup reads. -/
theorem lettersRead_cup (hcupX : ∀ w, X.cup w = some (readCup X.letterOf letterCup w))
    (hcup_r : ∀ a, readSlots (letterCup a) = []) (Pd : DecoProgram) (lab : NodeLab R₀) (c : CExpr R₀.signature)
    (hPd : eraseDecorated Pd = ws) {e : ℕ × ℕ × CExpr R₀.signature} (he : e ∈ wordNodesFrom c 0 0)
    {q : ℕ × Bool} (hq : e.2.2 = .cup q) (hql : q.1 < ws.length) :
    LettersRead X (eraseDecorated (Pd ++ extrasOf ws lab c)) (Pd ++ extrasOf ws lab c) (.cup q)
      (turnAt ws Pd.length e.1 (.cup q)) := by
  intro E ps hE
  have hpw : portWordAt (eraseDecorated (Pd ++ extrasOf ws lab c)) q = portWordAt ws q := by
    rw [eraseDecorated_append, hPd]
    exact portWordAt_append ws _ hql
  simp only [CExpr.expandVars, hcupX, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hE
  obtain ⟨rfl, -⟩ := hE
  have hW : ((Pd ++ extrasOf ws lab c).word (segNode ws Pd.length e.1 q)).map Prod.fst = ws.word q.1 := by
    unfold segNode
    split_ifs with h1
    · rw [word_extras Pd lab c he, hq]
      simp only [extraLetter, portWordAt, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨a, ha⟩ : ∃ a, ws.word q.1 = [a] := by
        rcases hw : ws.word q.1 with _ | ⟨a, _ | ⟨b, w⟩⟩
        · rw [hw] at h1; simp at h1
        · exact ⟨a, rfl⟩
        · rw [hw] at h1; simp at h1
      rw [ha]; rfl
    · exact word_extras_left Pd lab c hPd hql
  simp only [turnAt]
  rw [decoSelLetters_cupSegs_one X.letterOf _ _ _ _ hW]
  show _ = Expr.readLetters (wordCup X.letterOf letterCup _) ++ Expr.readLetters (readsOn _)
  rw [readLetters_eq_nil (readSlots_wordCup_of hcup_r _), readLetters_readsOn, List.nil_append, hpw]
  cases hb : q.2 <;> simp [portWordAt, hb]

/-- **The ports of a word node of an expression stand where those of the expression do.** -/
theorem portsBelow_of_mem_wordNodes {n : ℕ} {S : CouponSignature n} (m : ℕ) :
    ∀ (c : CExpr S) (off o : ℕ), c.PortsBelow m → ∀ e ∈ wordNodesFrom c off o, e.2.2.PortsBelow m
  | .comp f g, off, o, h, e, he => by
      rcases List.mem_append.mp he with he | he
      · exact portsBelow_of_mem_wordNodes m f _ _ h.1 e he
      · exact portsBelow_of_mem_wordNodes m g _ _ h.2 e he
  | .tensor f g, off, o, h, e, he => by
      rcases List.mem_append.mp he with he | he
      · exact portsBelow_of_mem_wordNodes m f _ _ h.1 e he
      · exact portsBelow_of_mem_wordNodes m g _ _ h.2 e he
  | .table _ _ _, _, _, h, e, he => by rw [List.mem_singleton.mp he]; exact h
  | .identity _, _, _, h, e, he => by rw [List.mem_singleton.mp he]; exact h
  | .cup _, _, _, h, e, he => by rw [List.mem_singleton.mp he]; exact h
  | .cap _, _, _, h, e, he => by rw [List.mem_singleton.mp he]; exact h
  | .occ _, _, _, _, e, he => absurd he List.not_mem_nil
  | .read _, _, _, _, e, he => absurd he List.not_mem_nil
  | .select _, _, _, _, e, he => absurd he List.not_mem_nil

/-- The nodes of `wordNodesFrom` are word nodes. -/
theorem isWord_of_mem_wordNodes {n : ℕ} {S : CouponSignature n} :
    ∀ (c : CExpr S) (off o : ℕ), ∀ e ∈ wordNodesFrom c off o,
      (∃ l s t, e.2.2 = .table l s t) ∨ (∃ q, e.2.2 = .identity q) ∨ (∃ q, e.2.2 = .cup q) ∨ (∃ q, e.2.2 = .cap q)
  | .comp f g, off, o, e, he => by
      rcases List.mem_append.mp he with he | he
      · exact isWord_of_mem_wordNodes f _ _ e he
      · exact isWord_of_mem_wordNodes g _ _ e he
  | .tensor f g, off, o, e, he => by
      rcases List.mem_append.mp he with he | he
      · exact isWord_of_mem_wordNodes f _ _ e he
      · exact isWord_of_mem_wordNodes g _ _ e he
  | .table l s t, _, _, e, he => by rw [List.mem_singleton.mp he]; exact Or.inl ⟨l, s, t, rfl⟩
  | .identity q, _, _, e, he => by rw [List.mem_singleton.mp he]; exact Or.inr (Or.inl ⟨q, rfl⟩)
  | .cup q, _, _, e, he => by rw [List.mem_singleton.mp he]; exact Or.inr (Or.inr (Or.inl ⟨q, rfl⟩))
  | .cap q, _, _, e, he => by rw [List.mem_singleton.mp he]; exact Or.inr (Or.inr (Or.inr ⟨q, rfl⟩))
  | .occ _, _, _, e, he => absurd he List.not_mem_nil
  | .read _, _, _, e, he => absurd he List.not_mem_nil
  | .select _, _, _, e, he => absurd he List.not_mem_nil

/-- **At an identity the oracle table names no letter**, as the identity reads none. -/
theorem lettersRead_identity (Pd : DecoProgram) (lab : NodeLab R₀) (c : CExpr R₀.signature) (off : ℕ)
    (q : ℕ × Bool) :
    LettersRead X (eraseDecorated (Pd ++ extrasOf ws lab c)) (Pd ++ extrasOf ws lab c) (.identity q)
      (turnAt ws Pd.length off (.identity q)) := by
  intro E ps hE
  simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at hE
  obtain ⟨rfl, -⟩ := hE
  rfl

variable {letterCap : ∀ a : Letter, OExpr R₀.signature [X.letterOf (dualLetter a), X.letterOf a] []}

/-- **At a cap the oracle table names no letter**, when every nonempty word is a rail word: the cap of a nonempty
word is the genuine cap, which reads none, and the read cap of the empty word reads none. -/
theorem lettersRead_cap (hcapX : ∀ w, X.cap w = some (wordCapAt X.letterOf letterCap (fun _ => true) w))
    (hcapR : ∀ a, readSlots (letterCap a) = []) (Pd : DecoProgram) (lab : NodeLab R₀) (c : CExpr R₀.signature)
    (off : ℕ) (q : ℕ × Bool) :
    LettersRead X (eraseDecorated (Pd ++ extrasOf ws lab c)) (Pd ++ extrasOf ws lab c) (.cap q)
      (turnAt ws Pd.length off (.cap q)) := by
  intro E ps hE
  simp only [CExpr.expandVars, hcapX, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hE
  obtain ⟨rfl, -⟩ := hE
  show [] = Expr.readLetters (wordCapAt X.letterOf letterCap (fun _ => true) _)
  cases hr : railWord (fun _ => true) (portWordAt (eraseDecorated (Pd ++ extrasOf ws lab c)) q) with
  | true =>
      rw [wordCapAt_of_railWord hr, readLetters_eq_nil (readSlots_wordCap_of hcapR _)]
  | false =>
      have hw : portWordAt (eraseDecorated (Pd ++ extrasOf ws lab c)) q = [] := by
        unfold railWord at hr
        cases h : portWordAt (eraseDecorated (Pd ++ extrasOf ws lab c)) q with
        | nil => rfl
        | cons a w => rw [h] at hr; simp at hr
      rw [wordCapAt_of_not_railWord hr]
      show [] = Expr.readLetters (readsOn _) ++ Expr.readLetters (wordCap X.letterOf letterCap _)
      rw [readLetters_eq_nil (readSlots_wordCap_of hcapR _), readLetters_readsOn, hw]
      rfl

/-- **At a table entry the oracle table names the colour at the end of its source**, when the expansion of the
table entry reads that letter. -/
theorem lettersRead_table (Pd : DecoProgram) (lab : NodeLab R₀) (c : CExpr R₀.signature)
    (hPd : eraseDecorated Pd = ws) {e : ℕ × ℕ × CExpr R₀.signature} (he : e ∈ wordNodesFrom c 0 0)
    {l : ℕ} {s t : ℕ × Bool} (hJ : e.2.2 = .table l s t) (hsl : s.1 < ws.length) (htl : t.1 < ws.length)
    (htab : ∀ (E : Σ u v, OExpr R₀.signature u v) (ps : List ℕ),
      CExpr.expandVars X ws (.table l s t) = some (E, ps) →
        Expr.readLetters E.2.2 = [X.letterOf ((portWordAt ws s).getLastD (0, false))]) :
    LettersRead X (eraseDecorated (Pd ++ extrasOf ws lab c)) (Pd ++ extrasOf ws lab c) (.table l s t)
      (turnAt ws Pd.length e.1 (.table l s t)) := by
  intro E ps hE
  have hE' : CExpr.expandVars X ws (.table l s t) = some (E, ps) := by
    rw [← hE, eraseDecorated_append, hPd]
    exact (expandVars_append X ws _ (.table l s t) ⟨hsl, htl⟩).symm
  rw [htab E ps hE']
  simp only [turnAt, decoSelLetters_ref, ↓reduceIte]
  rw [word_extras Pd lab c he, hJ]
  rfl

/-- **The oracle table carries at every word node the letters read by its expansion**, when the ports
of the expression stand at nodes of `ws`, the cups are read cups, every nonempty word is a rail word and the table
entries read the colour at the end of their sources. -/
theorem lettersReadAt_turnsOf (hcupX : ∀ w, X.cup w = some (readCup X.letterOf letterCup w))
    (hcup_r : ∀ a, readSlots (letterCup a) = [])
    (hcapX : ∀ w, X.cap w = some (wordCapAt X.letterOf letterCap (fun _ => true) w))
    (hcapR : ∀ a, readSlots (letterCap a) = []) (Pd : DecoProgram) (lab : NodeLab R₀) (c : CExpr R₀.signature)
    (hPd : eraseDecorated Pd = ws) (hports : c.PortsBelow ws.length)
    (htab : ∀ l s t, ∀ (E : Σ u v, OExpr R₀.signature u v) (ps : List ℕ),
      CExpr.expandVars X ws (.table l s t) = some (E, ps) →
        Expr.readLetters E.2.2 = [X.letterOf ((portWordAt ws s).getLastD (0, false))]) :
    LettersReadAt X (eraseDecorated (Pd ++ extrasOf ws lab c)) (Pd ++ extrasOf ws lab c)
      (fun k => ((turnsOf ws Pd.length c).lookup k).getD (.lit [])) c 0 := by
  apply shapesAt_of_wordNodes _ c 0 0
  intro e he
  show LettersRead X _ _ e.2.2 (((turnsOf ws Pd.length c).lookup e.1).getD (.lit []))
  rw [lookup_turnsOf ws Pd.length c he, Option.getD_some]
  have hp := portsBelow_of_mem_wordNodes ws.length c 0 0 hports e he
  rcases isWord_of_mem_wordNodes c 0 0 e he with ⟨l, s, t, hJ⟩ | ⟨q, hJ⟩ | ⟨q, hJ⟩ | ⟨q, hJ⟩ <;> rw [hJ] at hp ⊢
  · exact lettersRead_table X Pd lab c hPd he hJ hp.1 hp.2 (htab l s t)
  · exact lettersRead_identity X Pd lab c e.1 q
  · exact lettersRead_cup X hcupX hcup_r Pd lab c hPd he hJ hp
  · exact lettersRead_cap X hcapX hcapR Pd lab c e.1 q

/-- **The oracle table refers to one letter at every table node.** -/
theorem refsOneLetter_turnAt (Pd : DecoProgram) (lab : NodeLab R₀) (c : CExpr R₀.signature)
    {e : ℕ × ℕ × CExpr R₀.signature} (he : e ∈ wordNodesFrom c 0 0) (l : ℕ) (s t : ℕ × Bool) :
    RefsOneLetter (R₀ := R₀) (Pd ++ extrasOf ws lab c) (turnAt ws Pd.length e.1 (.table l s t)) := by
  show (decoWordAt (Pd ++ extrasOf ws lab c) (Pd.length + e.1) true).length ≤ 1
  have h := congrArg List.length (word_extras (ws := ws) Pd lab c he)
  simp only [List.length_map, List.length_singleton] at h
  simp [decoWordAt, h]

/-- **A condition of the word nodes at their offsets holds at every word node read at every right lift.** -/
theorem wordNodesFit_of_shapesAt {R₀' RT' : RecordDatum L} {H : Type} [Group H]
    (T' : LiftedLetters RT' R₀'.letters H) (X' : CompressedExpansion R₀'.signature) (ws : WordProgram)
    (Q : CExpr R₀'.signature → ℕ → Prop) :
    ∀ (ρ : H) (c : CExpr R₀'.signature) (off : ℕ), ShapesAt Q c off →
      WordNodesFit T' X' ws (fun _ J k => Q J k) ρ c off
  | ρ, .comp f g, off, h => ⟨wordNodesFit_of_shapesAt T' X' ws Q ρ f off h.1,
      wordNodesFit_of_shapesAt T' X' ws Q ρ g _ h.2⟩
  | ρ, .tensor f g, off, h => ⟨wordNodesFit_of_shapesAt T' X' ws Q _ f off h.1,
      wordNodesFit_of_shapesAt T' X' ws Q ρ g _ h.2⟩
  | _, .table _ _ _, _, h => h
  | _, .identity _, _, h => h
  | _, .cup _, _, h => h
  | _, .cap _, _, h => h
  | _, .occ _, _, _ => trivial
  | _, .read _, _, _ => trivial
  | _, .select _, _, _ => trivial

/-- **The oracle table refers to one letter at every table node**, read at every right lift. -/
theorem hone_turnsOf {R₀' RT' : RecordDatum L} {H : Type} [Group H]
    (T' : LiftedLetters RT' R₀'.letters H) (X' : CompressedExpansion R₀'.signature) (ws ws' : WordProgram)
    (Pd : DecoProgram) (lab : NodeLab R₀') (c : CExpr R₀'.signature) (ρ : H) :
    WordNodesFit T' X' ws' (fun _ J off => ∀ l s t, J = .table l s t →
      RefsOneLetter (Pd ++ extrasOf ws lab c) (((turnsOf ws Pd.length c).lookup off).getD (.lit []))) ρ c 0 := by
  apply wordNodesFit_of_shapesAt T' X' ws' _ ρ c 0
  apply shapesAt_of_wordNodes _ c 0 0
  intro e he l s t hJ
  rw [lookup_turnsOf ws Pd.length c he, Option.getD_some, hJ]
  exact refsOneLetter_turnAt (ws := ws) Pd lab c he l s t

end SymPlGH.Paper.Section14Record
