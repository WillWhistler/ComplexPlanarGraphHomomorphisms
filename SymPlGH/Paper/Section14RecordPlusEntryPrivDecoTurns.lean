module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivDecoCopies

/-!
# The decorated program and the oracle table of the evaluation expression (Section 14.10, Lemma 14.47;
Lemma 14.37)

The evaluation expression of `D⁺` is read over the word program of `D⁺` followed by the words of the island cores.
Its decorated program (`privDecoProgram`) is a decorated program `Pd` of the program of `D⁺`, then the written words
of the island cores as plain nodes (`plainDeco`, which erase to themselves), then the leaves of their own of the word
nodes (`wordExtras`). Without its labels and decorations it is the evaluation program followed by these leaves
(`eraseDecorated_privDecoProgram`).

The oracle table (`privTurnAt`, `privTurns`) names at every word node the letters its expansion reads:

* a cup the word of its port and its dual, as in `D⁺`;
* a cap the dual of the word of its port and that word, except on a rail word, whose cap reads nothing;
* a transport entry its new current, at the leaf of its own;
* a strip of an island core, on the target `Y [Aᵛ, Aᵛ, A] Yᵛ`, the two runs of the labelled copy of the word `Y`
  and of its genuine dual (`stripSelN`, the strip value), the labelled word at the address `cb off`;
* a leaf of an island core, on the target `Z`, the letters `y yᵛ yᵛ y` of every letter `y` of `Z` at the letters of
  the labelled copy of `Z` (`leafSelC`);
* the closures, the units and the splits of the island cores, the other table entries and the identities nothing.

On the decorated program followed by any nodes `Q` (the copies) the oracle table carries at every word node the
letters read by its expansion (`lettersReadAt_privTurns`), so the letters of the oracle table fit the turn coordinates (`hlet_privTurns`), and every
reference of the table off the strips refers to at most one letter (`hone_privTurns`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## The decorated program -/

/-- **A node of a word program as a decorated node**, with no label and no decoration. -/
def plainDeco : WordNode ℕ ℕ → DecoNode
  | .empty => .empty
  | .letter a b => .letter ((a, b), (0, 0))
  | .cat x y => .cat x y
  | .dual x => .dual x

/-- **A plain node erases to itself**, at every address. -/
theorem eraseAt_plainDeco (k : ℕ) (n : WordNode ℕ ℕ) : (plainDeco n).eraseAt k = n := by
  cases n <;> rfl

/-- **The decorated prefix of the evaluation program**: a decorated program, then the written words as plain nodes. -/
def privDecoPrefix (Pd : DecoProgram) (isl : WordProgram) : DecoProgram := Pd ++ isl.map plainDeco

theorem length_privDecoPrefix (Pd : DecoProgram) (isl : WordProgram) :
    (privDecoPrefix Pd isl).length = Pd.length + isl.length := by
  simp [privDecoPrefix]

/-- **The decorated prefix erases to the erased program followed by the written words.** -/
theorem eraseDecorated_privDecoPrefix (Pd : DecoProgram) (isl : WordProgram) :
    eraseDecorated (privDecoPrefix Pd isl) = eraseDecorated Pd ++ isl := by
  unfold privDecoPrefix
  rw [eraseDecorated_append]
  congr 1
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp [eraseAt_plainDeco]

variable {L : ExactFieldPresentation} {R₀ : RecordDatum L}

/-- **The decorated program of the evaluation expression**: the decorated prefix, then the leaves of their own of the
word nodes of `c`, labelled by `lab`. -/
def privDecoProgram (Pd : DecoProgram) (isl ws : WordProgram) (lab : NodeLab R₀) (c : CExpr R₀.signature) :
    DecoProgram :=
  privDecoPrefix Pd isl ++ wordExtras ws lab c

/-- **The decorated program of the evaluation expression erases to the evaluation program followed by the leaves**,
when the decorated program `Pd` followed by the written words erases to it. -/
theorem eraseDecorated_privDecoProgram (Pd : DecoProgram) (isl ws : WordProgram) (lab : NodeLab R₀)
    (c : CExpr R₀.signature) (h : eraseDecorated Pd ++ isl = ws) :
    eraseDecorated (privDecoProgram Pd isl ws lab c) =
      ws ++ (wordExtras ws lab c).mapIdx fun k n => n.eraseAt (k + (Pd.length + isl.length)) := by
  unfold privDecoProgram
  rw [eraseDecorated_append, eraseDecorated_privDecoPrefix, h, length_privDecoPrefix]

/-! ## The oracle table -/

section Table

variable (ws : WordProgram) (rail : Letter → Bool) (trL : ℕ) (slL dlL : ℕ → Bool) (cb : ℕ → ℕ)

/-- The word `Y` of the target `Y [Aᵛ, Aᵛ, A] Yᵛ` of a strip. -/
def stripWord (w : Word) : Word := w.take ((w.length - 3) / 2)

theorem stripWord_eq (Y : Word) (a : ℕ) :
    stripWord (Y ++ (enlargedLegWord a ++ WordNode.dualWord Y)) = Y := by
  have hl : (Y ++ (enlargedLegWord a ++ WordNode.dualWord Y)).length = Y.length + 3 + Y.length := by
    simp [enlargedLegWord, WordNode.dualWord]; omega
  unfold stripWord
  rw [hl, show (Y.length + 3 + Y.length - 3) / 2 = Y.length by omega, List.take_left' rfl]

/-- **The value of a strip**: the run of the node `j` and the run of its genuine dual,
each followed by the empty word, at an empty node (`k = 0`) the empty word first. -/
def stripSelN (k j m : ℕ) : DecoSel R₀ ℕ :=
  if k = 0 then .cat (.lit []) (.cat (.ref j m true) (.cat (.ref j m false) (.lit [])))
  else .cat (.cat (.ref j m true) (.lit [])) (.cat (.ref j m false) (.lit []))

/-- **The value of a leaf**: the letters `y yᵛ yᵛ y` of every letter `y` of `Z`, at the letters of the copy of `Z` at
the address `b`. -/
def leafSelC (b : ℕ) (Z : Word) (m : ℕ) : DecoSel R₀ ℕ :=
  DecoSel.catAll ((List.range Z.length).flatMap fun k => [.ref (copyLetter b k) m true,
    .ref (copyLetter b k) m false, .ref (copyLetter b k) m false, .ref (copyLetter b k) m true])

/-- **The value of the oracle table of the evaluation expression at a word node** at the offset `off`. -/
def privTurnAt (base off : ℕ) : CExpr R₀.signature → DecoSel R₀ ℕ
  | .cup q => wordTurnAt ws trL base off (.cup q)
  | .cap q => if railWord rail (portWordAt ws q) = true then .lit [] else wordTurnAt ws trL base off (.cap q)
  | .table l _ t =>
      if l = trL then .ref (base + off) off true
      else if slL l = true then stripSelN (stripWord (portWordAt ws t)).length (cb off) off
      else if dlL l = true then leafSelC (cb off) (portWordAt ws t) off
      else .lit []
  | _ => .lit []

/-- **The oracle table of the evaluation expression**: the value of every word node at its offset. -/
def privTurns (base : ℕ) (c : CExpr R₀.signature) : List (ℕ × DecoSel R₀ ℕ) :=
  (wordNodesFrom c 0 0).map fun e => (e.1, privTurnAt ws rail trL slL dlL cb base e.1 e.2.2)

theorem lookup_privTurns (base : ℕ) (c : CExpr R₀.signature) {e : ℕ × ℕ × CExpr R₀.signature}
    (he : e ∈ wordNodesFrom c 0 0) :
    (privTurns ws rail trL slL dlL cb base c).lookup e.1 =
      some (privTurnAt ws rail trL slL dlL cb base e.1 e.2.2) := by
  have hnd : ((wordNodesFrom c 0 0).map Prod.fst).Nodup := by
    rw [offsets_wordNodesFrom]; exact List.nodup_range'
  exact lookup_map_of_mem (fun x : ℕ × ℕ × CExpr R₀.signature =>
    privTurnAt ws rail trL slL dlL cb base x.1 x.2.2) _ hnd he

/-- **The nodes the island entries read** in the decorated program `P`, at the offset `off`: at a strip, the labelled
word `Y` at `cb off` reads `Y`; at a leaf, the letter `k` of the copy of its target reads the letter `k`. -/
def IslNodes (P : DecoProgram) (off l : ℕ) (t : ℕ × Bool) : Prop :=
  (slL l = true → (P.word (cb off)).map Prod.fst = stripWord (portWordAt ws t)) ∧
    (slL l = false → dlL l = true → ∀ k < (portWordAt ws t).length,
      (P.word (copyLetter (cb off) k)).map Prod.fst = [(portWordAt ws t).getD k (0, false)])

/-- **The letters read by a table entry** with the target word `v`: the first letter of the target at the transport
label, `Y Yᵛ` at a strip, `y yᵛ yᵛ y` for every letter of the target at a leaf, nothing otherwise. -/
def islReads (lo : Letter → Fin R₀.letters) (l : ℕ) (v : Word) : List (Fin R₀.letters) :=
  if l = trL then [lo (v.headD (0, false))]
  else if slL l = true then (stripWord v ++ WordNode.dualWord (stripWord v)).map lo
  else if dlL l = true then (v.flatMap fun y => [y, dualLetter y, dualLetter y, y]).map lo
  else []

end Table

/-! ## The letters of the values -/

section Letters

variable (lo : Letter → Fin R₀.letters) (P : DecoProgram)

theorem decoSelLetters_catAll : ∀ xs : List (DecoSel R₀ ℕ),
    decoSelLetters lo P (DecoSel.catAll xs) = xs.flatMap (decoSelLetters lo P)
  | [] => rfl
  | x :: xs => by
      simp only [DecoSel.catAll, decoSelLetters, List.flatMap_cons, decoSelLetters_catAll xs]

/-- A reference to a node of one letter reads that letter forwards and its dual backwards. -/
theorem decoSelLetters_ref_one {j : ℕ} {y : Letter} (hj : (P.word j).map Prod.fst = [y]) (m : ℕ) (b : Bool) :
    decoSelLetters lo P (DecoSel.ref j m b : DecoSel R₀ ℕ) = [lo (if b then y else dualLetter y)] := by
  rw [decoSelLetters_ref, hj]
  cases b <;> simp [WordNode.dualWord, dualLetter]

/-- **The letters of the value of a strip** are the word of its node and its dual. -/
theorem decoSelLetters_stripSelN (k j m : ℕ) {Y : Word} (h : (P.word j).map Prod.fst = Y) :
    decoSelLetters lo P (stripSelN k j m : DecoSel R₀ ℕ) = (Y ++ WordNode.dualWord Y).map lo := by
  have e1 : decoSelLetters lo P (DecoSel.ref j m true : DecoSel R₀ ℕ) = Y.map lo := by
    rw [decoSelLetters_ref, h]; rfl
  have e2 : decoSelLetters lo P (DecoSel.ref j m false : DecoSel R₀ ℕ) = (WordNode.dualWord Y).map lo := by
    rw [decoSelLetters_ref, h]; rfl
  unfold stripSelN
  split_ifs
  · show [] ++ (decoSelLetters lo P (DecoSel.ref j m true : DecoSel R₀ ℕ) ++
      (decoSelLetters lo P (DecoSel.ref j m false : DecoSel R₀ ℕ) ++ [])) = _
    rw [e1, e2]; simp
  · show (decoSelLetters lo P (DecoSel.ref j m true : DecoSel R₀ ℕ) ++ []) ++
      (decoSelLetters lo P (DecoSel.ref j m false : DecoSel R₀ ℕ) ++ []) = _
    rw [e1, e2]; simp

theorem flatMap_range_getD_word {β : Type} (Z : Word) (f : Letter → List β) :
    (List.range Z.length).flatMap (fun k => f (Z.getD k (0, false))) = Z.flatMap f := by
  have hZ : (List.range Z.length).map (fun k => Z.getD k (0, false)) = Z := by
    apply List.ext_getElem (by simp)
    intro k h1 h2
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]
  conv_rhs => rw [← hZ]
  rw [List.flatMap_map]

/-- **The letters of the value of a leaf** are `y yᵛ yᵛ y` for every letter `y` of `Z`, when the letters of the copy of
`Z` read the letters of `Z`. -/
theorem decoSelLetters_leafSelC (b : ℕ) (Z : Word) (m : ℕ)
    (h : ∀ k < Z.length, (P.word (copyLetter b k)).map Prod.fst = [Z.getD k (0, false)]) :
    decoSelLetters lo P (leafSelC b Z m : DecoSel R₀ ℕ) =
      (Z.flatMap fun y => [y, dualLetter y, dualLetter y, y]).map lo := by
  unfold leafSelC
  rw [decoSelLetters_catAll, List.flatMap_assoc, List.map_flatMap, ← flatMap_range_getD_word Z]
  refine List.flatMap_congr fun k hk => ?_
  have hk' : k < Z.length := List.mem_range.mp hk
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_cons, List.map_nil]
  simp [decoSelLetters_ref_one lo P (h k hk')]

end Letters

/-! ## Nodes appended after the decorated program -/

section Append

variable (lo : Letter → Fin R₀.letters) {P : DecoProgram} (Q : DecoProgram)

theorem decoWordAt_append {j : ℕ} (hj : j < P.length) (b : Bool) : decoWordAt (P ++ Q) j b = decoWordAt P j b := by
  unfold decoWordAt
  rw [DecoProgram.word_append _ _ hj]

theorem decoSelLetters_append (n : ℕ) (hn : n ≤ P.length) :
    ∀ σ : DecoSel R₀ ℕ, DecoSel.RefsBelow n σ → decoSelLetters lo (P ++ Q) σ = decoSelLetters lo P σ
  | .lit _, _ => rfl
  | .ref j _ b, h => by
      simp only [decoSelLetters]
      rw [decoWordAt_append Q (by simp only [DecoSel.RefsBelow] at h; omega)]
  | .cat x y, h => by
      simp only [decoSelLetters]
      rw [decoSelLetters_append n hn x h.1, decoSelLetters_append n hn y h.2]
  | .dupRef _ _ _ _, _ => rfl

theorem refsOneLetter_append (n : ℕ) (hn : n ≤ P.length) :
    ∀ σ : DecoSel R₀ ℕ, DecoSel.RefsBelow n σ → RefsOneLetter P σ → RefsOneLetter (P ++ Q) σ
  | .lit _, _, _ => trivial
  | .ref j _ b, h, h' => by
      show (decoWordAt (P ++ Q) j b).length ≤ 1
      rw [decoWordAt_append Q (by simp only [DecoSel.RefsBelow] at h; omega)]
      exact h'
  | .cat x y, h, h' => ⟨refsOneLetter_append n hn x h.1 h'.1, refsOneLetter_append n hn y h.2 h'.2⟩
  | .dupRef _ _ _ _, _, _ => trivial

/-- **Letters read survive appended nodes**, when the term refers below the program and the node has its ports in the
erased program. -/
theorem lettersRead_append (X : CompressedExpansion R₀.signature) {J : CExpr R₀.signature} {σ : DecoSel R₀ ℕ}
    (hJ : J.PortsBelow (eraseDecorated P).length) (hσ : DecoSel.RefsBelow P.length σ)
    (h : LettersRead X (eraseDecorated P) P J σ) : LettersRead X (eraseDecorated (P ++ Q)) (P ++ Q) J σ := by
  intro E ps hE
  rw [eraseDecorated_append, expandVars_append X _ _ J hJ] at hE
  rw [decoSelLetters_append _ Q P.length le_rfl σ hσ]
  exact h E ps hE

theorem refsBelow_catAll {n : ℕ} : ∀ xs : List (DecoSel R₀ ℕ), (∀ x ∈ xs, DecoSel.RefsBelow n x) →
    DecoSel.RefsBelow n (DecoSel.catAll xs)
  | [], _ => trivial
  | x :: xs, h => ⟨h x (by simp), refsBelow_catAll xs fun y hy => h y (by simp [hy])⟩

theorem refsBelow_cupSegs {n : ℕ} (l : List (ℕ × Bool × ℕ)) (h : ∀ p ∈ l, p.1 < n) :
    DecoSel.RefsBelow n (cupSegs l : DecoSel R₀ ℕ) := by
  unfold cupSegs
  refine refsBelow_catAll _ fun x hx => ?_
  simp only [List.mem_append, List.mem_map, List.mem_reverse] at hx
  rcases hx with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩ <;> exact h p hp

end Append

/-! ## The letters read at the word nodes -/

section Read

variable {ws : WordProgram} (rail : Letter → Bool) (trL : ℕ) (slL dlL : ℕ → Bool) (cb : ℕ → ℕ)
  (X : CompressedExpansion R₀.signature)
  {letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)]}
  {letterCap : ∀ a : Letter, OExpr R₀.signature [X.letterOf (dualLetter a), X.letterOf a] []}

theorem length_eq_of_erase {Pd : DecoProgram} (hPd : eraseDecorated Pd = ws) : ws.length = Pd.length := by
  rw [← hPd]; simp [eraseDecorated]

theorem erase_extras_append (Pd : DecoProgram) (lab : NodeLab R₀) (c : CExpr R₀.signature) (Q : DecoProgram)
    (hPd : eraseDecorated Pd = ws) : ∃ M, eraseDecorated (Pd ++ wordExtras ws lab c ++ Q) = ws ++ M := by
  rw [eraseDecorated_append, eraseDecorated_append, hPd, List.append_assoc]
  exact ⟨_, rfl⟩

theorem length_erase_extras (Pd : DecoProgram) (lab : NodeLab R₀) (c : CExpr R₀.signature) :
    (eraseDecorated (Pd ++ wordExtras ws lab c)).length = Pd.length + (wordNodesFrom c 0 0).length := by
  simp [eraseDecorated, wordExtras]

theorem portsBelow_widen {m M : ℕ} (hmM : m ≤ M) : ∀ c : CExpr R₀.signature, c.PortsBelow m → c.PortsBelow M
  | .occ _, _ => trivial
  | .read _, _ => trivial
  | .table _ _ _, hc => ⟨lt_of_lt_of_le hc.1 hmM, lt_of_lt_of_le hc.2 hmM⟩
  | .identity _, hc => lt_of_lt_of_le hc hmM
  | .cup _, hc => lt_of_lt_of_le hc hmM
  | .cap _, hc => lt_of_lt_of_le hc hmM
  | .select _, _ => trivial
  | .comp f g, hc => ⟨portsBelow_widen hmM f hc.1, portsBelow_widen hmM g hc.2⟩
  | .tensor f g, hc => ⟨portsBelow_widen hmM f hc.1, portsBelow_widen hmM g hc.2⟩

/-- **The oracle table of `D⁺` at a word node refers below the leaves of their own.** -/
theorem refsBelow_wordTurnAt (Pd : DecoProgram) (lab : NodeLab R₀) (c : CExpr R₀.signature)
    (hPd : eraseDecorated Pd = ws) {e : ℕ × ℕ × CExpr R₀.signature} (he : e ∈ wordNodesFrom c 0 0)
    (hp : e.2.2.PortsBelow ws.length) :
    DecoSel.RefsBelow (Pd ++ wordExtras ws lab c).length (wordTurnAt ws trL Pd.length e.1 e.2.2 : DecoSel R₀ ℕ) := by
  obtain ⟨hl, -⟩ := getElem_wordNodesFrom c he
  have hlen : (Pd ++ wordExtras ws lab c).length = Pd.length + (wordNodesFrom c 0 0).length := by
    simp [wordExtras]
  have hws := length_eq_of_erase hPd
  have hseg : ∀ q : ℕ × Bool, q.1 < ws.length → segNode ws Pd.length e.1 q < (Pd ++ wordExtras ws lab c).length := by
    intro q hq
    unfold segNode
    split_ifs <;> omega
  rcases hJ : e.2.2 with _ | _ | _ | ⟨l, s, t⟩ | q | q | q <;> rw [hJ] at hp
  all_goals simp only [wordTurnAt]
  all_goals try trivial
  · split_ifs
    · show _ < _; omega
    · trivial
  · exact refsBelow_cupSegs _ fun p hp' => by
      simp only [List.mem_singleton] at hp'; subst hp'; exact hseg q hp
  · exact refsBelow_cupSegs _ fun p hp' => by
      simp only [List.mem_singleton] at hp'; subst hp'; exact hseg q hp

/-- **At a cap the oracle table of the evaluation expression names the letters its cap reads**: nothing on a rail
word, the dual of the word of the port and that word otherwise. -/
theorem lettersRead_privTurnAt_cap (hcapX : ∀ w, X.cap w = some (wordCapAt X.letterOf letterCap rail w))
    (hcapR : ∀ a, readSlots (letterCap a) = []) (Pd : DecoProgram) (lab : NodeLab R₀) (c : CExpr R₀.signature)
    (hPd : eraseDecorated Pd = ws) {e : ℕ × ℕ × CExpr R₀.signature} (he : e ∈ wordNodesFrom c 0 0)
    {q : ℕ × Bool} (hq : e.2.2 = .cap q) (hql : q.1 < ws.length) :
    LettersRead X (eraseDecorated (Pd ++ wordExtras ws lab c)) (Pd ++ wordExtras ws lab c) (.cap q)
      (privTurnAt ws rail trL slL dlL cb Pd.length e.1 (.cap q)) := by
  intro E ps hE
  have hpw : portWordAt (eraseDecorated (Pd ++ wordExtras ws lab c)) q = portWordAt ws q := by
    rw [eraseDecorated_append, hPd]
    exact portWordAt_append ws _ hql
  simp only [CExpr.expandVars, hcapX, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hE
  obtain ⟨rfl, -⟩ := hE
  simp only [privTurnAt]
  rw [hpw]
  by_cases hr : railWord rail (portWordAt ws q) = true
  · rw [if_pos hr]
    show [] = Expr.readLetters (wordCapAt X.letterOf letterCap rail _)
    rw [wordCapAt_of_railWord hr, readLetters_eq_nil (readSlots_wordCap_of hcapR _)]
  · rw [if_neg hr]
    have hW := word_segNode Pd lab c hPd he (by rw [hq]; rfl) hql
    simp only [wordTurnAt]
    rw [decoSelLetters_cupSegs_one X.letterOf _ _ _ _ hW]
    show _ = Expr.readLetters (wordCapAt X.letterOf letterCap rail _)
    rw [wordCapAt_of_not_railWord (by simpa using hr)]
    show _ = Expr.readLetters (readsOn _) ++ Expr.readLetters (wordCap X.letterOf letterCap _)
    rw [readLetters_eq_nil (readSlots_wordCap_of hcapR _), readLetters_readsOn, List.append_nil]
    cases hb : q.2 <;> simp [portWordAt, hb, dualWord_dualWord]

/-- **At a table entry the oracle table of the evaluation expression names the letters it reads**, on the decorated
program followed by any nodes `Q`, when the entry reads `islReads` of its target and the island entries read their
copies. -/
theorem lettersRead_privTurnAt_table (Pd : DecoProgram) (lab : NodeLab R₀) (c : CExpr R₀.signature)
    (Q : DecoProgram) (hPd : eraseDecorated Pd = ws) {e : ℕ × ℕ × CExpr R₀.signature} (he : e ∈ wordNodesFrom c 0 0)
    {l : ℕ} {s t : ℕ × Bool} (hJ : e.2.2 = .table l s t) (hsl : s.1 < ws.length) (htl : t.1 < ws.length)
    (htab : ∀ (E : Σ u v, OExpr R₀.signature u v) (ps : List ℕ),
      CExpr.expandVars X ws (.table l s t) = some (E, ps) →
        Expr.readLetters E.2.2 = islReads trL slL dlL X.letterOf l (portWordAt ws t))
    (hlp : l ≠ trL → IslNodes ws slL dlL cb (Pd ++ wordExtras ws lab c ++ Q) e.1 l t) :
    LettersRead X (eraseDecorated (Pd ++ wordExtras ws lab c ++ Q)) (Pd ++ wordExtras ws lab c ++ Q) (.table l s t)
      (privTurnAt ws rail trL slL dlL cb Pd.length e.1 (.table l s t)) := by
  intro E ps hE
  obtain ⟨M, hM⟩ := erase_extras_append Pd lab c Q hPd
  have hE' : CExpr.expandVars X ws (.table l s t) = some (E, ps) := by
    rw [← hE, hM]
    exact (expandVars_append X ws _ (.table l s t) ⟨hsl, htl⟩).symm
  rw [htab E ps hE']
  unfold islReads
  simp only [privTurnAt]
  by_cases hl : l = trL
  · simp only [hl, ↓reduceIte, decoSelLetters_ref]
    obtain ⟨hlt, -⟩ := getElem_wordNodesFrom c he
    rw [DecoProgram.word_append _ _ (by simp [wordExtras]; omega), word_wordExtras Pd lab c he, hJ]
    rfl
  · obtain ⟨hsn, hlv⟩ := hlp hl
    rw [if_neg hl, if_neg hl]
    by_cases hs : slL l = true
    · rw [if_pos hs, if_pos hs]
      exact decoSelLetters_stripSelN X.letterOf _ _ _ _ (hsn hs)
    · rw [if_neg hs, if_neg hs]
      by_cases hd : dlL l = true
      · rw [if_pos hd, if_pos hd]
        exact decoSelLetters_leafSelC X.letterOf _ _ _ _ (hlv (by simpa using hs) hd)
      · rw [if_neg hd, if_neg hd]
        rfl

/-- **The oracle table of the evaluation expression carries at every word node the letters read by its expansion**, on the decorated program followed by any nodes `Q`, when the ports of the expression stand at nodes of
`ws`, the cups are read cups, the caps are read caps off the rail words, every table entry reads `islReads` of its
target, and the island entries read their copies. -/
theorem lettersReadAt_privTurns (hcupX : ∀ w, X.cup w = some (readCup X.letterOf letterCup w))
    (hcup_r : ∀ a, readSlots (letterCup a) = [])
    (hcapX : ∀ w, X.cap w = some (wordCapAt X.letterOf letterCap rail w))
    (hcapR : ∀ a, readSlots (letterCap a) = []) (Pd : DecoProgram) (lab : NodeLab R₀) (c : CExpr R₀.signature)
    (Q : DecoProgram) (hPd : eraseDecorated Pd = ws) (hports : c.PortsBelow ws.length)
    (htab : ∀ l s t, ∀ (E : Σ u v, OExpr R₀.signature u v) (ps : List ℕ),
      CExpr.expandVars X ws (.table l s t) = some (E, ps) →
        Expr.readLetters E.2.2 = islReads trL slL dlL X.letterOf l (portWordAt ws t))
    (hlp : ∀ e ∈ wordNodesFrom c 0 0, ∀ l s t, e.2.2 = .table l s t → l ≠ trL →
      IslNodes ws slL dlL cb (Pd ++ wordExtras ws lab c ++ Q) e.1 l t) :
    LettersReadAt X (eraseDecorated (Pd ++ wordExtras ws lab c ++ Q)) (Pd ++ wordExtras ws lab c ++ Q)
      (fun k => ((privTurns ws rail trL slL dlL cb Pd.length c).lookup k).getD (.lit [])) c 0 := by
  apply shapesAt_of_wordNodes _ c 0 0
  intro e he
  show LettersRead X _ _ e.2.2 (((privTurns ws rail trL slL dlL cb Pd.length c).lookup e.1).getD (.lit []))
  rw [lookup_privTurns ws rail trL slL dlL cb Pd.length c he, Option.getD_some]
  have hp := portsBelow_of_mem_wordNodes ws.length c 0 0 hports e he
  have hws := length_eq_of_erase hPd
  have hpb : ∀ J : CExpr R₀.signature, J.PortsBelow ws.length →
      J.PortsBelow (eraseDecorated (Pd ++ wordExtras ws lab c)).length := fun J hJ =>
    portsBelow_widen (by rw [length_erase_extras]; omega) J hJ
  have hrb := refsBelow_wordTurnAt (trL := trL) Pd lab c hPd he hp
  rcases isWord_of_mem_wordNodes c 0 0 e he with ⟨l, s, t, hJ⟩ | ⟨q, hJ⟩ | ⟨q, hJ⟩ | ⟨q, hJ⟩ <;>
    rw [hJ] at hp hrb ⊢
  · exact lettersRead_privTurnAt_table rail trL slL dlL cb X Pd lab c Q hPd he hJ hp.1 hp.2 (htab l s t)
      (hlp e he l s t hJ)
  · exact lettersRead_append Q X (hpb _ hp) hrb (lettersRead_wordTurnAt_identity X trL Pd lab c e.1 q)
  · exact lettersRead_append Q X (hpb _ hp) hrb (lettersRead_wordTurnAt_cup X trL hcupX hcup_r Pd lab c hPd he hJ hp)
  · have hrb' : DecoSel.RefsBelow (Pd ++ wordExtras ws lab c).length
        (privTurnAt ws rail trL slL dlL cb Pd.length e.1 (.cap q) : DecoSel R₀ ℕ) := by
      simp only [privTurnAt]
      split_ifs
      · trivial
      · exact hrb
    exact lettersRead_append Q X (hpb _ hp) hrb'
      (lettersRead_privTurnAt_cap rail trL slL dlL cb X hcapX hcapR Pd lab c hPd he hJ hp)

/-- **The letter fit of the oracle table of the evaluation expression** at every word node read at every right lift
(the fact `hlet` of `otAt_routeOracleExt`), under the hypotheses of `lettersReadAt_privTurns`. -/
theorem hlet_privTurns {RT : RecordDatum L} {H : Type} [Group H] (T : LiftedLetters RT R₀.letters H)
    (hcupX : ∀ w, X.cup w = some (readCup X.letterOf letterCup w))
    (hcup_r : ∀ a, readSlots (letterCup a) = [])
    (hcapX : ∀ w, X.cap w = some (wordCapAt X.letterOf letterCap rail w))
    (hcapR : ∀ a, readSlots (letterCap a) = []) (Pd : DecoProgram) (lab : NodeLab R₀) (c : CExpr R₀.signature)
    (Q : DecoProgram) (hPd : eraseDecorated Pd = ws) (hports : c.PortsBelow ws.length)
    (htab : ∀ l s t, ∀ (E : Σ u v, OExpr R₀.signature u v) (ps : List ℕ),
      CExpr.expandVars X ws (.table l s t) = some (E, ps) →
        Expr.readLetters E.2.2 = islReads trL slL dlL X.letterOf l (portWordAt ws t))
    (hlp : ∀ e ∈ wordNodesFrom c 0 0, ∀ l s t, e.2.2 = .table l s t → l ≠ trL →
      IslNodes ws slL dlL cb (Pd ++ wordExtras ws lab c ++ Q) e.1 l t) (ρ : H) :
    WordNodesFit T X (eraseDecorated (Pd ++ wordExtras ws lab c ++ Q))
      (fun _ J off => NodeLetterFit X (eraseDecorated (Pd ++ wordExtras ws lab c ++ Q))
        (turnCoords X letterCup (eraseDecorated (Pd ++ wordExtras ws lab c ++ Q)))
        (privTurns ws rail trL slL dlL cb Pd.length c) (Pd ++ wordExtras ws lab c ++ Q) J off) ρ c 0 :=
  wordNodesFit_of_lettersAt T hcupX hcup_r _ c ρ 0
    (lettersReadAt_privTurns rail trL slL dlL cb X hcupX hcup_r hcapX hcapR Pd lab c Q hPd hports htab hlp)

end Read

/-! ## One letter at every reference -/

section One

variable (ws : WordProgram) (rail : Letter → Bool) (trL : ℕ) (slL dlL : ℕ → Bool) (cb : ℕ → ℕ)

theorem refsOneLetter_catAll (P : DecoProgram) :
    ∀ xs : List (DecoSel R₀ ℕ), (∀ x ∈ xs, RefsOneLetter P x) → RefsOneLetter P (DecoSel.catAll xs)
  | [], _ => trivial
  | x :: xs, h => ⟨h x (by simp), refsOneLetter_catAll P xs fun y hy => h y (by simp [hy])⟩

theorem refsOneLetter_ref_one (P : DecoProgram) {j : ℕ} (hj : (P.word j).length ≤ 1) (m : ℕ) (b : Bool) :
    RefsOneLetter P (DecoSel.ref j m b : DecoSel R₀ ℕ) := by
  show (decoWordAt P j b).length ≤ 1
  cases b <;> simpa [decoWordAt] using hj

/-- **The oracle table of the evaluation expression refers to one letter at every table node off the strips**, on the
decorated program followed by any nodes `Q`, when the letters of the leaves read their copies. -/
theorem refsOneLetter_privTurnAt (Pd : DecoProgram) (lab : NodeLab R₀) (c : CExpr R₀.signature) (Q : DecoProgram)
    {e : ℕ × ℕ × CExpr R₀.signature} (he : e ∈ wordNodesFrom c 0 0) (l : ℕ)
    (s t : ℕ × Bool) (hsl : slL l = false)
    (hlp : l ≠ trL → IslNodes ws slL dlL cb (Pd ++ wordExtras ws lab c ++ Q) e.1 l t) :
    RefsOneLetter (R₀ := R₀) (Pd ++ wordExtras ws lab c ++ Q)
      (privTurnAt ws rail trL slL dlL cb Pd.length e.1 (.table l s t)) := by
  simp only [privTurnAt]
  by_cases hl : l = trL
  · rw [if_pos hl]
    show (decoWordAt (Pd ++ wordExtras ws lab c ++ Q) (Pd.length + e.1) true).length ≤ 1
    obtain ⟨hlt, -⟩ := getElem_wordNodesFrom c he
    rw [decoWordAt_append Q (by simp [wordExtras]; omega)]
    have h := congrArg List.length (word_wordExtras (ws := ws) Pd lab c he)
    simp only [List.length_map, List.length_singleton] at h
    simp [decoWordAt, h]
  · rw [if_neg hl, if_neg (by simp [hsl])]
    by_cases hd : dlL l = true
    · rw [if_pos hd]
      have hw : ∀ k < (portWordAt ws t).length,
          ((Pd ++ wordExtras ws lab c ++ Q).word (copyLetter (cb e.1) k)).length ≤ 1 := fun k hk => by
        have h := congrArg List.length ((hlp hl).2 hsl hd k hk)
        rw [List.length_map] at h
        rw [h]; simp
      refine refsOneLetter_catAll _ _ fun x hx => ?_
      obtain ⟨k, hk, hx⟩ := List.mem_flatMap.mp hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      have hk' := List.mem_range.mp hk
      rcases hx with rfl | rfl | rfl | rfl <;> exact refsOneLetter_ref_one _ (hw k hk') _ _
    · rw [if_neg hd]
      trivial

/-- **The oracle table of the evaluation expression refers to one letter at every table node**, read at every right
lift (the fact `hone`). -/
theorem hone_privTurns {R₀' RT' : RecordDatum L} {H : Type} [Group H]
    (T' : LiftedLetters RT' R₀'.letters H) (X' : CompressedExpansion R₀'.signature) (ws' : WordProgram)
    (Pd : DecoProgram) (lab : NodeLab R₀') (c : CExpr R₀'.signature) (Q : DecoProgram)
    (hlp : ∀ e ∈ wordNodesFrom c 0 0, ∀ l s t, e.2.2 = .table l s t → l ≠ trL →
      IslNodes ws slL dlL cb (Pd ++ wordExtras ws lab c ++ Q) e.1 l t) (ρ : H) :
    WordNodesFit T' X' ws' (fun _ J off => ∀ l s t, J = .table l s t → slL l = false →
      RefsOneLetter (Pd ++ wordExtras ws lab c ++ Q)
        (((privTurns ws rail trL slL dlL cb Pd.length c).lookup off).getD (.lit []))) ρ c 0 := by
  apply wordNodesFit_of_shapesAt T' X' ws' _ ρ c 0
  apply shapesAt_of_wordNodes _ c 0 0
  intro e he l s t hJ hsl
  rw [lookup_privTurns ws rail trL slL dlL cb Pd.length c he, Option.getD_some, hJ]
  exact refsOneLetter_privTurnAt ws rail trL slL dlL cb Pd lab c Q he l s t hsl (hlp e he l s t hJ)

end One

end SymPlGH.Paper.Section14Record
