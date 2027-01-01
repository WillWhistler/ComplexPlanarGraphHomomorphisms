module

public import SymPlGH.Even.Direct.TD.TDSlotRuns

/-!
# The typed oracle table of the route: one-run nodes and island leaves

Lemma 14.37, at the typed datum (Lemmas 14.24, 14.34 and 14.37). The turn coordinates of a
word node of the route read one run of the letters of its value from the left lift of the node, except at the leaf of
an island core: there the readers of every target letter `y` sit at `m, π m, π m, m` with `π` the permutation of `y`,
and `m` runs along the target word from the left lift of the node (`leafLiftsL`).

So the typed oracle table of the route (`tdOTabMix`) types the value of a word node at its offset in one pass over its
tokens from the left lift of the node (`typedToksZ`), and at an island leaf at the lifts of its letters
(`typedToksL`, `leafLiftsL` along the permutations of the first letters of its blocks, `leafFirsts`, read off the
permutations of the letters of the value, `valuePerms`). The left lifts of the word nodes are relative lifts of the root
(`wordLeftOffsets`), and the island leaves are the table nodes of a leaf label (`wordLeafFlags`).

The pass at the lifts of the letters gives the tokens of the typed term (`typedToksL_tokens`), so the table holds the
typed value of every offset (`otAt_tdOTabMix`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Odd.Record.EvenProg (DecoTok Tok)
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## The left lifts and the leaf flags of the word nodes -/

section Nodes

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (X : CompressedExpansion R₀.signature) (ws : WordProgram)

/-- **The relative left lifts of the word nodes of an expression**, in the order of the word nodes: at a word node the
inverse permutation of its output word, the lifts of the first arm of a tensor product moved by the inverse
permutation of the output word of the second arm (as `wordOffsets`). -/
def wordLeftOffsets : CExpr R₀.signature → List H
  | .table l s t => [(wordPerm T.σ (outLettersC X ws (.table l s t)))⁻¹]
  | .identity q => [(wordPerm T.σ (outLettersC X ws (.identity q)))⁻¹]
  | .cup q => [(wordPerm T.σ (outLettersC X ws (.cup q)))⁻¹]
  | .cap q => [(wordPerm T.σ (outLettersC X ws (.cap q)))⁻¹]
  | .comp f g => wordLeftOffsets f ++ wordLeftOffsets g
  | .tensor f g => (wordLeftOffsets f).map (· * (wordPerm T.σ (outLettersC X ws g))⁻¹) ++ wordLeftOffsets g
  | _ => []

/-- **The island leaves among the word nodes of an expression**, in the order of the word nodes: the table nodes of a
leaf label. -/
def wordLeafFlags (isLeaf : ℕ → Bool) : CExpr R₀.signature → List Bool
  | .table l _ _ => [isLeaf l]
  | .identity _ => [false]
  | .cup _ => [false]
  | .cap _ => [false]
  | .comp f g => wordLeafFlags isLeaf f ++ wordLeafFlags isLeaf g
  | .tensor f g => wordLeafFlags isLeaf f ++ wordLeafFlags isLeaf g
  | _ => []

end Nodes

/-! ## The lifts of the letters of an island leaf -/

section Leaf

variable {H : Type} [Group H]

/-- **The lifts of the readers of an island leaf** from a lift, along the permutations of its target letters: the
readers of a target letter of permutation `π` at `m, π m, π m, m`, the next letter from `π m`. -/
def leafLiftsL : H → List H → List H
  | _, [] => []
  | m, π :: πs => [m, π * m, π * m, m] ++ leafLiftsL (π * m) πs

/-- **The first entries of the blocks of four of a list**, `1` past its end. -/
def leafFirsts (ps : List H) : List H := (List.range ((ps.length + 3) / 4)).map fun b => ps.getD (4 * b) 1

end Leaf

/-! ## The typed tokens at the lifts of the letters -/

section Toks

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters RT R₀.letters H) (lo : Letter → Fin R₀.letters)
  (hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a) (P : DecoProgram)

omit [Group H] [Fintype H] in
/-- **The number of letters of a token**: those of the selected word of a literal, of the decorated word of the port
of a reference; none for a concatenation and a duplicated reference. -/
def tokLen {G : Type} (t : DecoTok R₀ G) : ℕ :=
  if t.1 = 0 then t.2.1.length else if t.1 = 1 then (decoWordAt P t.2.2.1 t.2.2.2.2).length else 0

/-- **The typed token of a token at the lifts of its letters**: a literal by its letters typed at their lifts, a
reference by the reference to the typed port at the lift of its first letter (`1` without letters), a concatenation
kept, a duplicated reference by the empty literal. -/
def oracleTokL (ls : List H) (t : DecoTok R₀ RT.Perms) : Tok RT :=
  if t.1 = 0 then (0, T.selWordL R₀.readerCount hreaders t.2.1 ls, 0, default, false)
  else oracleTok T lo hreaders P (if t.1 = 1 then refLiftL P t.2.2.1 t.2.2.2.2 ls else 1) t

/-- **The typed tokens at the lifts of their letters**: every token typed at the lifts after the letters of the tokens
before it. -/
def typedToksL : List H → List (DecoTok R₀ RT.Perms) → List (Tok RT)
  | _, [] => []
  | ls, t :: ts => oracleTokL T lo hreaders P ls t :: typedToksL (ls.drop (tokLen P t)) ts

/-- **The pass at the lifts of the letters over the tokens of a term followed by other tokens** gives the tokens of
the typed term, then the other tokens typed at the lifts after the letters of the term. -/
theorem typedToksL_append_tokens : ∀ (σs : DecoSel R₀ RT.Perms) (ls : List H) (rest : List (DecoTok R₀ RT.Perms)),
    typedToksL T lo hreaders P ls (σs.tokens ++ rest) = (typedSelL T lo hreaders P σs ls).tokens ++
      typedToksL T lo hreaders P (ls.drop (decoSelLetters lo P σs).length) rest
  | .lit s, ls, rest => by
      simp [DecoSel.tokens, typedToksL, oracleTokL, tokLen, typedSelL, decoSelLetters, EvenProg.litTok]
  | .ref j g b, ls, rest => by
      simp [DecoSel.tokens, typedToksL, oracleTokL, oracleTok, tokLen, typedSelL, decoSelLetters, EvenProg.refTok]
  | .cat x y, ls, rest => by
      simp only [DecoSel.tokens, List.append_assoc, typedToksL_append_tokens x ls,
        typedToksL_append_tokens y _, typedSelL, decoSelLetters, List.length_append, List.drop_drop,
        List.cons_append, List.nil_append, typedToksL, oracleTokL, oracleTok, tokLen]
      simp
  | .dupRef t j g b, ls, rest => by
      simp [DecoSel.tokens, typedToksL, oracleTokL, oracleTok, tokLen, typedSelL, decoSelLetters, EvenProg.litTok]

/-- **The pass at the lifts of the letters over the tokens of a term gives the tokens of the typed term.** -/
theorem typedToksL_tokens (σs : DecoSel R₀ RT.Perms) (ls : List H) :
    typedToksL T lo hreaders P ls σs.tokens = (typedSelL T lo hreaders P σs ls).tokens := by
  simpa [typedToksL] using typedToksL_append_tokens T lo hreaders P σs ls []

omit [Fintype H] in
/-- **The permutations of the letters of a token**: those of the letters of a literal; at a reference the permutation
of its word at its first letter, `1` at the others; none for a concatenation and a duplicated reference. -/
def tokPerms (t : DecoTok R₀ RT.Perms) : List H :=
  if t.1 = 0 then (t.2.1.map Sigma.fst).map T.σ
  else if t.1 = 1 then (List.range (tokLen P t)).map fun i => if i = 0 then tokPerm T lo P t else 1
  else []

omit [Fintype H] in
/-- **The permutations of the letters of a list of tokens**, token by token. -/
def valuePerms (ts : List (DecoTok R₀ RT.Perms)) : List H := ts.flatMap (tokPerms T lo P)

/-- **The typed oracle table of the route** of a list of the values of an oracle by offset: the offsets kept; the
value at an offset of an island leaf (`flags`) typed at the lifts of its letters from the left lift of its word node
(`leafLiftsL` along the permutations of the first letters of its blocks), every other value typed in one pass over its
tokens from the left lift of its word node. -/
def tdOTabMix (turns : List (ℕ × DecoSel R₀ RT.Perms)) (lifts : List H) (flags : List Bool) : EvenProg.OTab RT :=
  (turns.map Prod.fst, turns.map fun p =>
    if flags.getD p.1 false then
      typedToksL T lo hreaders P (leafLiftsL (lifts.getD p.1 1) (leafFirsts (valuePerms T lo P p.2.tokens)))
        p.2.tokens
    else typedToksZ T lo hreaders P (lifts.getD p.1 1) p.2.tokens)

/-- **The typed oracle table of the route holds the typed values of the oracle**: at an offset of an island leaf the
tokens of its value typed at the lifts of its letters, at every other offset the tokens of its value typed from the
left lift of its word node. -/
theorem otAt_tdOTabMix (turns : List (ℕ × DecoSel R₀ RT.Perms)) (lifts : List H) (flags : List Bool) (off : ℕ) :
    EvenProg.otAt (tdOTabMix T lo hreaders P turns lifts flags) off =
      if flags.getD off false then
        (typedSelL T lo hreaders P ((turns.lookup off).getD (.lit []))
          (leafLiftsL (lifts.getD off 1)
            (leafFirsts (valuePerms T lo P ((turns.lookup off).getD (.lit [])).tokens)))).tokens
      else (typedSelZ T lo hreaders P ((turns.lookup off).getD (.lit [])) (lifts.getD off 1)).tokens := by
  induction turns with
  | nil =>
      simp [EvenProg.otAt, tdOTabMix, typedSelL, typedSelZ, EvenProg.litTok, LiftedLetters.selWordL,
        LiftedLetters.selWord]
  | cons p rest ih =>
      obtain ⟨k, v⟩ := p
      by_cases hk : k = off
      · subst hk
        simp [EvenProg.otAt, tdOTabMix, typedToksL_tokens, typedToksZ_tokens, List.lookup]
      · have h1 : List.idxOf off (k :: rest.map Prod.fst) = List.idxOf off (rest.map Prod.fst) + 1 :=
          List.idxOf_cons_ne _ hk
        have h2 : List.lookup off ((k, v) :: rest) = List.lookup off rest := by
          simp only [List.lookup, beq_false_of_ne (Ne.symm hk)]
        simp only [EvenProg.otAt, tdOTabMix, List.map_cons] at ih ⊢
        rw [h1, h2, List.getElem?_cons_succ]
        exact ih

end Toks

end SymPlGH.Record.Direct
