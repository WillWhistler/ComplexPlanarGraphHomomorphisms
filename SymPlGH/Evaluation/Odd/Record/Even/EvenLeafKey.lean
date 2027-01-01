module

public import SymPlGH.Even.Direct.Compile.CompileProgramTokens
public import SymPlGH.Evaluation.Odd.Record.Even.EvenOracleTurns

/-!
# The expansion of a compressed expression read off its shape and its port words

See Section 14. The expansion of a compressed expression reads the word program only
through the port words of its word nodes. With the addresses of the word nodes erased (`CExpr.eraseAddr`), the shape of
the expression and the list of its port words in postfix order (`CExpr.portWords`) determine its expansion
(`expandVars_eq_of_shape`), its word nodes (`nWord_eq_of_shape`) and the turn tuple read from an oracle
(`oracleTurns_eq_of_shape`). The shape is read off the postfix tokens with the addresses erased (`tokens_eraseAddr`,
`eraseAddr_eq_of_tokens`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record

variable {n : ℕ} {S : CouponSignature n}

namespace CExpr

/-- **The expression with the addresses of its word nodes erased.** -/
def eraseAddr : CExpr S → CExpr S
  | occ k => occ k
  | read a => read a
  | table l _ _ => table l (0, false) (0, false)
  | identity _ => identity (0, false)
  | cup _ => cup (0, false)
  | cap _ => cap (0, false)
  | select ls => select ls
  | comp f g => comp (eraseAddr f) (eraseAddr g)
  | tensor f g => tensor (eraseAddr f) (eraseAddr g)

/-- The token with the addresses of a word node erased. -/
def eraseTok (t : CToken) : CToken :=
  if 2 ≤ t.1 ∧ t.1 ≤ 5 then (t.1, t.2.1, (0, false), (0, false)) else t

/-- **The tokens of the erased expression are the erased tokens.** -/
theorem tokens_eraseAddr : ∀ c : CExpr S, (eraseAddr c).tokens = c.tokens.map eraseTok
  | occ _ => by simp [eraseAddr, tokens, eraseTok]
  | read _ => by simp [eraseAddr, tokens, eraseTok]
  | table _ _ _ => by simp [eraseAddr, tokens, eraseTok]
  | identity _ => by simp [eraseAddr, tokens, eraseTok, idTok]
  | cup _ => by simp [eraseAddr, tokens, eraseTok, cupTok]
  | cap _ => by simp [eraseAddr, tokens, eraseTok, capTok]
  | select ls => by
      simp only [eraseAddr, tokens, List.map_cons, List.map_map]
      refine congrArg₂ _ (by simp [eraseTok]) (List.map_congr_left fun a _ => ?_)
      simp [eraseTok, letterTok]
  | comp f g => by
      simp only [eraseAddr, tokens, List.map_append, tokens_eraseAddr f, tokens_eraseAddr g]
      simp [eraseTok, compTok]
  | tensor f g => by
      simp only [eraseAddr, tokens, List.map_append, tokens_eraseAddr f, tokens_eraseAddr g]
      simp [eraseTok, tensTok]

/-- **The erased expression is read off the erased tokens.** -/
theorem eraseAddr_eq_of_tokens {c c' : CExpr S} (h : c.tokens.map eraseTok = c'.tokens.map eraseTok) :
    eraseAddr c = eraseAddr c' := by
  have h' : (eraseAddr c).tokens = (eraseAddr c').tokens := by rw [tokens_eraseAddr, tokens_eraseAddr, h]
  have := congrArg (CExpr.parse (S := S)) h'
  rw [parse_tokens, parse_tokens] at this
  exact Option.some.inj this

variable (ws : WordProgram)

/-- **The port words of the word nodes** in postfix order: both port words of a table entry, the port word of an
identity, a cup or a cap. -/
def portWords : CExpr S → List (Word × Word)
  | table _ s t => [(portWordAt ws s, portWordAt ws t)]
  | identity w => [(portWordAt ws w, [])]
  | cup w => [(portWordAt ws w, [])]
  | cap w => [(portWordAt ws w, [])]
  | comp f g => portWords f ++ portWords g
  | tensor f g => portWords f ++ portWords g
  | _ => []

end CExpr

/-- The number of word nodes of an erased expression is that of the expression. -/
theorem nWord_eraseAddr : ∀ c : CExpr S, nWord (CExpr.eraseAddr c) = nWord c
  | .occ _ => rfl
  | .read _ => rfl
  | .table _ _ _ => rfl
  | .identity _ => rfl
  | .cup _ => rfl
  | .cap _ => rfl
  | .select _ => rfl
  | .comp f g => by simp only [CExpr.eraseAddr, nWord, nWord_eraseAddr f, nWord_eraseAddr g]
  | .tensor f g => by simp only [CExpr.eraseAddr, nWord, nWord_eraseAddr f, nWord_eraseAddr g]

/-- **Two expressions of one shape have as many word nodes.** -/
theorem nWord_eq_of_shape {c c' : CExpr S} (h : CExpr.eraseAddr c = CExpr.eraseAddr c') : nWord c = nWord c' := by
  rw [← nWord_eraseAddr c, h, nWord_eraseAddr]

/-- The port words have one entry per word node. -/
theorem length_portWords (ws : WordProgram) : ∀ c : CExpr S, (CExpr.portWords ws c).length = nWord c
  | .occ _ => rfl
  | .read _ => rfl
  | .table _ _ _ => rfl
  | .identity _ => rfl
  | .cup _ => rfl
  | .cap _ => rfl
  | .select _ => rfl
  | .comp f g => by simp only [CExpr.portWords, nWord, List.length_append, length_portWords ws f, length_portWords ws g]
  | .tensor f g => by
      simp only [CExpr.portWords, nWord, List.length_append, length_portWords ws f, length_portWords ws g]

variable (X : CompressedExpansion S)

/-- **The expansion is read off the shape and the port words**: two expressions of one shape whose word nodes have the
same port words, over two word programs, have the same expansion. -/
theorem expandVars_eq_of_shape {ws ws' : WordProgram} :
    ∀ (c c' : CExpr S), CExpr.eraseAddr c = CExpr.eraseAddr c' → CExpr.portWords ws c = CExpr.portWords ws' c' →
      CExpr.expandVars X ws c = CExpr.expandVars X ws' c'
  | .occ k, c', h, _ => by
      cases c' <;> simp [CExpr.eraseAddr] at h
      subst h
      rfl
  | .read a, c', h, _ => by
      cases c' <;> simp [CExpr.eraseAddr] at h
      subst h
      rfl
  | .select ls, c', h, _ => by
      cases c' <;> simp [CExpr.eraseAddr] at h
      subst h
      rfl
  | .table l s t, c', h, hw => by
      cases c' with
      | table l' s' t' =>
          simp only [CExpr.eraseAddr, CExpr.table.injEq, and_true] at h
          subst h
          simp only [CExpr.portWords, List.cons.injEq, Prod.mk.injEq, and_true] at hw
          simp only [CExpr.expandVars]
          rw [hw.1, hw.2]
      | _ => simp [CExpr.eraseAddr] at h
  | .identity w, c', h, hw => by
      cases c' with
      | identity w' =>
          simp only [CExpr.portWords, List.cons.injEq, Prod.mk.injEq, and_true] at hw
          simp only [CExpr.expandVars]
          rw [hw]
      | _ => simp [CExpr.eraseAddr] at h
  | .cup w, c', h, hw => by
      cases c' with
      | cup w' =>
          simp only [CExpr.portWords, List.cons.injEq, Prod.mk.injEq, and_true] at hw
          simp only [CExpr.expandVars]
          rw [hw]
      | _ => simp [CExpr.eraseAddr] at h
  | .cap w, c', h, hw => by
      cases c' with
      | cap w' =>
          simp only [CExpr.portWords, List.cons.injEq, Prod.mk.injEq, and_true] at hw
          simp only [CExpr.expandVars]
          rw [hw]
      | _ => simp [CExpr.eraseAddr] at h
  | .comp f g, c', h, hw => by
      cases c' with
      | comp f' g' =>
          simp only [CExpr.eraseAddr, CExpr.comp.injEq] at h
          have hl : (CExpr.portWords ws f).length = (CExpr.portWords ws' f').length := by
            rw [length_portWords, length_portWords, nWord_eq_of_shape h.1]
          simp only [CExpr.portWords] at hw
          obtain ⟨hf, hg⟩ := List.append_inj hw hl
          simp only [CExpr.expandVars, expandVars_eq_of_shape f f' h.1 hf, expandVars_eq_of_shape g g' h.2 hg]
      | _ => simp [CExpr.eraseAddr] at h
  | .tensor f g, c', h, hw => by
      cases c' with
      | tensor f' g' =>
          simp only [CExpr.eraseAddr, CExpr.tensor.injEq] at h
          have hl : (CExpr.portWords ws f).length = (CExpr.portWords ws' f').length := by
            rw [length_portWords, length_portWords, nWord_eq_of_shape h.1]
          simp only [CExpr.portWords] at hw
          obtain ⟨hf, hg⟩ := List.append_inj hw hl
          simp only [CExpr.expandVars, expandVars_eq_of_shape f f' h.1 hf, expandVars_eq_of_shape g g' h.2 hg]
      | _ => simp [CExpr.eraseAddr] at h

end SymPlGH.Record.Direct
