module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenEntryProgram
public import SymPlGH.Evaluation.Odd.Record.Even.EvenWalkTok

/-!
# The sizes of the parts of the environment

Lemma 14.37: the bounds of the walk are taken in the size of its
environment. The tokens of the term, the nodes of the program and the tokens of the oracle values are parts of the
environment, so their numbers and sizes are at most the size of the environment (`toks_length_le_env`,
`prog_length_le_env`, `otAt_length_le`, `otAt_tok_size_le`); a token of size at most `S` has an explicit word of at
most `S` letters and a node below `2 ^ S` (`tok_fields_le`), so the oracle values have small tokens
(`smallToks_otAt`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record.EvenProg

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (CToken ctokenBits DecoProgram decoNodeBits decoProgramBits)
open SymPlGH.Record.Direct.CompileProg (NB BB)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}

/-- The size of the first component is at most the size of a pair. -/
theorem size_fst_le {α β : Type} (ea : BitEncoding α) (eb : BitEncoding β) (v : α × β) :
    ea.size v.1 ≤ (prodBitEncoding ea eb).size v := by
  rw [prodBitEncoding_size]
  omega

/-- The size of the second component is at most the size of a pair. -/
theorem size_snd_le {α β : Type} (ea : BitEncoding α) (eb : BitEncoding β) (v : α × β) :
    eb.size v.2 ≤ (prodBitEncoding ea eb).size v := by
  rw [prodBitEncoding_size]
  omega

/-! ## Tokens of small size -/

/-- **A token of size at most `S`** has an explicit word of at most `S` letters and a node of at most `S` bits. -/
theorem tok_fields_le (t : Tok R) : t.2.1.length ≤ (tokBits R).size t ∧ Nat.size t.2.2.1 ≤ (tokBits R).size t := by
  obtain ⟨a, s, i, g, b⟩ := t
  have h1 := length_le_listBitEncodingSize (slotBits (R := R)) s
  have e : (selWordBits (R := R)).size s = (listBitEncoding (slotBits (R := R))).size s := rfl
  simp only [tokBits, decoTokBits, prodBitEncoding_size, natBitEncoding_size_eq_natSize]
  omega

/-- **The tokens of a term of size at most `S` are small** for `S` letters and nodes below `2 ^ S`. -/
theorem smallToks_of_size {S : ℕ} (σ : DecoSel R R.Perms) (h : ∀ t ∈ σ.tokens, (tokBits R).size t ≤ S) :
    SmallToks S (2 ^ S - 1) σ := by
  intro t ht
  obtain ⟨h1, h2⟩ := tok_fields_le t
  have h3 := h t ht
  have h4 : t.2.2.1 < 2 ^ S := Nat.size_le.mp (h2.trans h3)
  exact ⟨h1.trans h3, by omega⟩

/-! ## The oracle tables -/

/-- A token of the table at an offset is a token of an entry of the table or the empty literal. -/
theorem otAt_mem {o : OTab R} {off : ℕ} {t : Tok R} (ht : t ∈ otAt o off) :
    (∃ ts ∈ o.2, t ∈ ts) ∨ t = litTok [] := by
  unfold otAt at ht
  rcases h : o.2[o.1.idxOf off]? with _ | ts
  · rw [h] at ht
    simp only [Option.getD_none, List.mem_singleton] at ht
    exact Or.inr ht
  · rw [h] at ht
    exact Or.inl ⟨ts, List.mem_of_getElem? h, ht⟩

/-- **The oracle value at an offset has at most as many tokens as the size of its table, or one.** -/
theorem otAt_length_le (o : OTab R) (off : ℕ) : (otAt o off).length ≤ (otabBits R).size o + 1 := by
  unfold otAt
  rcases h : o.2[o.1.idxOf off]? with _ | ts
  · simp
  · simp only [Option.getD_some]
    have h1 : ts.length ≤ (termBits R).size ts := length_le_listBitEncodingSize (tokBits R) ts
    have h2 := elementSize_le_listBitEncodingSize (termBits R) (List.mem_of_getElem? h)
    have h3 := size_snd_le (listBitEncoding NB) (listBitEncoding (termBits R)) o
    simp only [otabBits] at h3 ⊢
    omega

/-- **The tokens of the oracle value at an offset are at most the size of its table**, or the token of the empty
word. -/
theorem otAt_tok_size_le (o : OTab R) (off : ℕ) :
    ∀ t ∈ otAt o off, (tokBits R).size t ≤ (otabBits R).size o + (tokBits R).size (litTok []) := by
  intro t ht
  rcases otAt_mem ht with ⟨ts, hts, htt⟩ | rfl
  · have h1 : (tokBits R).size t ≤ (termBits R).size ts := elementSize_le_listBitEncodingSize (tokBits R) htt
    have h2 := elementSize_le_listBitEncodingSize (termBits R) hts
    have h3 := size_snd_le (listBitEncoding NB) (listBitEncoding (termBits R)) o
    simp only [otabBits] at h3 ⊢
    omega
  · omega

/-! ## The parts of the environment -/

section Env

variable (T : EvenTables M hsize Λ val) (LB : LedgerOps Λ) (Gl : List ℕ) {d : ℕ}

/-- The number of tokens is at most the size of the environment. -/
theorem toks_length_le_env (env : WEnv T Gl d) : env.1.1.1.length ≤ (wenvBits T LB Gl d).size env := by
  have h1 := length_le_listBitEncodingSize ctokenBits env.1.1.1
  have e := prodBitEncoding_size (prodBitEncoding (prodBitEncoding (listBitEncoding ctokenBits)
    (listBitEncoding (arecBits R))) (listBitEncoding (finBitEncoding d))) (prodBitEncoding (prodBitEncoding
      (rctxBits T LB) (listBitEncoding (tabBits T LB (restKeyCard R Gl.length))))
      (prodBitEncoding SymPlGH.Record.Direct.CompileProg.wIsB (prodBitEncoding (otabBits R) (otabBits R)))) env
  have e1 := prodBitEncoding_size (prodBitEncoding (listBitEncoding ctokenBits) (listBitEncoding (arecBits R)))
    (listBitEncoding (finBitEncoding d)) env.1
  have e2 := prodBitEncoding_size (listBitEncoding ctokenBits) (listBitEncoding (arecBits R)) env.1.1
  change _ ≤ (prodBitEncoding (prodBitEncoding (prodBitEncoding (listBitEncoding ctokenBits)
    (listBitEncoding (arecBits R))) (listBitEncoding (finBitEncoding d))) (prodBitEncoding (prodBitEncoding
      (rctxBits T LB) (listBitEncoding (tabBits T LB (restKeyCard R Gl.length))))
      (prodBitEncoding SymPlGH.Record.Direct.CompileProg.wIsB (prodBitEncoding (otabBits R) (otabBits R))))).size env
  omega

/-- The encoding of the environment, spelled out. -/
theorem wenv_size_eq (env : WEnv T Gl d) : (wenvBits T LB Gl d).size env =
    2 * (2 * (2 * (listBitEncoding ctokenBits).size env.1.1.1 + 1 + (listBitEncoding (arecBits R)).size env.1.1.2) + 1 +
      (listBitEncoding (finBitEncoding d)).size env.1.2) + 1 +
    (2 * (2 * (rctxBits T LB).size env.2.1.1 + 1 +
        (listBitEncoding (tabBits T LB (restKeyCard R Gl.length))).size env.2.1.2) + 1 +
      (2 * SymPlGH.Record.Direct.CompileProg.wIsB.size env.2.2.1 + 1 +
        (2 * (otabBits R).size env.2.2.2.1 + 1 + (otabBits R).size env.2.2.2.2))) := by
  simp only [wenvBits, prodBitEncoding_size]

/-- The length of the program is at most the size of the environment. -/
theorem prog_length_le_env (env : WEnv T Gl d) : env.2.1.1.1.1.length ≤ (wenvBits T LB Gl d).size env := by
  have h1 := length_le_listBitEncodingSize decoNodeBits env.2.1.1.1.1
  have e1 : decoProgramBits.size env.2.1.1.1.1 = (listBitEncoding decoNodeBits).size env.2.1.1.1.1 := rfl
  have h2 : decoProgramBits.size env.2.1.1.1.1 ≤ (dctxBits R).size env.2.1.1.1 := size_fst_le _ _ _
  have h3 : (dctxBits R).size env.2.1.1.1 ≤ (rctxBits T LB).size env.2.1.1 := size_fst_le _ _ _
  rw [wenv_size_eq]
  omega

/-- The size of the output table is at most the size of the environment. -/
theorem or_size_le_env (env : WEnv T Gl d) : (otabBits R).size env.2.2.2.1 ≤ (wenvBits T LB Gl d).size env := by
  rw [wenv_size_eq]
  omega

end Env

/-- **A term whose tokens are those of an oracle value at an offset has small tokens** and at most the size of the
table and one tokens. -/
theorem smallToks_otAt (o : OTab R) (off : ℕ) (σ : DecoSel R R.Perms) (hσ : σ.tokens = otAt o off) :
    SmallToks ((otabBits R).size o + (tokBits R).size (litTok [])) (2 ^ ((otabBits R).size o +
      (tokBits R).size (litTok [])) - 1) σ ∧ ntok σ ≤ (otabBits R).size o + 1 := by
  refine ⟨smallToks_of_size σ fun t ht => otAt_tok_size_le o off t (hσ ▸ ht), ?_⟩
  show σ.tokens.length ≤ _
  rw [hσ]
  exact otAt_length_le o off


/-- A token has at most one kind. -/
theorem tokKinds_length_le (t : CToken) : (tokKinds R t).length ≤ 1 := by
  unfold tokKinds
  split_ifs <;> simp

/-- **A term reads at most one variable per token.** -/
theorem nVars_le_tokens (c : SymPlGH.Record.Direct.CExpr R.signature) : nVars c ≤ c.tokens.length := by
  rw [nVars, varKinds_eq_flatMap]
  generalize c.tokens = l
  induction l with
  | nil => simp
  | cons t l ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons]
      have := tokKinds_length_le (R := R) t
      omega

end SymPlGH.Evaluation.Odd.Record.EvenProg
