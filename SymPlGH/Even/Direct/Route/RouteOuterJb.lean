module

public import SymPlGH.Even.Direct.RouteStrip.RouteStripJb

/-!
# The nodes read at the word tables of the outer identities of a word subdivision

See Lemma 14.36 (the outer identities of a word subdivision read the two runs of the strip
value of the subdivision) and Lemma 14.37 (every island strip reads the two runs of one node; the postfix
tokens and the word offsets).

The word token numbered `o` of a list of tokens (`wordTokAt`) is the token with `o` word tokens before it
(`wordTokAt_take`). The tokens of a subterm sit among those of the term from its first token (`subAt_tokens_split`),
and the first token of an expression is never that of a tensor product (`tokens_head_tag`). So the word subdivision of
an outer identity at the word offset `o` is found from the tokens: at the right outer identity the token after it is
that of a tensor product and the root of its word subdivision is three tokens further; at the left outer identity the
table of its word subdivision is the word node before it. The node read at the word table of an outer identity
(`routeOuterJbAt`) is the node of the strip value of its word subdivision, in the orientation `true` at the left outer
identity and `false` at the right one (`routeOuterJbAt_strip`, `routeOuterJbAt_reached`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record.EvenProg

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (CExpr CToken ctokenBits idTok tensTok compTok typedSelL tdOracleL tableOracle normTurns
  DecoProgram)
open SymPlGH.Record.Direct.CompileProg (NB BB ifProgram ifProgram_run)

section Tokens

/-- **The positions of the word tokens of a list of tokens**, in order. -/
def wordPositions (ts : List CToken) : List ℕ :=
  ((ts.mapIdx fun i t => (i, t)).filter fun p => decide (wordInd p.2 = 1)).map Prod.fst

/-- **The position of the word token numbered `o`**: the index of the token with `o` word tokens before it. -/
def wordTokAt (ts : List CToken) (o : ℕ) : ℕ := (wordPositions ts).getD o 0

/-- The word indicator is at most one. -/
theorem wordInd_le_one (t : CToken) : wordInd t ≤ 1 := by
  unfold wordInd
  split <;> omega

/-- The word positions of a list after a first token: the first if it is a word token, then those of the rest moved
by one. -/
theorem wordPositions_cons (t : CToken) (ts : List CToken) :
    wordPositions (t :: ts) = (if wordInd t = 1 then [0] else []) ++ (wordPositions ts).map (· + 1) := by
  have h : (ts.mapIdx fun i t => (i + 1, t)) = (ts.mapIdx fun i t => (i, t)).map fun p => (p.1 + 1, p.2) := by
    apply List.ext_getElem <;> simp
  unfold wordPositions
  rw [List.mapIdx_cons, List.filter_cons, h, List.filter_map, List.map_map]
  by_cases ht : wordInd t = 1 <;> simp [ht, Function.comp_def]

/-- **A word token is the word token numbered by the word tokens before it.** -/
theorem wordTokAt_take (ts : List CToken) : ∀ u, u < ts.length → wordInd (ts.getD u default) = 1 →
    wordTokAt ts ((ts.take u).map wordInd).sum = u := by
  suffices key : ∀ u, u < ts.length → wordInd (ts.getD u default) = 1 →
      (wordPositions ts)[((ts.take u).map wordInd).sum]? = some u by
    intro u h hw
    rw [wordTokAt, List.getD_eq_getElem?_getD, key u h hw]
    rfl
  induction ts with
  | nil => intro u h; simp at h
  | cons t ts ih =>
      intro u h hw
      rw [wordPositions_cons]
      cases u with
      | zero =>
          simp only [List.getD_cons_zero] at hw
          simp [hw]
      | succ u =>
          have ih' := ih u (by simp at h; omega) (by simpa using hw)
          rw [List.take_succ_cons, List.map_cons, List.sum_cons]
          by_cases ht : wordInd t = 1
          · rw [ite_eq_left_of_eq_true _ _ (eq_true ht), ht, List.singleton_append, add_comm, List.getElem?_cons_succ,
              List.getElem?_map, ih']
            rfl
          · have h0 : wordInd t = 0 := by have := wordInd_le_one t; omega
            rw [ite_eq_right_of_eq_false _ _ (eq_false ht), h0, List.nil_append, Nat.zero_add, List.getElem?_map, ih']
            rfl

/-- **A word token after a list of tokens** is the word token numbered by the word tokens of the list. -/
theorem wordTokAt_mid (A B : List CToken) (t : CToken) (ht : wordInd t = 1) :
    wordTokAt (A ++ t :: B) (A.map wordInd).sum = A.length := by
  have h := wordTokAt_take (A ++ t :: B) A.length (by simp) (by simp [ht])
  rwa [List.take_left' rfl] at h

/-- The token after a list of tokens is read at the length of the list. -/
theorem getD_mid (A B : List CToken) (t d : CToken) : (A ++ t :: B).getD A.length d = t := by
  simp [List.getD_eq_getElem?_getD]

variable {n : ℕ} {S : CouponSignature n}

/-- **The tokens of a subterm sit among the tokens of the term from its first token.** -/
theorem subAt_tokens_split {c s : CExpr S} {q₀ v₀ q v : ℕ} (h : SubAt c q₀ v₀ s q v) :
    ∃ L₁ L₂ : List CToken, c.tokens = L₁ ++ s.tokens ++ L₂ ∧ q₀ + L₁.length = q := by
  induction h with
  | refl => exact ⟨[], [], by simp, by simp⟩
  | @compL f g q' v' _ ih =>
      obtain ⟨L₁, L₂, e, hl⟩ := ih
      exact ⟨L₁, g.tokens ++ [compTok] ++ L₂, by rw [e]; simp [CExpr.tokens], hl⟩
  | @compR f g q' v' _ ih =>
      obtain ⟨L₁, L₂, e, hl⟩ := ih
      exact ⟨L₁ ++ f.tokens, [compTok] ++ L₂, by rw [e]; simp [CExpr.tokens], by rw [List.length_append]; omega⟩
  | @tens_l f g q' v' _ ih =>
      obtain ⟨L₁, L₂, e, hl⟩ := ih
      exact ⟨L₁, g.tokens ++ [tensTok] ++ L₂, by rw [e]; simp [CExpr.tokens], hl⟩
  | @tens_r f g q' v' _ ih =>
      obtain ⟨L₁, L₂, e, hl⟩ := ih
      exact ⟨L₁ ++ f.tokens, [tensTok] ++ L₂, by rw [e]; simp [CExpr.tokens], by rw [List.length_append]; omega⟩

/-- **The first token of an expression is not the token of a tensor product.** -/
theorem tokens_head_tag (s : CExpr S) : ∃ t rest, s.tokens = t :: rest ∧ t.1 ≠ 9 := by
  induction s with
  | comp f g ihf _ =>
      obtain ⟨t, r, h, ht⟩ := ihf
      exact ⟨t, r ++ g.tokens ++ [compTok], by simp [CExpr.tokens, h], ht⟩
  | tensor f g ihf _ =>
      obtain ⟨t, r, h, ht⟩ := ihf
      exact ⟨t, r ++ g.tokens ++ [tensTok], by simp [CExpr.tokens, h], ht⟩
  | select ls => exact ⟨_, _, rfl, by simp⟩
  | _ => exact ⟨_, [], rfl, by simp⟩

end Tokens

section Route

variable {L : ExactFieldPresentation} {RT : RecordDatum L} {laws : RT.Laws} {M : MoritaLines RT laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} {Tb : EvenTables M hsize Λ val}
  {Gl : List ℕ} {R₀ : RecordDatum L} {H : Type} [Group H] [Fintype H] [DecidableEq H] {d : ℕ}

/-- **The node read at the word table of an outer identity at the word offset `o`** (Lemma 14.36): where the
token after the word token numbered `o` is that of a tensor product (a right outer identity), the node of the key at
the root of its word subdivision three tokens further, in the orientation `false`; otherwise (a left outer identity)
the node of the key of the value of the oracle table at the word offset `o - 1` of the table of its word subdivision,
in the orientation `true`. -/
def routeOuterJbAt (LB : LedgerOps Λ) (e : WEnvL Tb Gl R₀ H d) (o : ℕ) : ℕ × Bool :=
  if (tokAt e.1.1.1 (wordTokAt e.1.1.1 o + 1)).1 = 9 then
    ((routeStripJbAt LB e (wordTokAt e.1.1.1 o + 3)).1, false)
  else ((stripKeyOfToks H (otAt e.2.2.2.2.1 (o - 1))).1, true)

/-- **The nodes read at the outer identities of a word subdivision are the node of its strip value**
(Lemmas 14.36 and 14.37): at a word subdivision of the expression of the environment whose first
token is `q`, where the key
of the oracle table at its word offset is `(n, false)`, the node read at its left outer identity (one word node later)
is `(n, true)` and at its right outer identity (after the left one and the child) `(n, false)`. -/
theorem routeOuterJbAt_strip (LB : LedgerOps Λ) {T : LiftedLetters RT R₀.letters H}
    {act : H → RT.Perms → RT.Perms} {X : SymPlGH.Record.Direct.CompressedExpansion R₀.signature}
    {letterP : Program (ℕ × Bool) ℕ SymPlGH.Record.Direct.CompileProg.PB SymPlGH.Record.Direct.CompileProg.NB}
    {letter_run : ∀ x, letterP.run x = (X.letterOf x).val} {code : RT.Perms ↪ Fin d} {d₀ : ℕ}
    {code₀ : R₀.Perms ↪ Fin d₀} {c : CExpr R₀.signature} {P₀ : SymPlGH.Record.Direct.DecoProgram}
    {y : List (Fin d)} {b : TDBase Tb Gl} {e : WEnvL Tb Gl R₀ H d}
    (he : (envLP Tb LB Gl T X letterP letter_run code act code₀).run (((c, P₀), y), b) = e)
    {l : ℕ} {a b' w₁ w₂ : ℕ × Bool} {C : CExpr R₀.signature} {q v n : ℕ}
    (hs : SubAt c 0 0 (.comp (.table l a b') (.tensor (.identity w₁) (.tensor C (.identity w₂)))) q v)
    (hkey : stripKeyOfToks H (otAt e.2.2.2.2.1 ((c.tokens.take q).map wordInd).sum) = (n, false)) :
    routeOuterJbAt LB e (((c.tokens.take q).map wordInd).sum + 1) = (n, true) ∧
      routeOuterJbAt LB e (((c.tokens.take q).map wordInd).sum + 1 + 1 + nWord C) = (n, false) := by
  have htoks : e.1.1.1 = c.tokens := by rw [← he, envLP_run]
  obtain ⟨L₁, L₂, hc, hl⟩ := subAt_tokens_split hs
  obtain ⟨t₀, r₀, hC, ht₀⟩ := tokens_head_tag C
  have hst : (CExpr.comp (.table l a b') (.tensor (.identity w₁) (.tensor C (.identity w₂)))).tokens =
      [(2, l, a, b'), idTok w₁] ++ C.tokens ++ [idTok w₂, tensTok, tensTok, compTok] := by
    simp [CExpr.tokens]
  have hq : L₁.length = q := by omega
  have hW : ((c.tokens.take q).map wordInd).sum = (L₁.map wordInd).sum := by
    rw [hc, ← hq, List.append_assoc, List.take_left' rfl]
  have hroot : routeStripJbAt LB e (q + C.tokens.length + 5) = (n, false) := by
    have hr := routeOffAt_root (LB := LB) he hs
    have hrt : rootAt q (CExpr.comp (.table l a b') (.tensor (.identity w₁) (.tensor C (.identity w₂)))) =
        q + C.tokens.length + 5 := by
      simp only [rootAt, hst, List.length_append, List.length_cons, List.length_nil]
      omega
    unfold routeStripJbAt
    rw [← hrt, hr, hkey]
  rw [hW] at hkey ⊢
  constructor
  · -- the left outer identity: the word token after the table of the subdivision
    have h₁ : e.1.1.1 = (L₁ ++ [(2, l, a, b')]) ++ idTok w₁ :: (C.tokens ++ [idTok w₂, tensTok, tensTok, compTok] ++ L₂)
      := by rw [htoks, hc, hst]; simp
    have h₂ : e.1.1.1 = (L₁ ++ [(2, l, a, b')] ++ [idTok w₁]) ++
        t₀ :: (r₀ ++ [idTok w₂, tensTok, tensTok, compTok] ++ L₂) := by rw [htoks, hc, hst, hC]; simp
    have hu : wordTokAt e.1.1.1 ((L₁.map wordInd).sum + 1) = L₁.length + 1 := by
      have h := wordTokAt_mid (L₁ ++ [(2, l, a, b')]) (C.tokens ++ [idTok w₂, tensTok, tensTok, compTok] ++ L₂)
        (idTok w₁) (by simp [wordInd])
      rw [← h₁] at h
      have hs₁ : ((L₁ ++ [(2, l, a, b')]).map wordInd).sum = (L₁.map wordInd).sum + 1 := by simp [wordInd]
      rw [hs₁] at h
      rw [h, List.length_append, List.length_singleton]
    have hnext : (tokAt e.1.1.1 (L₁.length + 1 + 1)).1 ≠ 9 := by
      have hlen : (L₁ ++ [(2, l, a, b')] ++ [idTok w₁]).length = L₁.length + 1 + 1 := by simp
      rw [tokAt, h₂, ← hlen, getD_mid]
      exact ht₀
    unfold routeOuterJbAt
    rw [hu, ite_eq_right_of_eq_false _ _ (eq_false hnext), Nat.add_sub_cancel, hkey]
  · -- the right outer identity: the word token after the left one and the child
    have h₁ : e.1.1.1 = (L₁ ++ [(2, l, a, b'), idTok w₁] ++ C.tokens) ++ idTok w₂ :: ([tensTok, tensTok, compTok] ++ L₂)
      := by rw [htoks, hc, hst]; simp
    have h₂ : e.1.1.1 = (L₁ ++ [(2, l, a, b'), idTok w₁] ++ C.tokens ++ [idTok w₂]) ++
        tensTok :: (tensTok :: compTok :: L₂) := by rw [htoks, hc, hst]; simp
    have hsum : ((L₁ ++ [(2, l, a, b'), idTok w₁] ++ C.tokens).map wordInd).sum =
        (L₁.map wordInd).sum + 1 + 1 + nWord C := by
      simp only [List.map_append, List.sum_append, nWord_tokens]
      simp [wordInd]
    have hlen : (L₁ ++ [(2, l, a, b'), idTok w₁] ++ C.tokens).length = q + C.tokens.length + 2 := by simp; omega
    have hu : wordTokAt e.1.1.1 ((L₁.map wordInd).sum + 1 + 1 + nWord C) = q + C.tokens.length + 2 := by
      have h := wordTokAt_mid (L₁ ++ [(2, l, a, b'), idTok w₁] ++ C.tokens) ([tensTok, tensTok, compTok] ++ L₂)
        (idTok w₂) (by simp [wordInd])
      rw [← h₁, hsum, hlen] at h
      exact h
    have hnext : (tokAt e.1.1.1 (q + C.tokens.length + 2 + 1)).1 = 9 := by
      have hlen' : (L₁ ++ [(2, l, a, b'), idTok w₁] ++ C.tokens ++ [idTok w₂]).length =
          q + C.tokens.length + 2 + 1 := by
        rw [List.length_append, hlen, List.length_singleton]
      rw [tokAt, h₂, ← hlen', getD_mid]
    unfold routeOuterJbAt
    rw [hu, ite_eq_left_of_eq_true _ _ (eq_true hnext),
      show q + C.tokens.length + 2 + 3 = q + C.tokens.length + 5 by omega, hroot]

/-- **The nodes read at the outer identities of a reached word subdivision of a core**
(Lemmas 14.36 and 14.37): under the premises of `routeStripJbAt_reached`, the strip value of a
reached word subdivision reads a node
`n` forward and then as its dual, and the node read at its left outer identity (at the word offset after its table) is
`(n, true)` and at its right outer identity (after the left one and the child) `(n, false)`. -/
theorem routeOuterJbAt_reached (LB : LedgerOps Λ) {T : SymPlGH.Evaluation.Odd.Record.LiftedLetters RT R₀.letters H}
    {act : H → RT.Perms → RT.Perms} {X : SymPlGH.Record.Direct.CompressedExpansion R₀.signature}
    {letterP : Program (ℕ × Bool) ℕ SymPlGH.Record.Direct.CompileProg.PB NB}
    {letter_run : ∀ x, letterP.run x = (X.letterOf x).val} {code : RT.Perms ↪ Fin d} {d₀ : ℕ}
    {code₀ : R₀.Perms ↪ Fin d₀} {c : SymPlGH.Record.Direct.CExpr R₀.signature} {P₀ : DecoProgram}
    {y : List (Fin d)} {b : TDBase Tb Gl} {e : WEnvL Tb Gl R₀ H d}
    (he : (envLP Tb LB Gl T X letterP letter_run code act code₀).run (((c, P₀), y), b) = e)
    {R' : RecordDatum L} {laws' : R'.Laws} {M' : MoritaLines R' laws'} {hsize' : ∀ b, 0 < M'.size b}
    {Λ' : Type} [CommGroup Λ'] {val' : Λ' →* L.Kˣ} {readers : Fin R₀.letters → ℕ} {d' : ℕ}
    {mv : R'.Perms → H → List (Σ a : Fin R₀.letters, Fin (readers a)) → List (Σ a : Fin R₀.letters, Fin (readers a))}
    {N qz : ℕ} (Wk : CoreWalk R' R₀.signature H d' mv (Fin N → Fin qz)) (Ev : CoreEval Wk M' hsize' Λ' val')
    (leafL : ℕ → Bool) (nC : ℕ) (carries : Fin R₀.signature.coupons → Bool)
    (TL : SymPlGH.Evaluation.Odd.Record.LiftedLetters RT R₀.letters H)
    (X' : SymPlGH.Record.Direct.CompressedExpansion R₀.signature) (ws : SymPlGH.Record.Direct.WordProgram)
    (lo : SymPlGH.Record.Direct.Letter → Fin R₀.letters)
    (hreaders₀ : ∀ l a, RT.readerCount (TL.lo l a) = R₀.readerCount a) (P : DecoProgram)
    (Tm : List (ℕ × DecoSel R₀ ℕ)) (kinds : List ℕ) (vals : ℕ → RT.Perms) (lifts : List (List H))
    (stripL : ℕ → Bool) {p₀ : CoreVisit.Of Wk × ℕ × ℕ} {w : CoreVisit.Of Wk} {tv st' : ℕ}
    (hR : CoreReachedAt Wk Ev leafL nC carries p₀ (w, tv, st'))
    (h₀ : ∃ vv, SubAt c 0 0 p₀.1.row.node p₀.2.1 vv)
    (hoff₀ : p₀.1.row.off = (envOffProgram Tb LB Gl R₀ H d).run (e, p₀.2.1))
    (houtP : ∀ g, Wk.outP g = outPC TL X' ws g)
    (hfit : SymPlGH.Record.Direct.WordNodesFit TL X' ws (fun _ J off => ∀ l a b, J = .table l a b →
      stripL l = true → ∃ n, (Tm.lookup off).getD (.lit []) = .cat (.ref n 0 true) (.ref n 0 false) ∧
        kinds.getD off 0 = 3 ∧ otAt e.2.2.2.2.1 off =
          (tdOracleL TL lo hreaders₀ P (tableOracle (normTurns P.len kinds Tm) vals) lifts off).tokens)
      p₀.1.row.ρ p₀.1.row.node p₀.1.row.off)
    {l : ℕ} {a b' w₁ w₂ : ℕ × Bool} {C : SymPlGH.Record.Direct.CExpr R₀.signature}
    (hn : w.row.node = .comp (.table l a b') (.tensor (.identity w₁) (.tensor C (.identity w₂))))
    (hs : stripL l = true) :
    ∃ n, (Tm.lookup w.row.off).getD (.lit []) = .cat (.ref n 0 true) (.ref n 0 false) ∧
      routeOuterJbAt LB e (w.row.off + 1) = (n, true) ∧
      routeOuterJbAt LB e (w.row.off + 1 + 1 + nWord C) = (n, false) := by
  have htoks : e.1.1.1 = c.tokens := by rw [← he, envLP_run]
  obtain ⟨n, hlk, hoffT, hj⟩ := routeStripJbAt_reached LB he Wk Ev leafL nC carries TL X' ws lo hreaders₀ P Tm kinds
    vals lifts stripL hR h₀ hoff₀ houtP hfit hn hs
  obtain ⟨⟨vv, hsub⟩, hoffw⟩ := coreReached_off Wk Ev leafL nC carries he hR h₀ hoff₀
  have hsub' : SubAt c 0 0 (.comp (.table l a b') (.tensor (.identity w₁) (.tensor C (.identity w₂)))) tv vv := by
    rw [← hn]
    exact hsub
  have hoff : w.row.off = ((c.tokens.take tv).map wordInd).sum := by
    rw [hoffw, envOffP_run, htoks]
  have hkey : stripKeyOfToks H (otAt e.2.2.2.2.1 ((c.tokens.take tv).map wordInd).sum) = (n, false) := by
    rw [← hoff, hoffT]
    exact hj
  obtain ⟨h1, h2⟩ := routeOuterJbAt_strip LB he hsub' hkey
  exact ⟨n, hlk, by rw [hoff]; exact h1, by rw [hoff]; exact h2⟩

end Route

/-- **The positions of the word tokens, as a program.** -/
def wordPositionsProgram : Program (List CToken) (List ℕ) (listBitEncoding ctokenBits) (listBitEncoding NB) :=
  (mapFramedList (projectFirst NB ctokenBits)).comp ((filterFramedList (isNatProgram (wordIndProgram.comp
    (projectSecond NB ctokenBits)) 1)).comp (enumerateFramedList ctokenBits))

/-- Running the program `wordPositionsProgram` on `ts` returns `wordPositions ts`. -/
@[simp] theorem wordPositionsProgram_run (ts : List CToken) : wordPositionsProgram.run ts = wordPositions ts := by
  have hp : (isNatProgram (wordIndProgram.comp (projectSecond NB ctokenBits)) 1).run = fun p : ℕ × CToken =>
      decide (wordInd p.2 = 1) := funext fun p => by simp
  simp only [wordPositionsProgram, Program.comp_run, enumerateFramedList_run, filterFramedList_run, hp,
    mapFramedList_run]
  rfl

section RouteP

variable {L : ExactFieldPresentation} {RT : RecordDatum L} {laws : RT.Laws} {M : MoritaLines RT laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}
  (Tb : EvenTables M hsize Λ val) (LB : LedgerOps Λ) (Gl : List ℕ) (R₀ : RecordDatum L) (H : Type)
  [Group H] [Fintype H] [DecidableEq H] (d : ℕ)

local notation "EL" => WEnvL Tb Gl R₀ H d
local notation "PEL" => prodBitEncoding (wenvLBits Tb LB Gl R₀ H d) NB

/-- The position of the word token numbered by the input, as a program on the environment. -/
def routeWordTokAtProgram : Program (EL × ℕ) ℕ PEL NB :=
  getDP (projectSecond _ _) (wordPositionsProgram.comp ((elToks Tb LB Gl R₀ H d).comp (projectFirst _ _))) 0

omit [Group H] in
/-- Running the program `routeWordTokAtProgram Tb LB Gl R₀ H d` on `(e, o)` returns `wordTokAt e.1.1.1 o`. -/
@[simp] theorem routeWordTokAtProgram_run (e : EL) (o : ℕ) :
    (routeWordTokAtProgram Tb LB Gl R₀ H d).run (e, o) = wordTokAt e.1.1.1 o := by
  simp [routeWordTokAtProgram, wordTokAt]

/-- The tokens of the value of the oracle table of the turn slots at an offset read by `offP`, the empty word off the
table, as a program. -/
def routeOrAtProgram (offP : Program (EL × ℕ) ℕ PEL NB) : Program (EL × ℕ) (List (Tok RT)) PEL (termBits RT) :=
  optCaseE ((firstOptionalValueForKey NB (termBits RT)).comp (offP.fanout (routeOrTabProgram Tb LB Gl R₀ H d)))
    (projectFirst _ _) (constant _ (termBits RT) [litTok []])

omit [Group H] in
/-- Running the program `routeOrAtProgram Tb LB Gl R₀ H d offP` on `(e, t)` returns `otAt e.2.2.2.2.1
(offP.run (e, t))`. -/
theorem routeOrAtProgram_run (offP : Program (EL × ℕ) ℕ PEL NB) (e : EL) (t : ℕ) :
    (routeOrAtProgram Tb LB Gl R₀ H d offP).run (e, t) = otAt e.2.2.2.2.1 (offP.run (e, t)) := by
  have ho : (routeOrTabProgram Tb LB Gl R₀ H d).run (e, t) = e.2.2.2.2.1 := rfl
  unfold routeOrAtProgram otAt
  rw [optCaseE_run]
  simp only [Program.comp_run, Program.fanout_run, ho]
  rw [show (firstOptionalValueForKey NB (termBits RT)).run (offP.run (e, t), e.2.2.2.2.1) =
    e.2.2.2.2.1.2[e.2.2.2.2.1.1.idxOf (offP.run (e, t))]? from rfl]
  cases e.2.2.2.2.1.2[e.2.2.2.2.1.1.idxOf (offP.run (e, t))]? <;> rfl

/-- **The node read at the word table of an outer identity, as a program** (`routeOuterJbAt`). -/
def routeOuterJbProgram : Program (EL × ℕ) (ℕ × Bool) PEL (prodBitEncoding NB BB) :=
  ifProgram (isNatProgram ((projectFirst _ _).comp (getDP (addP (routeWordTokAtProgram Tb LB Gl R₀ H d) (constant _ NB 1))
      ((elToks Tb LB Gl R₀ H d).comp (projectFirst _ _)) (10, 0, (0, false), (0, false)))) 9)
    (((projectFirst _ _).comp ((routeStripJbProgram Tb LB Gl R₀ H d).comp ((projectFirst _ _).fanout
      (addP (routeWordTokAtProgram Tb LB Gl R₀ H d) (constant _ NB 3))))).fanout (constant _ BB false))
    (((projectFirst _ _).comp (stripKeyToksProgram H (routeOrAtProgram Tb LB Gl R₀ H d (subP (projectSecond _ _)
      (constant _ NB 1))))).fanout (constant _ BB true))

omit [Group H] in
/-- Running the program `routeOuterJbProgram Tb LB Gl R₀ H d` on `(e, o)` returns `routeOuterJbAt LB e o`. -/
@[simp] theorem routeOuterJbProgram_run (e : EL) (o : ℕ) :
    (routeOuterJbProgram Tb LB Gl R₀ H d).run (e, o) = routeOuterJbAt LB e o := by
  unfold routeOuterJbProgram routeOuterJbAt
  simp only [ifProgram_run, isNatProgram_run, Program.comp_run, Program.fanout_run, getDP_run, addP_run, subP_run,
    routeWordTokAtProgram_run, elToks_run, projectFirst_run, projectSecond_run, constant_run, routeStripJbProgram_run,
    stripKeyToksProgram_run, routeOrAtProgram_run, tokAt, decide_eq_true_eq]
  split_ifs <;> simp_all

end RouteP

end SymPlGH.Evaluation.Odd.Record.EvenProg
