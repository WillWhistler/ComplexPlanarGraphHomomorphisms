module

public import SymPlGH.Even.Direct.MidSegKeys
public import SymPlGH.Even.Direct.TD.TDOracleMergeT
public import SymPlGH.Even.Direct.Route.RouteTDKappaP

/-!
# The read cup and read cap values of the route split at their letter midpoints, as programs

Lemma 14.37, at the typed datum of the route (Sections 13 and 14).

The typed turn table of the route reads every read cup value and every read cap value split at its letter midpoint
(`cupNorm`, `capNorm`), and every value at a strip table node other than the transport label as the concatenation
of its references before and after the midpoint (`stripNorm`). The kinds of the word nodes of an expression are read
off its tokens (`wordKinds`, `wordKindsProgram`): `1` at a read cup, `2` at a read cap, `3` at a strip table node other
than the transport label, `0` at the other table nodes and at an identity; at every word node the kind at its offset
is its own (`wordNodesFit_kinds`). A value is split by the kind of its key (`normAt`, `normAt_strip`), a listed table
key by key (`normTurns`, `getD_lookup_normTurns`).

On tokens, with the members addresses: the references of a term (`refsOfToks`, `refsOfToks_tokens`), the letter
midpoint as the number of references with fewer letters before them than half the letters (`refsWithin_eq_midCount`),
the keys after it or before it, and the tokens of their cap or cup list (`tokens_capSegs_W`), so the split values and
the split table are programs (`capNormProgram`, `cupNormProgram`, `normTurnsProgram`), the lengths of the nodes read off a list.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Complexity SymPlGH.Complexity.Structured
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CompileProg (NB BB ifProgram ifProgram_run)
open SymPlGH.Record.Direct.CoreProg (natProgram natProgram_run mapWithProgram mapWithProgram_run entProgram entProgram_run inProgram inProgram_run takeP takeP_run
  dropP dropP_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (DecoTok decoTokBits decoSelBits selWordBits getDP getDP_run isNatProgram
  isNatProgram_run singleProgram singleProgram_run orBP orBP_run notP notP_run ltP ltP_run appP appP_run selToksProgram selToksProgram_run andBP
  andBP_run)

/-! ## The kinds of the word nodes -/

section Kinds

variable {L : ExactFieldPresentation} {R₀ : RecordDatum L} (stripL : ℕ → Bool) (trLabel : ℕ)

/-- **The kinds of the word nodes of an expression**, in the order of the word nodes: `1` at a read cup, `2` at a read
cap, `3` at a strip table node (a table node of a strip label other than the transports), `0` at the other table
nodes and at an identity. -/
def wordKinds : CExpr R₀.signature → List ℕ
  | .table l _ _ => [if stripL l && l != trLabel then 3 else 0]
  | .identity _ => [0]
  | .cup _ => [1]
  | .cap _ => [2]
  | .comp f g => wordKinds f ++ wordKinds g
  | .tensor f g => wordKinds f ++ wordKinds g
  | _ => []

/-- There is one word kind per word. -/
theorem length_wordKinds : ∀ c : CExpr R₀.signature, (wordKinds stripL trLabel c).length = nWord c
  | .table _ _ _ => rfl
  | .identity _ => rfl
  | .cup _ => rfl
  | .cap _ => rfl
  | .occ _ => rfl
  | .read _ => rfl
  | .select _ => rfl
  | .comp f g => by simp only [wordKinds, List.length_append, length_wordKinds f, length_wordKinds g, nWord]
  | .tensor f g => by simp only [wordKinds, List.length_append, length_wordKinds f, length_wordKinds g, nWord]

/-- **The kind of the word node of a token**: as `wordKinds`, read off the tag and the label of the token; none at the
other tokens. -/
def wordKindTok (t : CToken) : List ℕ :=
  if t.1 = 2 then [if stripL t.2.1 && t.2.1 != trLabel then 3 else 0] else if t.1 = 3 then [0]
  else if t.1 = 4 then [1] else if t.1 = 5 then [2] else []

/-- **The kinds of the word nodes are read off the tokens**, one kind per word node token. -/
theorem wordKinds_eq_flatMap :
    ∀ c : CExpr R₀.signature, wordKinds stripL trLabel c = c.tokens.flatMap (wordKindTok stripL trLabel)
  | .occ _ => by simp [wordKinds, CExpr.tokens, wordKindTok]
  | .read _ => by simp [wordKinds, CExpr.tokens, wordKindTok]
  | .table _ _ _ => by simp [wordKinds, CExpr.tokens, wordKindTok]
  | .identity _ => by simp [wordKinds, CExpr.tokens, wordKindTok]
  | .cup _ => by simp [wordKinds, CExpr.tokens, wordKindTok]
  | .cap _ => by simp [wordKinds, CExpr.tokens, wordKindTok]
  | .select ls => by
      simp [wordKinds, CExpr.tokens, wordKindTok, CExpr.letterTok]
  | .comp f g => by
      simp only [wordKinds, CExpr.tokens, List.flatMap_append, wordKinds_eq_flatMap f, wordKinds_eq_flatMap g]
      simp [wordKindTok, compTok]
  | .tensor f g => by
      simp only [wordKinds, CExpr.tokens, List.flatMap_append, wordKinds_eq_flatMap f, wordKinds_eq_flatMap g]
      simp [wordKindTok, tensTok]

variable (stripP : Program ℕ Bool NB BB)

/-- The kind of the word node of a token, as a program, the strip labels read by `stripP`. -/
def wordKindTokProgram : Program CToken (List ℕ) ctokenBits (listBitEncoding NB) :=
  let tag : Program CToken ℕ ctokenBits NB := projectFirst _ _
  let lab : Program CToken ℕ ctokenBits NB := (projectFirst _ _).comp (projectSecond _ _)
  ifProgram (isNatProgram tag 2) (singleProgram (ifProgram (andBP (stripP.comp lab) (notP (isNatProgram lab trLabel))) (natProgram 3) (natProgram 0)))
    (ifProgram (isNatProgram tag 3) (singleProgram (natProgram 0))
      (ifProgram (isNatProgram tag 4) (singleProgram (natProgram 1)) (ifProgram (isNatProgram tag 5) (singleProgram (natProgram 2)) (constant _ _ []))))

variable {stripL stripP} in
/-- Under `hstrip`, running the program `wordKindTokProgram trLabel stripP` on `t` returns `wordKindTok
stripL trLabel t`. -/
theorem wordKindTokProgram_run (hstrip : ∀ l, stripP.run l = stripL l) (t : CToken) :
    (wordKindTokProgram trLabel stripP).run t = wordKindTok stripL trLabel t := by
  obtain ⟨tag, num, q1, q2⟩ := t
  simp only [wordKindTokProgram, ifProgram_run, projectFirst_run, projectSecond_run, Program.comp_run, isNatProgram_run, singleProgram_run,
    andBP_run, notP_run, natProgram_run, constant_run, hstrip, wordKindTok]
  by_cases h2 : tag = 2
  · subst h2
    simp only [decide_true, ↓reduceIte, List.cons.injEq, and_true]
    cases stripL num <;> by_cases hn : num = trLabel <;> simp [hn]
  · by_cases h3 : tag = 3
    · subst h3
      simp
    · by_cases h4 : tag = 4
      · subst h4
        simp
      · by_cases h5 : tag = 5
        · subst h5
          simp
        · simp [h2, h3, h4, h5]

/-- **The kinds of the word nodes of an expression, read off its tokens**, as a program. -/
def wordKindsProgram : Program (List CToken) (List ℕ) (listBitEncoding ctokenBits) (listBitEncoding NB) :=
  (flattenFramedList NB).comp (mapFramedList (wordKindTokProgram trLabel stripP))

variable {stripL stripP} in
/-- **The program lists the kinds of the word nodes.** -/
theorem wordKindsProgram_run (hstrip : ∀ l, stripP.run l = stripL l) (c : CExpr R₀.signature) :
    (wordKindsProgram trLabel stripP).run c.tokens = wordKinds stripL trLabel c := by
  have h : (wordKindTokProgram trLabel stripP).run = wordKindTok stripL trLabel := funext (wordKindTokProgram_run trLabel hstrip)
  simp only [wordKindsProgram, Program.comp_run, mapFramedList_run, flattenFramedList_run, h,
    wordKinds_eq_flatMap stripL trLabel c, List.flatMap_def]

variable {RT : RecordDatum L} {H : Type} [Group H] (T : LiftedLetters RT R₀.letters H)
  (X : CompressedExpansion R₀.signature) (ws : WordProgram)

/-- **At every word node the kind at its offset is its own**: in a list of kinds holding those of the word nodes of an
expression from an offset, the word node at every offset has its kind there. -/
theorem wordNodesFit_kinds (K : List ℕ) : ∀ (ρ : H) (c : CExpr R₀.signature) (off : ℕ),
    (∀ j < nWord c, K.getD (off + j) 0 = (wordKinds stripL trLabel c).getD j 0) →
      WordNodesFit T X ws (fun _ J o => K.getD o 0 = (wordKinds stripL trLabel J).getD 0 0) ρ c off
  | _, .table _ _ _, off, h => by
      simp only [WordNodesFit]
      simpa using h 0 (by simp [nWord])
  | _, .identity _, off, h => by
      simp only [WordNodesFit]
      simpa using h 0 (by simp [nWord])
  | _, .cup _, off, h => by
      simp only [WordNodesFit]
      simpa using h 0 (by simp [nWord])
  | _, .cap _, off, h => by
      simp only [WordNodesFit]
      simpa using h 0 (by simp [nWord])
  | _, .occ _, _, _ => trivial
  | _, .read _, _, _ => trivial
  | _, .select _, _, _ => trivial
  | ρ, .comp f g, off, h => by
      simp only [WordNodesFit]
      refine ⟨wordNodesFit_kinds K ρ f off fun j hj => ?_, wordNodesFit_kinds K ρ g (off + nWord f) fun j hj => ?_⟩
      · have e := h j (by simp only [nWord]; omega)
        have e2 : (wordKinds stripL trLabel (CExpr.comp f g)).getD j 0 = (wordKinds stripL trLabel f).getD j 0 := by
          show (wordKinds stripL trLabel f ++ wordKinds stripL trLabel g).getD j 0 = _
          exact List.getD_append _ _ _ _ (by rw [length_wordKinds]; exact hj)
        rw [e, e2]
      · have e := h (nWord f + j) (by simp only [nWord]; omega)
        have e2 : (wordKinds stripL trLabel (CExpr.comp f g)).getD (nWord f + j) 0 =
            (wordKinds stripL trLabel g).getD j 0 := by
          show (wordKinds stripL trLabel f ++ wordKinds stripL trLabel g).getD (nWord f + j) 0 = _
          rw [List.getD_append_right _ _ _ _ (by rw [length_wordKinds]; omega), length_wordKinds,
            Nat.add_sub_cancel_left]
        rw [← Nat.add_assoc] at e
        rw [e, e2]
  | ρ, .tensor f g, off, h => by
      simp only [WordNodesFit]
      refine ⟨wordNodesFit_kinds K _ f off fun j hj => ?_, wordNodesFit_kinds K ρ g (off + nWord f) fun j hj => ?_⟩
      · have e := h j (by simp only [nWord]; omega)
        have e2 : (wordKinds stripL trLabel (CExpr.tensor f g)).getD j 0 = (wordKinds stripL trLabel f).getD j 0 := by
          show (wordKinds stripL trLabel f ++ wordKinds stripL trLabel g).getD j 0 = _
          exact List.getD_append _ _ _ _ (by rw [length_wordKinds]; exact hj)
        rw [e, e2]
      · have e := h (nWord f + j) (by simp only [nWord]; omega)
        have e2 : (wordKinds stripL trLabel (CExpr.tensor f g)).getD (nWord f + j) 0 =
            (wordKinds stripL trLabel g).getD j 0 := by
          show (wordKinds stripL trLabel f ++ wordKinds stripL trLabel g).getD (nWord f + j) 0 = _
          rw [List.getD_append_right _ _ _ _ (by rw [length_wordKinds]; omega), length_wordKinds,
            Nat.add_sub_cancel_left]
        rw [← Nat.add_assoc] at e
        rw [e, e2]

/-- **Every word node of an expression has its own kind at its offset** among the kinds of the expression. -/
theorem wordNodesFit_kinds_self (ρ : H) (c : CExpr R₀.signature) :
    WordNodesFit T X ws (fun _ J o => (wordKinds stripL trLabel c).getD o 0 = (wordKinds stripL trLabel J).getD 0 0)
      ρ c 0 :=
  wordNodesFit_kinds stripL trLabel T X ws (wordKinds stripL trLabel c) ρ c 0 fun j _ => by rw [Nat.zero_add]

end Kinds

/-! ## The values split by kind -/

section Norm

variable {L : ExactFieldPresentation} {R : RecordDatum L} {G : Type}

/-- **A value split by the kind of its word node**: a read cup value at its letter midpoint as a cup list, a read cap
value as a cap list, a strip value as the concatenation of its two halves, any other value kept. -/
def normAt (len : ℕ → ℕ) (k : ℕ) (σ : DecoSel R G) : DecoSel R G :=
  if k = 1 then cupNorm len σ else if k = 2 then capNorm len σ else if k = 3 then stripNorm len σ else σ

/-- **A listed table split by the kinds of its keys.** -/
def normTurns (len : ℕ → ℕ) (kinds : List ℕ) (turns : List (ℕ × DecoSel R G)) : List (ℕ × DecoSel R G) :=
  turns.map fun p => (p.1, normAt len (kinds.getD p.1 0) p.2)

/-- Normalizing the empty literal gives the empty literal. -/
theorem normAt_lit_nil (len : ℕ → ℕ) (k : ℕ) : normAt len k (.lit [] : DecoSel R G) = .lit [] := by
  unfold normAt
  split_ifs <;> rfl

/-- Normalizing commutes with mapping. -/
theorem normAt_map {G' : Type} (len : ℕ → ℕ) (k : ℕ) (f : G → G') (σ : DecoSel R G) :
    normAt len k (σ.map f) = (normAt len k σ).map f := by
  unfold normAt
  split_ifs
  · exact cupNorm_map len f σ
  · exact capNorm_map len f σ
  · exact stripNorm_map len f σ
  · rfl

/-- Normalizing at kind one is cup normalization. -/
theorem normAt_cup (len : ℕ → ℕ) (σ : DecoSel R G) : normAt len 1 σ = cupNorm len σ := rfl

/-- Normalizing at kind two is cap normalization. -/
theorem normAt_cap (len : ℕ → ℕ) (σ : DecoSel R G) : normAt len 2 σ = capNorm len σ := rfl

/-- Normalizing at kind three is strip normalization. -/
theorem normAt_strip (len : ℕ → ℕ) (σ : DecoSel R G) : normAt len 3 σ = stripNorm len σ := rfl

/-- Normalizing at kind zero leaves the selection unchanged. -/
theorem normAt_zero (len : ℕ → ℕ) (σ : DecoSel R G) : normAt len 0 σ = σ := rfl

/-- Looking up normalized turns normalizes the found turn by its kind. -/
theorem lookup_normTurns (len : ℕ → ℕ) (kinds : List ℕ) :
    ∀ (turns : List (ℕ × DecoSel R G)) (off : ℕ),
      (normTurns len kinds turns).lookup off = (turns.lookup off).map (normAt len (kinds.getD off 0))
  | [], _ => rfl
  | p :: turns, off => by
      by_cases h : off = p.1
      · subst h
        simp [normTurns, List.lookup]
      · have hb : (off == p.1) = false := by simpa using h
        have ih := lookup_normTurns len kinds turns off
        simp only [normTurns] at ih ⊢
        simp only [List.map_cons, List.lookup, hb, ih]

/-- **The value of a split table at a key** is the value of the table there split by the kind of the key; the empty
word off the table. -/
theorem getD_lookup_normTurns (len : ℕ → ℕ) (kinds : List ℕ) (turns : List (ℕ × DecoSel R G)) (off : ℕ) :
    ((normTurns len kinds turns).lookup off).getD (.lit []) =
      normAt len (kinds.getD off 0) ((turns.lookup off).getD (.lit [])) := by
  rw [lookup_normTurns]
  cases turns.lookup off with
  | none => exact (normAt_lit_nil len _).symm
  | some σ => rfl

end Norm

/-! ## The split on tokens -/

section Tokens

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- **The references of a term on its tokens**, in order: node, member and orientation. -/
def refsOfToks {G : Type} (ts : List (DecoTok R G)) : List (ℕ × G × Bool) :=
  (ts.filter fun t => t.1 = 1).map fun t => (t.2.2.1, t.2.2.2.1, t.2.2.2.2)

/-- The references read off the tokens of a selection are its references. -/
theorem refsOfToks_tokens {G : Type} [Inhabited G] : ∀ σ : DecoSel R G, refsOfToks σ.tokens = σ.refs
  | .lit _ => rfl
  | .ref _ _ _ => rfl
  | .dupRef _ _ _ _ => rfl
  | .cat x y => by
      have hx := refsOfToks_tokens x
      have hy := refsOfToks_tokens y
      unfold refsOfToks at hx hy ⊢
      simp only [DecoSel.tokens, List.filter_append, List.map_append, hx, hy, DecoSel.refs]
      simp

/-- **The number of references within half of the letters, counted by prefixes**: the number of references with
fewer than `n` letters before them, the letters of the references listed. -/
def midCount (lens : List ℕ) (n : ℕ) : ℕ :=
  (((List.range lens.length).map fun j => decide ((lens.take j).sum < n)).filter fun b => b).length

/-- **The references taken while letters remain are those with fewer letters before them.** -/
theorem refsWithin_eq_midCount {G : Type} (len : ℕ → ℕ) : ∀ (n : ℕ) (rs : List (ℕ × G × Bool)),
    refsWithin len n rs = midCount (rs.map fun r => len r.1) n
  | _, [] => by simp [refsWithin, midCount]
  | n, r :: rs => by
      have ih := refsWithin_eq_midCount len (n - len r.1) rs
      unfold midCount at ih ⊢
      rw [List.length_map] at ih
      rw [List.map_cons, List.length_cons, List.length_map, List.range_succ_eq_map, List.map_cons, List.map_map]
      have e : ((fun j => decide (((len r.1 :: rs.map fun r => len r.1).take j).sum < n)) ∘ Nat.succ) =
          fun j => decide (((rs.map fun r => len r.1).take j).sum < n - len r.1) := by
        funext j
        show decide (((len r.1 :: rs.map fun r => len r.1).take (j + 1)).sum < n) = _
        rw [List.take_succ_cons, List.sum_cons]
        exact decide_eq_decide.mpr ⟨fun h => by omega, fun h => by omega⟩
      rw [e]
      simp only [List.take_zero, List.sum_nil]
      by_cases hn : n = 0
      · subst hn
        simp [refsWithin]
      · simp only [refsWithin, hn, ↓reduceIte, ih]
        simp [Nat.pos_of_ne_zero hn]

/-- The middle references are the references counted up to half the total length. -/
theorem midRefs_eq_midCount {G : Type} (len : ℕ → ℕ) (σ : DecoSel R G) :
    midRefs len σ = midCount (σ.refs.map fun r => len r.1) ((σ.refs.map fun r => len r.1).sum / 2) :=
  refsWithin_eq_midCount len _ σ.refs

/-- **The tokens of a concatenation of references with members addresses, closed by the empty word**: the
references, the empty word, one concatenation per reference. -/
def catAllToksW (rs : List (ℕ × ℕ × Bool)) : List (DecoTok R ℕ) :=
  rs.map (fun r => refTokW r.1 r.2.1 r.2.2) ++ [nilTokW] ++ rs.map fun _ => catTokW

/-- The tokens of a concatenation of references are the tokens `catAllToksW` of the references. -/
theorem tokens_catAll_refs_W : ∀ rs : List (ℕ × ℕ × Bool),
    (DecoSel.catAll (R := R) (rs.map fun r => DecoSel.ref r.1 r.2.1 r.2.2)).tokens = catAllToksW rs
  | [] => rfl
  | r :: rs => by
      rw [List.map_cons, DecoSel.catAll, tokens_cat_W, tokens_catAll_refs_W rs]
      have e : List.replicate rs.length (catTokW : DecoTok R ℕ) ++ [catTokW] =
          catTokW :: List.replicate rs.length catTokW :=
        (List.replicate_succ' ..).symm.trans (List.replicate_succ ..)
      simp only [catAllToksW, List.map_cons, List.map_const', List.cons_append, List.nil_append, List.append_assoc, e,
        tokens_ref_W]

/-- The references of the cap list of a list of keys: the keys reversed, then the keys in the other orientation. -/
def capRefsW (ks : List (ℕ × Bool × ℕ)) : List (ℕ × ℕ × Bool) :=
  (ks.reverse.map fun k => (k.1, k.2.2, k.2.1)) ++ (ks.map fun k => (k.1, k.2.2, !k.2.1))

/-- The references of the cup list of a list of keys: the keys in the other orientation, then the keys reversed. -/
def cupRefsW (ks : List (ℕ × Bool × ℕ)) : List (ℕ × ℕ × Bool) :=
  (ks.map fun k => (k.1, k.2.2, !k.2.1)) ++ (ks.reverse.map fun k => (k.1, k.2.2, k.2.1))

/-- The tokens of the cap segments are the concatenation tokens of their cap references. -/
theorem tokens_capSegs_W (ks : List (ℕ × Bool × ℕ)) : (capSegs (R := R) ks).tokens = catAllToksW (capRefsW ks) := by
  have e : capSegs (R := R) ks = DecoSel.catAll ((capRefsW ks).map fun r => .ref r.1 r.2.1 r.2.2) := by
    simp only [capSegs, capRefsW, List.map_append, List.map_map, Function.comp_def]
  rw [e, tokens_catAll_refs_W]

/-- The tokens of the cup segments are the concatenation tokens of their cup references. -/
theorem tokens_cupSegs_W (ks : List (ℕ × Bool × ℕ)) : (cupSegs (R := R) ks).tokens = catAllToksW (cupRefsW ks) := by
  have e : cupSegs (R := R) ks = DecoSel.catAll ((cupRefsW ks).map fun r => .ref r.1 r.2.1 r.2.2) := by
    simp only [cupSegs, cupRefsW, List.map_append, List.map_map, Function.comp_def]
  rw [e, tokens_catAll_refs_W]

end Tokens

/-! ## The split as programs -/

section Programs

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- The encoding of a reference with its member an address: node, member, orientation. -/
abbrev refWB : BitEncoding (ℕ × ℕ × Bool) := prodBitEncoding NB (prodBitEncoding NB BB)

/-- The encoding of the key of a segment with its member an address: node, orientation, member. -/
abbrev keyWB : BitEncoding (ℕ × Bool × ℕ) := prodBitEncoding NB (prodBitEncoding BB NB)

/-- The references of a term on its tokens, as a program. -/
def refsOfToksProgram : Program (List (DecoTok R ℕ)) (List (ℕ × ℕ × Bool)) (decoTokListB R) (listBitEncoding refWB) :=
  (mapFramedList ((tokNodeOfProgram (Program.identity (decoTokBits (R := R) NB))).fanout
    ((tokMemOfProgram (Program.identity (decoTokBits (R := R) NB))).fanout
      (tokObOfProgram (Program.identity (decoTokBits (R := R) NB)))))).comp
    (filterFramedList (isNatProgram (tokTagOfProgram (Program.identity (decoTokBits (R := R) NB))) 1))

/-- Running the program `refsOfToksProgram (R := R)` on `ts` returns `refsOfToks ts`. -/
@[simp] theorem refsOfToksProgram_run (ts : List (DecoTok R ℕ)) : (refsOfToksProgram (R := R)).run ts = refsOfToks ts := by
  simp only [refsOfToksProgram, refsOfToks, Program.comp_run, mapFramedList_run, filterFramedList_run]
  congr 1

/-- The key of the segment of a reference: the other orientation, as a program. -/
def keyOfRefWP : Program (ℕ × ℕ × Bool) (ℕ × Bool × ℕ) refWB keyWB :=
  (projectFirst _ _).fanout ((notP ((projectSecond _ _).comp (projectSecond _ _))).fanout
    ((projectFirst _ _).comp (projectSecond _ _)))

/-- The key of a reference program flips the orientation into the key. -/
@[simp] theorem keyOfRefWP_run : keyOfRefWP.run = fun r => (r.1, !r.2.2, r.2.1) := by
  funext r
  simp [keyOfRefWP]

/-- The reference of a key in the other orientation, as a program. -/
def refFlipWP : Program (ℕ × Bool × ℕ) (ℕ × ℕ × Bool) keyWB refWB :=
  (projectFirst _ _).fanout (((projectSecond _ _).comp (projectSecond _ _)).fanout
    (notP ((projectFirst _ _).comp (projectSecond _ _))))

/-- The reference of a key in its own orientation, as a program. -/
def refKeepWP : Program (ℕ × Bool × ℕ) (ℕ × ℕ × Bool) keyWB refWB :=
  (projectFirst _ _).fanout (((projectSecond _ _).comp (projectSecond _ _)).fanout
    ((projectFirst _ _).comp (projectSecond _ _)))

/-- The flip program flips the orientation of a key. -/
@[simp] theorem refFlipWP_run : refFlipWP.run = fun k => (k.1, k.2.2, !k.2.1) := by
  funext k
  simp [refFlipWP]

/-- The keep program turns a key `(k, b, n)` into the reference `(k, n, b)`, keeping its
    orientation. -/
@[simp] theorem refKeepWP_run : refKeepWP.run = fun k => (k.1, k.2.2, k.2.1) := by
  funext k
  simp [refKeepWP]

/-- The references of the cap list of a list of keys, as a program. -/
def capRefsWP : Program (List (ℕ × Bool × ℕ)) (List (ℕ × ℕ × Bool)) (listBitEncoding keyWB) (listBitEncoding refWB) :=
  appP ((mapFramedList refKeepWP).comp (reverseFramedList _)) (mapFramedList refFlipWP)

/-- The references of the cup list of a list of keys, as a program. -/
def cupRefsWP : Program (List (ℕ × Bool × ℕ)) (List (ℕ × ℕ × Bool)) (listBitEncoding keyWB) (listBitEncoding refWB) :=
  appP (mapFramedList refFlipWP) ((mapFramedList refKeepWP).comp (reverseFramedList _))

/-- Running the program `capRefsWP` on `ks` returns `capRefsW ks`. -/
@[simp] theorem capRefsWP_run (ks : List (ℕ × Bool × ℕ)) : capRefsWP.run ks = capRefsW ks := by
  simp [capRefsWP, capRefsW, reverseFramedList_run]

/-- Running the program `cupRefsWP` on `ks` returns `cupRefsW ks`. -/
@[simp] theorem cupRefsWP_run (ks : List (ℕ × Bool × ℕ)) : cupRefsWP.run ks = cupRefsW ks := by
  simp [cupRefsWP, cupRefsW, reverseFramedList_run]

/-- The tokens of the concatenation of a list of references closed by the empty word, as a program. -/
def catAllToksWP : Program (List (ℕ × ℕ × Bool)) (List (DecoTok R ℕ)) (listBitEncoding refWB) (decoTokListB R) :=
  appP (appP (mapFramedList (refTokWP (projectFirst _ _) ((projectFirst _ _).comp (projectSecond _ _))
      ((projectSecond _ _).comp (projectSecond _ _))))
    (singleProgram (constant _ (decoTokBits NB) nilTokW))) (mapFramedList (constant _ (decoTokBits NB) catTokW))

/-- Running the program `catAllToksWP (R := R)` on `rs` returns `catAllToksW rs`. -/
@[simp] theorem catAllToksWP_run (rs : List (ℕ × ℕ × Bool)) : (catAllToksWP (R := R)).run rs = catAllToksW rs := by
  have e1 : (refTokWP (R := R) (projectFirst NB (prodBitEncoding NB BB))
      ((projectFirst NB BB).comp (projectSecond NB (prodBitEncoding NB BB)))
      ((projectSecond NB BB).comp (projectSecond NB (prodBitEncoding NB BB)))).run =
      fun r => refTokW r.1 r.2.1 r.2.2 := by
    funext r
    rfl
  have e2 : (constant refWB (decoTokBits (R := R) NB) catTokW).run = fun _ => catTokW := by
    funext r
    rfl
  simp only [catAllToksWP, catAllToksW, appP_run, singleProgram_run, constant_run, mapFramedList_run, e1, e2]

/-- The midpoint count of a list of lengths at half of their sum, as a program. -/
def midCountProgram {I : Type} {eI : BitEncoding I} (lens : Program I (List ℕ) eI (listBitEncoding NB)) :
    Program I ℕ eI NB :=
  let half : Program I ℕ eI NB := divTwo.comp (naturalListSum.comp lens)
  let idx : Program I (List ℕ) eI (listBitEncoding NB) :=
    (framedPrefixRange NB).comp (((lengthFramedList NB).comp lens).fanout lens)
  let flags : Program I (List Bool) eI (listBitEncoding BB) :=
    mapWithProgram idx (ltP (naturalListSum.comp (takeP (entProgram _) (inProgram lens))) (inProgram half))
  (lengthFramedList BB).comp ((filterFramedList (Program.identity BB)).comp flags)

/-- Running the program `midCountProgram lens` on `z` returns `midCount (lens.run z) ((lens.run z).sum /
2)`. -/
@[simp] theorem midCountProgram_run {I : Type} {eI : BitEncoding I} (lens : Program I (List ℕ) eI (listBitEncoding NB))
    (z : I) : (midCountProgram lens).run z = midCount (lens.run z) ((lens.run z).sum / 2) := by
  have hid : (Program.identity BB).run = fun b => b := funext fun _ => rfl
  simp only [midCountProgram, midCount, Program.comp_run, lengthFramedList_run, filterFramedList_run, hid,
    mapWithProgram_run, framedPrefixRange_run, Program.fanout_run, Nat.min_self, ltP_run, naturalListSum_run, takeP_run,
    entProgram_run, inProgram_run, divTwo_run]

/-- The lengths of the references of a term, read off a list of the lengths of the nodes, as a program. -/
def refLensProgram {I : Type} {eI : BitEncoding I} (refs : Program I (List (ℕ × ℕ × Bool)) eI (listBitEncoding refWB))
    (lens : Program I (List ℕ) eI (listBitEncoding NB)) : Program I (List ℕ) eI (listBitEncoding NB) :=
  mapWithProgram refs (getDP ((projectFirst _ _).comp (entProgram _)) (inProgram lens) 0)

/-- Running the program `refLensProgram refs lens` on `z` returns `(refs.run z).map fun r => (lens.run
z).getD r.1 0`. -/
@[simp] theorem refLensProgram_run {I : Type} {eI : BitEncoding I}
    (refs : Program I (List (ℕ × ℕ × Bool)) eI (listBitEncoding refWB))
    (lens : Program I (List ℕ) eI (listBitEncoding NB)) (z : I) :
    (refLensProgram refs lens).run z = (refs.run z).map fun r => (lens.run z).getD r.1 0 := by
  simp only [refLensProgram, mapWithProgram_run, getDP_run, Program.comp_run, projectFirst_run, entProgram_run, inProgram_run]

/-- The input of a split: a term with its members addresses and the lengths of the nodes. -/
abbrev normInB : BitEncoding (DecoSel R ℕ × List ℕ) := prodBitEncoding (decoSelBits NB) (listBitEncoding NB)

/-- The references of the term of a split, as a program. -/
def normRefsProgram : Program (DecoSel R ℕ × List ℕ) (List (ℕ × ℕ × Bool)) (normInB (R := R)) (listBitEncoding refWB) :=
  (refsOfToksProgram (R := R)).comp ((selToksProgram (R := R)).comp (projectFirst _ _))

/-- The midpoint of the term of a split, as a program. -/
def normMidProgram : Program (DecoSel R ℕ × List ℕ) ℕ (normInB (R := R)) NB :=
  midCountProgram (refLensProgram (normRefsProgram (R := R)) (projectSecond _ _))

/-- Running the program `normRefsProgram (R := R)` on `z` returns `z.1.refs`. -/
theorem normRefsProgram_run (z : DecoSel R ℕ × List ℕ) : (normRefsProgram (R := R)).run z = z.1.refs := by
  simp only [normRefsProgram, Program.comp_run, projectFirst_run, selToksProgram_run, refsOfToksProgram_run, refsOfToks_tokens]

/-- Running the program `normMidProgram (R := R)` on `z` returns `midRefs (fun i => z.2.getD i 0) z.1`. -/
theorem normMidProgram_run (z : DecoSel R ℕ × List ℕ) :
    (normMidProgram (R := R)).run z = midRefs (fun i => z.2.getD i 0) z.1 := by
  simp only [normMidProgram, midCountProgram_run, refLensProgram_run, normRefsProgram_run, projectSecond_run, midRefs_eq_midCount]

/-- **A read cap value split at its letter midpoint, the lengths of the nodes listed**, as a program on its tokens. -/
def capNormProgram : Program (DecoSel R ℕ × List ℕ) (DecoSel R ℕ) (normInB (R := R)) (decoSelBits NB) :=
  Program.ofEncodedWord (decoSelBits NB) ((encodeAsBits (decoTokListB R)).comp
    ((catAllToksWP (R := R)).comp (capRefsWP.comp ((mapFramedList keyOfRefWP).comp
      (dropP (normMidProgram (R := R)) (normRefsProgram (R := R)))))))
    (fun z => capNorm (fun i => z.2.getD i 0) z.1) fun z => by
      simp only [Program.comp_run, encodeAsBits_run, mapFramedList_run, dropP_run, normMidProgram_run, normRefsProgram_run,
        capRefsWP_run, catAllToksWP_run, keyOfRefWP_run]
      show _ = (decoTokListB R).encode (capNorm (fun i => z.2.getD i 0) z.1).tokens
      rw [capNorm, tokens_capSegs_W]
      rfl

/-- **A read cup value split at its letter midpoint, the lengths of the nodes listed**, as a program on its tokens. -/
def cupNormProgram : Program (DecoSel R ℕ × List ℕ) (DecoSel R ℕ) (normInB (R := R)) (decoSelBits NB) :=
  Program.ofEncodedWord (decoSelBits NB) ((encodeAsBits (decoTokListB R)).comp
    ((catAllToksWP (R := R)).comp (cupRefsWP.comp ((mapFramedList keyOfRefWP).comp
      (takeP (normMidProgram (R := R)) (normRefsProgram (R := R)))))))
    (fun z => cupNorm (fun i => z.2.getD i 0) z.1) fun z => by
      simp only [Program.comp_run, encodeAsBits_run, mapFramedList_run, takeP_run, normMidProgram_run, normRefsProgram_run,
        cupRefsWP_run, catAllToksWP_run, keyOfRefWP_run]
      show _ = (decoTokListB R).encode (cupNorm (fun i => z.2.getD i 0) z.1).tokens
      rw [cupNorm, tokens_cupSegs_W]
      rfl

/-- Running the program `capNormProgram` on `z` returns `capNorm (fun i => z.2.getD i 0) z.1`. -/
@[simp] theorem capNormProgram_run (z : DecoSel R ℕ × List ℕ) :
    (capNormProgram (R := R)).run z = capNorm (fun i => z.2.getD i 0) z.1 := rfl

/-- Running the program `cupNormProgram` on `z` returns `cupNorm (fun i => z.2.getD i 0) z.1`. -/
@[simp] theorem cupNormProgram_run (z : DecoSel R ℕ × List ℕ) :
    (cupNormProgram (R := R)).run z = cupNorm (fun i => z.2.getD i 0) z.1 := rfl

/-- The input of the split of a table: the table, the kinds of the word nodes and the lengths of the nodes. -/
abbrev normTabInB : BitEncoding (List (ℕ × DecoSel R ℕ) × (List ℕ × List ℕ)) :=
  prodBitEncoding (listBitEncoding (prodBitEncoding NB (decoSelBits NB)))
    (prodBitEncoding (listBitEncoding NB) (listBitEncoding NB))


/-- **The split of a strip value at its letter midpoint**, as a program. -/
def stripNormProgram : Program (DecoSel R ℕ × List ℕ) (DecoSel R ℕ) (normInB (R := R)) (decoSelBits NB) :=
  Program.ofEncodedWord (decoSelBits NB) ((encodeAsBits (decoTokListB R)).comp
    (ifProgram (isNatProgram ((lengthFramedList refWB).comp (normRefsProgram (R := R))) 0) ((selToksProgram (R := R)).comp (projectFirst _ _))
      (appP (appP ((catAllToksWP (R := R)).comp (takeP (normMidProgram (R := R)) (normRefsProgram (R := R))))
        ((catAllToksWP (R := R)).comp (dropP (normMidProgram (R := R)) (normRefsProgram (R := R)))))
        (singleProgram (constant _ (decoTokBits NB) catTokW)))))
    (fun z => stripNorm (fun i => z.2.getD i 0) z.1) fun z => by
      simp only [Program.comp_run, encodeAsBits_run, ifProgram_run, isNatProgram_run, lengthFramedList_run, normRefsProgram_run,
        selToksProgram_run, projectFirst_run, appP_run, takeP_run, dropP_run, normMidProgram_run, catAllToksWP_run, singleProgram_run,
        constant_run, List.length_eq_zero_iff]
      show _ = (decoTokListB R).encode (stripNorm (fun i => z.2.getD i 0) z.1).tokens
      by_cases h : z.1.refs = []
      · simp only [h, decide_true, ↓reduceIte, stripNorm]
      · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, stripNorm, refsCat, DecoSel.tokens,
          tokens_catAll_refs_W]
        rfl

/-- Running the program `stripNormProgram` on `z` returns `stripNorm (fun i => z.2.getD i 0) z.1`. -/
@[simp] theorem stripNormProgram_run (z : DecoSel R ℕ × List ℕ) :
    (stripNormProgram (R := R)).run z = stripNorm (fun i => z.2.getD i 0) z.1 := rfl

/-- **A listed table split by the kinds of its keys, the lengths of the nodes listed**, as a program. -/
def normTurnsProgram : Program (List (ℕ × DecoSel R ℕ) × (List ℕ × List ℕ)) (List (ℕ × DecoSel R ℕ)) (normTabInB (R := R))
    (listBitEncoding (prodBitEncoding NB (decoSelBits NB))) :=
  let I := normTabInB (R := R)
  let J := prodBitEncoding (prodBitEncoding NB (decoSelBits (R := R) NB)) I
  let off : Program _ ℕ J NB := (projectFirst _ _).comp (entProgram _)
  let sel : Program _ (DecoSel R ℕ) J (decoSelBits NB) := (projectSecond _ _).comp (entProgram _)
  let kinds : Program _ (List ℕ) J (listBitEncoding NB) := (projectFirst _ _).comp (inProgram (projectSecond _ _))
  let lens : Program _ (List ℕ) J (listBitEncoding NB) := (projectSecond _ _).comp (inProgram (projectSecond _ _))
  let kind : Program _ ℕ J NB := getDP off kinds 0
  let arg : Program _ (DecoSel R ℕ × List ℕ) J (normInB (R := R)) := sel.fanout lens
  mapWithProgram (projectFirst _ _) (off.fanout (ifProgram (isNatProgram kind 1) ((cupNormProgram (R := R)).comp arg)
    (ifProgram (isNatProgram kind 2) ((capNormProgram (R := R)).comp arg) (ifProgram (isNatProgram kind 3) ((stripNormProgram (R := R)).comp arg) sel))))

/-- **The program splits the table by the kinds of its keys.** -/
theorem normTurnsProgram_run (turns : List (ℕ × DecoSel R ℕ)) (kinds lens : List ℕ) :
    (normTurnsProgram (R := R)).run (turns, (kinds, lens)) = normTurns (fun i => lens.getD i 0) kinds turns := by
  simp only [normTurnsProgram, mapWithProgram_run, Program.fanout_run, Program.comp_run, projectFirst_run, projectSecond_run,
    entProgram_run, inProgram_run, ifProgram_run, isNatProgram_run, getDP_run, capNormProgram_run, cupNormProgram_run, stripNormProgram_run, normTurns,
    normAt]
  refine List.map_congr_left fun p _ => ?_
  simp

end Programs

end SymPlGH.Record.Direct
