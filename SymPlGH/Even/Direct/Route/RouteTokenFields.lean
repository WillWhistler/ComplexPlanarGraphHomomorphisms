module

public import SymPlGH.Evaluation.Odd.Record.EnvWordOffsets

/-!
# The data of the nodes at their root tokens, on the environment of the walk at the lifts

Lemmas 14.36 and 14.37 (the supports of all nodes and their witness sets are computed in polynomial time from the
leaves to the root, and the results are stored by word node), over the compressed positions of Lemma 14.37. The
fold of the support over the rows of the nodes runs over the postfix tokens of the text and reads, at the root token of
every node, the tag of the node, its first token, whether it is read as one block (an island core, or an occurrence
read at its output), the permutations of its input and output words, and the offset of its word nodes in the oracle,
which is the number of word tokens before its first token.

On the environment of the walk at the lifts of an expression (`EvenProg.envLP`) these data are read by the programs
`EvenProg.tagELP`, `EvenProg.startELP`, `routeIslOccP` (the disjunction of the island test and the test of an
occurrence read at its output), `EvenProg.liftInPP`, `EvenProg.liftOutPP` and `EvenProg.envOffProgram`, and the tokens by
`EvenProg.elToks`. At the root token of every subterm they return the data of the subterm (`routeTok_tagC`,
`routeTok_tagT`, `routeTok_tagL`, `routeTok_isl`, `routeTok_start`, `routeTok_inPt`, `routeTok_outPt`), the offset
grows by the word nodes of the first arm of a composite or a tensor product (`routeTok_offC`, `routeTok_offT`) from `0`
at the first token (`routeTok_off0`), and the tokens are those of the expression (`routeTok_toks`, `routeTok_len`). The
facts hold at every tuple of the environment, in particular at the empty tuple, at which the environment of an input
is read off by its program (`routeWalkEnvP`, `routeWalkEnvProgram_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CompileProg (NB BB PB)
open SymPlGH.Evaluation.Odd.Record.EvenProg (LedgerOps WEnvL wenvLBits SubAt)

section Programs

variable {L : ExactFieldPresentation} {RT : RecordDatum L} {laws : RT.Laws} {M : MoritaLines RT laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} (Tb : EvenTables M hsize Λ val)
  (LB : LedgerOps Λ) (Gl : List ℕ) (R₀ : RecordDatum L) (H : Type) [Group H] [Fintype H] [DecidableEq H] (d : ℕ)

/-- **Whether the node at a token is read as one block, as a program** (Lemma 14.36, the case of a
box of the fixed list):
the disjunction of the
island test on the tokens of the subterm at the token (`EvenProg.islELP`) and the test of an occurrence read at its
output at the composite whose root token it is (`EvenProg.occELP`). -/
def routeIslOccP (islandTokProgram : Program (List CToken) Bool (listBitEncoding ctokenBits) BB)
    (carriesC : Fin R₀.signature.coupons → Bool) :
    Program (WEnvL Tb Gl R₀ H d × ℕ) Bool (prodBitEncoding (wenvLBits Tb LB Gl R₀ H d) NB) BB :=
  EvenProg.orBP (EvenProg.islELP Tb LB Gl R₀ H d islandTokProgram) (EvenProg.occELP Tb LB Gl R₀ H d carriesC)

omit [Group H] in
/-- Running the island or occurrence program tests whether the token is an island or an occurrence. -/
theorem routeIslOccProgram_run (islandTokProgram : Program (List CToken) Bool (listBitEncoding ctokenBits) BB)
    (carriesC : Fin R₀.signature.coupons → Bool) (x : WEnvL Tb Gl R₀ H d × ℕ) :
    (routeIslOccP Tb LB Gl R₀ H d islandTokProgram carriesC).run x =
      ((EvenProg.islELP Tb LB Gl R₀ H d islandTokProgram).run x || (EvenProg.occELP Tb LB Gl R₀ H d carriesC).run x) := by
  rw [routeIslOccP, EvenProg.orBP_run]

variable (T : LiftedLetters RT R₀.letters H) (act : H → RT.Perms → RT.Perms) {I : Type} (eI : BitEncoding I)
  (envInP : Program (I × List (Fin d)) (((CExpr R₀.signature × DecoProgram) × List (Fin d)) × EvenProg.TDBase Tb Gl)
    (prodBitEncoding eI (listBitEncoding (finBitEncoding d))) (EvenProg.envLInBits Tb LB Gl (R₀ := R₀) (d := d)))
  (X : CompressedExpansion R₀.signature) (letterP : Program (ℕ × Bool) ℕ PB NB)
  (letter_run : ∀ x, letterP.run x = (X.letterOf x).val) (code : RT.Perms ↪ Fin d) {d₀ : ℕ}
  (code₀ : R₀.Perms ↪ Fin d₀)

/-- **The environment of the walk at the lifts of an input, at the empty tuple, as a program** (Lemma 14.37): the
expression, its decorated program and the base read off the input by `envInP` at the empty tuple,
and the environment program of the walk at the lifts (`EvenProg.envLP`) on them. -/
def routeWalkEnvP : Program I (WEnvL Tb Gl R₀ H d) eI (wenvLBits Tb LB Gl R₀ H d) :=
  ((EvenProg.envLP Tb LB Gl T X letterP letter_run code act code₀).comp envInP).comp
    ((Program.identity eI).fanout (constant eI (listBitEncoding (finBitEncoding d)) []))

/-- **The program of the environment of an input returns the environment of the walk at the lifts** of the
expression, decorated program and base read off the input at the empty tuple. -/
theorem routeWalkEnvProgram_run (x : I) (c : CExpr R₀.signature) (P₀ : DecoProgram) (b : EvenProg.TDBase Tb Gl)
    (henv : envInP.run (x, []) = (((c, P₀), []), b)) :
    (routeWalkEnvP Tb LB Gl R₀ H d T act eI envInP X letterP letter_run code code₀).run x =
      (EvenProg.envLP Tb LB Gl T X letterP letter_run code act code₀).run (((c, P₀), []), b) := by
  simp only [routeWalkEnvP, Program.comp_run, Program.fanout_run, Program.identity_run, constant_run, henv]

end Programs

/-! ## The data at the root tokens of the subterms -/

section Facts

variable {L : ExactFieldPresentation} {RT : RecordDatum L} {laws : RT.Laws} {M : MoritaLines RT laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} {Tb : EvenTables M hsize Λ val}
  {LB : LedgerOps Λ} {Gl : List ℕ} {R₀ : RecordDatum L} {H : Type} [Group H] [Fintype H] [DecidableEq H] {d : ℕ}
  {T : LiftedLetters RT R₀.letters H} {act : H → RT.Perms → RT.Perms} {X : CompressedExpansion R₀.signature}
  {letterP : Program (ℕ × Bool) ℕ PB NB} {letter_run : ∀ x, letterP.run x = (X.letterOf x).val}
  {code : RT.Perms ↪ Fin d} {d₀ : ℕ} {code₀ : R₀.Perms ↪ Fin d₀}
  {c : CExpr R₀.signature} {P₀ : DecoProgram} {y : List (Fin d)} {b : EvenProg.TDBase Tb Gl}
  {e : WEnvL Tb Gl R₀ H d}

/-- **The tokens of the environment of an expression are the tokens of the expression.** -/
theorem routeTok_toks
    (he : (EvenProg.envLP Tb LB Gl T X letterP letter_run code act code₀).run (((c, P₀), y), b) = e) :
    (EvenProg.elToks Tb LB Gl R₀ H d).run e = c.tokens := by
  subst he
  rw [EvenProg.envLP_run, EvenProg.elToks_run]

/-- **The number of tokens of the environment of an expression is that of the expression.** -/
theorem routeTok_len
    (he : (EvenProg.envLP Tb LB Gl T X letterP letter_run code act code₀).run (((c, P₀), y), b) = e) :
    ((EvenProg.elToks Tb LB Gl R₀ H d).run e).length = c.tokens.length := by
  rw [routeTok_toks he]

omit [Group H] in
/-- **The offset of the word nodes at the first token is `0`**: no word token comes before it. -/
theorem routeTok_off0 (e : WEnvL Tb Gl R₀ H d) : (EvenProg.envOffProgram Tb LB Gl R₀ H d).run (e, 0) = 0 := by
  rw [EvenProg.envOffP_run, List.take_zero, List.map_nil, List.sum_nil]

/-- **The tag of the root token of a composite is `8`.** -/
theorem routeTok_tagC
    (he : (EvenProg.envLP Tb LB Gl T X letterP letter_run code act code₀).run (((c, P₀), y), b) = e)
    {f g : CExpr R₀.signature} {q v : ℕ} (hs : SubAt c 0 0 (.comp f g) q v) :
    (EvenProg.tagELP Tb LB Gl R₀ H d).run (e, EvenProg.rootAt q (.comp f g)) = 8 := by
  subst he
  rw [EvenProg.tagELP_run, EvenProg.envLP_run]
  exact EvenProg.tag_root c hs

/-- **The tag of the root token of a tensor product is `9`.** -/
theorem routeTok_tagT
    (he : (EvenProg.envLP Tb LB Gl T X letterP letter_run code act code₀).run (((c, P₀), y), b) = e)
    {f g : CExpr R₀.signature} {q v : ℕ} (hs : SubAt c 0 0 (.tensor f g) q v) :
    (EvenProg.tagELP Tb LB Gl R₀ H d).run (e, EvenProg.rootAt q (.tensor f g)) = 9 := by
  subst he
  rw [EvenProg.tagELP_run, EvenProg.envLP_run]
  exact EvenProg.tag_root c hs

/-- **The tag of the root token of a node read at its output is neither `8` nor `9`**: the node is neither a
composite nor a tensor product (`IsLeafC`). -/
theorem routeTok_tagL
    (he : (EvenProg.envLP Tb LB Gl T X letterP letter_run code act code₀).run (((c, P₀), y), b) = e)
    {s : CExpr R₀.signature} {q v : ℕ} (hs : SubAt c 0 0 s q v) (hl : IsLeafC s) :
    (EvenProg.tagELP Tb LB Gl R₀ H d).run (e, EvenProg.rootAt q s) ≠ 8 ∧
      (EvenProg.tagELP Tb LB Gl R₀ H d).run (e, EvenProg.rootAt q s) ≠ 9 := by
  subst he
  have ht : (EvenProg.tagELP Tb LB Gl R₀ H d).run ((EvenProg.envLP Tb LB Gl T X letterP letter_run code act
      code₀).run (((c, P₀), y), b), EvenProg.rootAt q s) = EvenProg.rootTag s := by
    rw [EvenProg.tagELP_run, EvenProg.envLP_run]
    exact EvenProg.tag_root c hs
  rw [ht]
  cases s with
  | comp _ _ => exact hl.elim
  | tensor _ _ => exact hl.elim
  | select ls => cases ls <;> simp [EvenProg.rootTag]
  | _ => simp [EvenProg.rootTag]

/-- **At the root token of a composite the block test is the island test or the test of an occurrence read at its
output** (Lemma 14.36, the case of a box of the fixed list): the island test of the tokens of the composite, where the
island program computes the
island test on tokens, and `occReadNode` of its arms. -/
theorem routeTok_isl
    (he : (EvenProg.envLP Tb LB Gl T X letterP letter_run code act code₀).run (((c, P₀), y), b) = e)
    (islandTokProgram : Program (List CToken) Bool (listBitEncoding ctokenBits) BB) (isIslandC : CExpr R₀.signature → Bool)
    (hisl : ∀ s : CExpr R₀.signature, islandTokProgram.run s.tokens = isIslandC s)
    (carriesC : Fin R₀.signature.coupons → Bool) {f g : CExpr R₀.signature} {q v : ℕ}
    (hs : SubAt c 0 0 (.comp f g) q v) :
    (routeIslOccP Tb LB Gl R₀ H d islandTokProgram carriesC).run (e, EvenProg.rootAt q (.comp f g)) =
      (isIslandC (.comp f g) || occReadNode carriesC f g) := by
  have hlay := EvenProg.walkLayoutL_envL (T := Tb) (LB := LB) (Gl := Gl) (TL := T) (X := X) (letterP := letterP)
    (letter_run := letter_run) (code := code) (act := act) (code₀ := code₀) c P₀ y b carriesC isIslandC islandTokProgram
    hisl
  have h₁ : (EvenProg.islELP Tb LB Gl R₀ H d islandTokProgram).run ((EvenProg.envLP Tb LB Gl T X letterP letter_run code act
      code₀).run (((c, P₀), y), b), EvenProg.rootAt q (.comp f g)) = isIslandC (.comp f g) :=
    hlay.island_comp f g q v hs
  have h₂ : (EvenProg.occELP Tb LB Gl R₀ H d carriesC).run ((EvenProg.envLP Tb LB Gl T X letterP letter_run code act
      code₀).run (((c, P₀), y), b), EvenProg.rootAt q (.comp f g)) = occReadNode carriesC f g :=
    hlay.occ_comp f g q v hs
  rw [he] at h₁ h₂
  rw [routeIslOccProgram_run, h₁, h₂]

/-- **The first token of a subterm is read at its root token** (`startELP`), off the records of the tokens. -/
theorem routeTok_start
    (he : (EvenProg.envLP Tb LB Gl T X letterP letter_run code act code₀).run (((c, P₀), y), b) = e)
    {s : CExpr R₀.signature} {q v : ℕ} (hs : SubAt c 0 0 s q v) :
    (EvenProg.startELP Tb LB Gl R₀ H d).run (e, EvenProg.rootAt q s) = q := by
  subst he
  rw [EvenProg.startELP_run, EvenProg.envLP_run]
  exact congrArg Prod.fst (EvenProg.recAt_root code₀ (eraseDecorated P₀) [] c hs)

/-- **The permutation of the input word of a subterm is read at its root token** (Lemma 14.37), off the records
at the lifts, at the word program of the decorated program. -/
theorem routeTok_inPt
    (he : (EvenProg.envLP Tb LB Gl T X letterP letter_run code act code₀).run (((c, P₀), y), b) = e)
    {s : CExpr R₀.signature} {q v : ℕ} (hs : SubAt c 0 0 s q v) :
    (EvenProg.liftInPP (EvenProg.elLRecs Tb LB Gl R₀ H d)).run (e, EvenProg.rootAt q s) =
      EvenProg.inPC T X (eraseDecorated P₀) s := by
  subst he
  exact EvenProg.inELP_root c P₀ y b hs

/-- **The permutation of the output word of a subterm is read at its root token** (Lemma 14.37), off the
records at the lifts, at the word program of the decorated program. -/
theorem routeTok_outPt
    (he : (EvenProg.envLP Tb LB Gl T X letterP letter_run code act code₀).run (((c, P₀), y), b) = e)
    {s : CExpr R₀.signature} {q v : ℕ} (hs : SubAt c 0 0 s q v) :
    (EvenProg.liftOutPP (EvenProg.elLRecs Tb LB Gl R₀ H d)).run (e, EvenProg.rootAt q s) =
      EvenProg.outPC T X (eraseDecorated P₀) s := by
  subst he
  exact EvenProg.outELP_root c P₀ y b hs

/-- **The second arm of a composite reads the oracle after the word nodes of the first** (Lemma 14.37): the offset at
the token after the first arm is the offset at its first token plus its word nodes. -/
theorem routeTok_offC
    (he : (EvenProg.envLP Tb LB Gl T X letterP letter_run code act code₀).run (((c, P₀), y), b) = e)
    {f g : CExpr R₀.signature} {q v : ℕ} (hs : SubAt c 0 0 (.comp f g) q v) :
    (EvenProg.envOffProgram Tb LB Gl R₀ H d).run (e, q + f.tokens.length) =
      (EvenProg.envOffProgram Tb LB Gl R₀ H d).run (e, q) + nWord f :=
  EvenProg.envOffP_sub Tb LB Gl R₀ H d e (routeTok_toks he) (SubAt.compL hs)

/-- **The second arm of a tensor product reads the oracle after the word nodes of the first** (Lemma 14.37): the offset
at the token after the first arm is the offset at its first token plus its word nodes. -/
theorem routeTok_offT
    (he : (EvenProg.envLP Tb LB Gl T X letterP letter_run code act code₀).run (((c, P₀), y), b) = e)
    {f g : CExpr R₀.signature} {q v : ℕ} (hs : SubAt c 0 0 (.tensor f g) q v) :
    (EvenProg.envOffProgram Tb LB Gl R₀ H d).run (e, q + f.tokens.length) =
      (EvenProg.envOffProgram Tb LB Gl R₀ H d).run (e, q) + nWord f :=
  EvenProg.envOffP_sub Tb LB Gl R₀ H d e (routeTok_toks he) (SubAt.tens_l hs)

end Facts

end SymPlGH.Record.Direct
