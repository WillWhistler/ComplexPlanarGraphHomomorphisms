module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenWalkEnvBase
public import SymPlGH.Evaluation.Odd.Record.Even.EvenWalkParams
public import SymPlGH.Evaluation.Odd.Record.Even.EvenWalkLiftRecsP

/-!
# The environment of the walk at the lifts

Lemma 14.37, at the lifts of the letters (Lemmas 13.25, 14.24 and 14.37)Lemmas The walk at the
lifts runs over a compressed expression of the untyped letters and reads its blocks at the typed datum. Its environment
(`WEnvL`) holds the tokens of the expression with their records, the tuple of its variables, the records at the lifts
of its tokens, the table of the permutations of the words of its word program, and the base of an environment at the
typed datum on which the island cores are evaluated (`TDBase`). The environment program (`envLP`) computes the
records, the records at the lifts and the table from the expression, its decorated program and the tuple, by the passes
of the walk (`envLP_run`).

The walk reads the data of the subterm at a token off the tokens and the records (`tagELP`, `startELP`, `nVELP`,
`iLELP`, `islELP`, `occELP`), the permutations of its words and its top labels off the records at the lifts (`liftInPP`,
`liftOutPP`, `liftTopProgram`), and, at an island core, the tokens of the core (`sliceELP`), the part of the tuple of its
variables (`ysELP`), the table and the base. On the environment of an expression these are the data of the walk at the
lifts (`walkLayoutL_envL`) and the data the hook at the lifts reads at every subterm (`sliceELP_root`, `ysELP_root`,
`inELP_root`, `outELP_root`, `elTab_envLP`, `elBase_envLP`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record.EvenProg

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (CExpr CToken ctokenBits DecoProgram WordProgram CompressedExpansion compressBits
  decoProgramBits eraseDecorated liftBits liftTableBits wordPermTable wordPermTableProgram wordPermTableProgram_run)
open SymPlGH.Record.Direct.CompileProg (NB BB PB lensOf lensProgram lensProgram_run)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}

/-! ## The environment -/

section Env

variable (T : EvenTables M hsize Λ val) (LB : LedgerOps Λ) (Gl : List ℕ) (R₀ : RecordDatum L) (H : Type)
  [Fintype H] [DecidableEq H] (d : ℕ)

/-- **The environment of the walk at the lifts**: the tokens of the expression with their records over the untyped
datum, the tuple of the variables, the records at the lifts of the tokens, the table of the permutations of the words
and the base of an environment at the typed datum. -/
abbrev WEnvL := ((List CToken × List (ARec R₀.Perms)) × List (Fin d)) ×
  ((List (LRec H R.Perms) × List (H × H)) × TDBase T Gl)

/-- The encoding of the environment at the lifts. -/
abbrev wenvLBits : BitEncoding (WEnvL T Gl R₀ H d) :=
  prodBitEncoding (prodBitEncoding (prodBitEncoding (listBitEncoding ctokenBits) (listBitEncoding (arecBits R₀)))
      (listBitEncoding (finBitEncoding d)))
    (prodBitEncoding (prodBitEncoding (listBitEncoding (lrecBits R H)) (liftTableBits H)) (tdBaseBits T LB Gl))

local notation "EL" => WEnvL T Gl R₀ H d
local notation "ELB" => wenvLBits T LB Gl R₀ H d

/-- The tokens of the environment. -/
def elToks : Program EL (List CToken) ELB (listBitEncoding ctokenBits) :=
  (projectFirst _ _).comp ((projectFirst _ _).comp (projectFirst _ _))
/-- The records of the environment. -/
def elRecs : Program EL (List (ARec R₀.Perms)) ELB (listBitEncoding (arecBits R₀)) :=
  (projectSecond _ _).comp ((projectFirst _ _).comp (projectFirst _ _))
/-- The tuple of the variables. -/
def elYs : Program EL (List (Fin d)) ELB (listBitEncoding (finBitEncoding d)) :=
  (projectSecond _ _).comp (projectFirst _ _)
/-- The records at the lifts. -/
def elLRecs : Program EL (List (LRec H R.Perms)) ELB (listBitEncoding (lrecBits R H)) :=
  (projectFirst _ _).comp ((projectFirst _ _).comp (projectSecond _ _))
/-- **The table of the permutations of the words**, read off the environment. -/
def elTabProgram : Program EL (List (H × H)) ELB (liftTableBits H) :=
  (projectSecond _ _).comp ((projectFirst _ _).comp (projectSecond _ _))
/-- **The base of an environment at the typed datum**, read off the environment. -/
def elBaseProgram : Program EL (TDBase T Gl) ELB (tdBaseBits T LB Gl) := (projectSecond _ _).comp (projectSecond _ _)

/-- The program of the tokens of the environment at the lifts returns them. -/
@[simp] theorem elToks_run (e : EL) : (elToks T LB Gl R₀ H d).run e = e.1.1.1 := rfl
/-- The program of the records of the environment at the lifts returns them. -/
@[simp] theorem elRecs_run (e : EL) : (elRecs T LB Gl R₀ H d).run e = e.1.1.2 := rfl
/-- The program of the tuple of the environment at the lifts returns it. -/
@[simp] theorem elYs_run (e : EL) : (elYs T LB Gl R₀ H d).run e = e.1.2 := rfl
/-- The program of the lifted records returns them. -/
@[simp] theorem elLRecs_run (e : EL) : (elLRecs T LB Gl R₀ H d).run e = e.2.1.1 := rfl
/-- The program of the lifted tables returns them. -/
@[simp] theorem elTabProgram_run (e : EL) : (elTabProgram T LB Gl R₀ H d).run e = e.2.1.2 := rfl
/-- The program of the base environment returns it. -/
@[simp] theorem elBaseProgram_run (e : EL) : (elBaseProgram T LB Gl R₀ H d).run e = e.2.2 := rfl

/-! ## The data at a token -/

local notation "PIL" => EL × ℕ
local notation "PEL" => prodBitEncoding ELB NB

/-- The position read. -/
def elPosProgram : Program PIL ℕ PEL NB := projectSecond _ _
/-- The token at a position. -/
def elTokAt (p : Program PIL ℕ PEL NB) : Program PIL CToken PEL ctokenBits :=
  getDP p ((elToks T LB Gl R₀ H d).comp (projectFirst _ _)) (10, 0, (0, false), (0, false))
/-- The record at a position. -/
def elRecAt (p : Program PIL ℕ PEL NB) : Program PIL (ARec R₀.Perms) PEL (arecBits R₀) :=
  getDP p ((elRecs T LB Gl R₀ H d).comp (projectFirst _ _)) (0, 0, 0, 1)

/-- The position program returns the position of the input. -/
@[simp] theorem elPosProgram_run (x : PIL) : (elPosProgram T LB Gl R₀ H d).run x = x.2 := rfl

/-- The token program at the lifts returns the token at the computed position. -/
@[simp] theorem elTokAt_run (p : Program PIL ℕ PEL NB) (x : PIL) :
    (elTokAt T LB Gl R₀ H d p).run x = tokAt x.1.1.1.1 (p.run x) := by
  simp [elTokAt, tokAt]

/-- The record program at the lifts returns the record at the computed position. -/
@[simp] theorem elRecAt_run (p : Program PIL ℕ PEL NB) (x : PIL) :
    (elRecAt T LB Gl R₀ H d p).run x = recAt x.1.1.1.2 (p.run x) := by
  simp [elRecAt, recAt]

/-- **The tag of the token at the position.** -/
def tagELP : Program PIL ℕ PEL NB := (projectFirst _ _).comp (elTokAt T LB Gl R₀ H d (elPosProgram T LB Gl R₀ H d))
/-- **The first token of the subterm at the position.** -/
def startELP : Program PIL ℕ PEL NB := (projectFirst _ _).comp (elRecAt T LB Gl R₀ H d (elPosProgram T LB Gl R₀ H d))
/-- **The number of variables of the subterm at the position.** -/
def nVELP : Program PIL ℕ PEL NB :=
  (projectFirst _ _).comp ((projectSecond _ _).comp (elRecAt T LB Gl R₀ H d (elPosProgram T LB Gl R₀ H d)))
/-- **The length of the input word of the subterm at the position.** -/
def iLELP : Program PIL ℕ PEL NB :=
  (projectFirst _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp
    (elRecAt T LB Gl R₀ H d (elPosProgram T LB Gl R₀ H d))))
/-- **The tokens of the subterm whose root token is at the position.** -/
def sliceELP : Program PIL (List CToken) PEL (listBitEncoding ctokenBits) :=
  (takeFramedList _).comp ((subP (addP (elPosProgram T LB Gl R₀ H d) (constant _ NB 1)) (startELP T LB Gl R₀ H d)).fanout
    ((dropVariableFramedList _).comp ((startELP T LB Gl R₀ H d).fanout ((elToks T LB Gl R₀ H d).comp
      (projectFirst _ _)))))
/-- **The island test** on the tokens of the subterm at the position. -/
def islELP (islandTokProgram : Program (List CToken) Bool (listBitEncoding ctokenBits) BB) : Program PIL Bool PEL BB :=
  islandTokProgram.comp (sliceELP T LB Gl R₀ H d)
/-- **The test of an occurrence read at its output** at the composite whose root token is at the position. -/
def occELP (carries : Fin R₀.signature.coupons → Bool) : Program PIL Bool PEL BB :=
  let pm := subP (elPosProgram T LB Gl R₀ H d) (constant _ NB 1)
  let tf := elTokAt T LB Gl R₀ H d (subP ((projectFirst _ _).comp (elRecAt T LB Gl R₀ H d pm)) (constant _ NB 1))
  let tg := elTokAt T LB Gl R₀ H d pm
  andBP (andBP (isNatProgram ((projectFirst _ _).comp tf) 0)
      (notP ((carriesProgram carries).comp ((projectFirst _ _).comp ((projectSecond _ _).comp tf)))))
    (orBP (isNatProgram ((projectFirst _ _).comp tg) 6) (isNatProgram ((projectFirst _ _).comp tg) 7))

/-- The tag program at the lifts returns the tag of the token at the position. -/
@[simp] theorem tagELP_run (x : PIL) : (tagELP T LB Gl R₀ H d).run x = (tokAt x.1.1.1.1 x.2).1 := by
  simp [tagELP]

/-- The start program at the lifts returns the start of the record at the position. -/
@[simp] theorem startELP_run (x : PIL) : (startELP T LB Gl R₀ H d).run x = (recAt x.1.1.1.2 x.2).1 := by
  simp [startELP]

/-- The program of the number of variables at the lifts returns it from the record at the position. -/
@[simp] theorem nVELP_run (x : PIL) : (nVELP T LB Gl R₀ H d).run x = (recAt x.1.1.1.2 x.2).2.1 := by
  simp [nVELP]

/-- The program of the input length at the lifts returns it from the record at the position. -/
@[simp] theorem iLELP_run (x : PIL) : (iLELP T LB Gl R₀ H d).run x = (recAt x.1.1.1.2 x.2).2.2.1 := by
  simp [iLELP]

/-- The slice program at the lifts returns the slice of the tokens at the position. -/
theorem sliceELP_run (x : PIL) : (sliceELP T LB Gl R₀ H d).run x = sliceAt x.1.1.1.1 x.1.1.1.2 x.2 := by
  simp [sliceELP, sliceAt]

/-- The island program at the lifts runs the island test on the slice at the position. -/
theorem islELP_run (islandTokProgram : Program (List CToken) Bool (listBitEncoding ctokenBits) BB) (x : PIL) :
    (islELP T LB Gl R₀ H d islandTokProgram).run x = islandTokProgram.run (sliceAt x.1.1.1.1 x.1.1.1.2 x.2) := by
  simp only [islELP, Program.comp_run, sliceELP_run]

/-- The program of the coupon occurrence at the lifts returns the occurrence test at the position. -/
theorem occELP_run (carries : Fin R₀.signature.coupons → Bool) (x : PIL) :
    (occELP T LB Gl R₀ H d carries).run x = occAt carries x.1.1.1.1 x.1.1.1.2 x.2 := by
  simp only [occELP, andBP_run, orBP_run, isNatProgram_run, notP_run, Program.comp_run, projectFirst_run,
    projectSecond_run, elTokAt_run, elRecAt_run, subP_run, constant_run, elPosProgram_run, carriesProgram_run, occAt]
  rw [Bool.eq_iff_iff]
  simp [beq_iff_eq]

/-- **The part of the tuple of the variables of the subterm at a token**, from the first variable: the tuple from the
first variable, cut at the number of variables of the subterm. -/
def ysELP : Program (EL × (ℕ × ℕ)) (List (Fin d)) (prodBitEncoding ELB (prodBitEncoding NB NB))
    (listBitEncoding (finBitEncoding d)) :=
  let I := prodBitEncoding ELB (prodBitEncoding NB NB)
  let e : Program _ EL I ELB := projectFirst _ _
  let q : Program _ ℕ I NB := (projectFirst _ _).comp (projectSecond _ _)
  let v : Program _ ℕ I NB := (projectSecond _ _).comp (projectSecond _ _)
  let nv : Program _ ℕ I NB := (nVELP T LB Gl R₀ H d).comp (e.fanout q)
  (takeFramedList _).comp (nv.fanout ((dropVariableFramedList _).comp (v.fanout ((elYs T LB Gl R₀ H d).comp e))))

/-- The program of the tuple segment at the lifts returns the entries of the tuple from `v`, as many as the variables
of the node at `q`. -/
theorem ysELP_run (e : EL) (q v : ℕ) :
    (ysELP T LB Gl R₀ H d).run (e, (q, v)) = (e.1.2.drop v).take (recAt e.1.1.2 q).2.1 := by
  simp [ysELP]

end Env

/-! ## The environment of an expression -/

section Instance

variable (T : EvenTables M hsize Λ val) (LB : LedgerOps Λ) (Gl : List ℕ) {R₀ : RecordDatum L} {H : Type} [Group H]
  [Fintype H] [DecidableEq H] {d : ℕ} (TL : LiftedLetters R R₀.letters H) (X : CompressedExpansion R₀.signature)
  (letterP : Program (ℕ × Bool) ℕ PB NB) (letter_run : ∀ x, letterP.run x = (X.letterOf x).val)
  (code : R.Perms ↪ Fin d) (act : H → R.Perms → R.Perms) {d₀ : ℕ} (code₀ : R₀.Perms ↪ Fin d₀)

/-- The encoding of the data of an environment at the lifts. -/
abbrev envLInBits : BitEncoding (((CExpr R₀.signature × DecoProgram) × List (Fin d)) × TDBase T Gl) :=
  prodBitEncoding (prodBitEncoding (prodBitEncoding compressBits decoProgramBits) (listBitEncoding (finBitEncoding d)))
    (tdBaseBits T LB Gl)

/-- **The environment of the walk at the lifts as a program**: from the expression, its decorated program, the tuple of
its variables and a base at the typed datum, the tokens and their records (read with the empty tuple over the untyped
datum, whose top labels the walk at the lifts does not read), the tuple, the records at the lifts of the tokens, the
table of the permutations of the words of the program and the base. -/
def envLP : Program (((CExpr R₀.signature × DecoProgram) × List (Fin d)) × TDBase T Gl) (WEnvL T Gl R₀ H d)
    (envLInBits T LB Gl (R₀ := R₀) (d := d)) (wenvLBits T LB Gl R₀ H d) :=
  let I := envLInBits T LB Gl (R₀ := R₀) (d := d)
  let c : Program _ (CExpr R₀.signature) I compressBits := (projectFirst _ _).comp ((projectFirst _ _).comp
    (projectFirst _ _))
  let P : Program _ DecoProgram I decoProgramBits := (projectSecond _ _).comp ((projectFirst _ _).comp
    (projectFirst _ _))
  let y : Program _ (List (Fin d)) I (listBitEncoding (finBitEncoding d)) := (projectSecond _ _).comp
    (projectFirst _ _)
  let b : Program _ (TDBase T Gl) I (tdBaseBits T LB Gl) := projectSecond _ _
  let toks : Program _ (List CToken) I (listBitEncoding ctokenBits) := (tokensP (R := R₀)).comp c
  let ws : Program _ WordProgram I (listBitEncoding SymPlGH.Record.Direct.wordNodeBits) :=
    SymPlGH.Record.Direct.CompileProg.eraseProgram.comp P
  let recs : Program _ (List (ARec R₀.Perms)) I (listBitEncoding (arecBits R₀)) :=
    (recsProgram code₀).comp (((lensProgram.comp P).fanout (constant _ (listBitEncoding (finBitEncoding d₀)) [])).fanout
      toks)
  let lrecs : Program _ (List (LRec H R.Perms)) I (listBitEncoding (lrecBits R H)) :=
    (liftRecsProgram TL X letterP letter_run code act).comp ((toks.fanout ws).fanout y)
  let tab : Program _ (List (H × H)) I (liftTableBits H) := (wordPermTableProgram TL X letterP letter_run).comp ws
  ((toks.fanout recs).fanout y).fanout ((lrecs.fanout tab).fanout b)

/-- **The run of the environment program at the lifts.** -/
theorem envLP_run (c : CExpr R₀.signature) (P : DecoProgram) (y : List (Fin d)) (b : TDBase T Gl) :
    (envLP T LB Gl TL X letterP letter_run code act code₀).run (((c, P), y), b) =
      (((c.tokens, recsOf code₀ (eraseDecorated P) [] c 0 0), y),
        ((liftRecsOf TL X (eraseDecorated P) code act y c 0, wordPermTable TL X (eraseDecorated P)), b)) := by
  simp only [envLP, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run, tokensP_run,
    constant_run, lensProgram_run, SymPlGH.Record.Direct.CompileProg.eraseProgram_run, recsProgram_recsOf,
    liftRecsProgram_run, wordPermTableProgram_run]

variable {T LB Gl TL X letterP letter_run code act code₀}

/-- **On the environment of an expression the programs give the data of the walk at the lifts** (Lemma 14.37): the
tags, first tokens, numbers of variables, input lengths, island and occurrence tests from the tokens and the records,
the permutations of the words and the top labels from the records at the lifts. -/
theorem walkLayoutL_envL (c : CExpr R₀.signature) (P : DecoProgram) (y : List (Fin d)) (b : TDBase T Gl)
    (carries : Fin R₀.signature.coupons → Bool) (isIslandC : CExpr R₀.signature → Bool)
    (islandTokProgram : Program (List CToken) Bool (listBitEncoding ctokenBits) BB)
    (hisl : ∀ s : CExpr R₀.signature, islandTokProgram.run s.tokens = isIslandC s) :
    WalkLayoutL code act (inPC TL X (eraseDecorated P)) (outPC TL X (eraseDecorated P)) (eraseDecorated P) carries
      isIslandC y
      (fun p => (tagELP T LB Gl R₀ H d).run ((envLP T LB Gl TL X letterP letter_run code act code₀).run
        (((c, P), y), b), p))
      (fun p => (startELP T LB Gl R₀ H d).run ((envLP T LB Gl TL X letterP letter_run code act code₀).run
        (((c, P), y), b), p))
      (fun p => (nVELP T LB Gl R₀ H d).run ((envLP T LB Gl TL X letterP letter_run code act code₀).run
        (((c, P), y), b), p))
      (fun p => (iLELP T LB Gl R₀ H d).run ((envLP T LB Gl TL X letterP letter_run code act code₀).run
        (((c, P), y), b), p))
      (fun p => (liftInPP (elLRecs T LB Gl R₀ H d)).run ((envLP T LB Gl TL X letterP letter_run code act code₀).run
        (((c, P), y), b), p))
      (fun p => (liftOutPP (elLRecs T LB Gl R₀ H d)).run ((envLP T LB Gl TL X letterP letter_run code act code₀).run
        (((c, P), y), b), p))
      (fun p ρ => (liftTopProgram (elLRecs T LB Gl R₀ H d)).run ((envLP T LB Gl TL X letterP letter_run code act code₀).run
        (((c, P), y), b), (p, ρ)))
      (fun p => (islELP T LB Gl R₀ H d islandTokProgram).run ((envLP T LB Gl TL X letterP letter_run code act code₀).run
        (((c, P), y), b), p))
      (fun p => (occELP T LB Gl R₀ H d carries).run ((envLP T LB Gl TL X letterP letter_run code act code₀).run
        (((c, P), y), b), p)) c := by
  have h := walkLayoutL_of_recs TL X (eraseDecorated P) code act y carries isIslandC _ _ _ _ _ _ c
    (walkLayout_of_recs code₀ (eraseDecorated P) [] c carries isIslandC islandTokProgram.run hisl)
  simp only [envLP_run, tagELP_run, startELP_run, nVELP_run, iLELP_run, liftInPP_run, liftOutPP_run, liftTopProgram_run,
    elLRecs_run, islELP_run, occELP_run]
  exact h

/-- **The tokens of every subterm at its root**, read off the environment of the expression. -/
theorem sliceELP_root (c : CExpr R₀.signature) (P : DecoProgram) (y : List (Fin d)) (b : TDBase T Gl)
    {J : CExpr R₀.signature} {q v : ℕ} (hJ : SubAt c 0 0 J q v) :
    (sliceELP T LB Gl R₀ H d).run ((envLP T LB Gl TL X letterP letter_run code act code₀).run (((c, P), y), b),
      rootAt q J) = J.tokens := by
  rw [sliceELP_run, envLP_run]
  exact sliceAt_root code₀ (eraseDecorated P) [] c hJ

/-- **The part of the tuple of the variables of every subterm**, read off the environment of the expression. -/
theorem ysELP_root (c : CExpr R₀.signature) (P : DecoProgram) (y : List (Fin d)) (b : TDBase T Gl)
    {J : CExpr R₀.signature} {q v : ℕ} (hJ : SubAt c 0 0 J q v) :
    (ysELP T LB Gl R₀ H d).run ((envLP T LB Gl TL X letterP letter_run code act code₀).run (((c, P), y), b),
      (rootAt q J, v)) = yseg y v J := by
  rw [ysELP_run, envLP_run]
  simp only
  rw [recAt_root code₀ (eraseDecorated P) [] c hJ]
  rfl

/-- **The permutation of the input word of every subterm at its root.** -/
theorem inELP_root (c : CExpr R₀.signature) (P : DecoProgram) (y : List (Fin d)) (b : TDBase T Gl)
    {s : CExpr R₀.signature} {q v : ℕ} (hs : SubAt c 0 0 s q v) :
    (liftInPP (elLRecs T LB Gl R₀ H d)).run ((envLP T LB Gl TL X letterP letter_run code act code₀).run
      (((c, P), y), b), rootAt q s) = inPC TL X (eraseDecorated P) s := by
  rw [liftInPP_run, elLRecs_run, envLP_run, liftRecAt_root TL X (eraseDecorated P) code act y c hs]
  rfl

/-- **The permutation of the output word of every subterm at its root.** -/
theorem outELP_root (c : CExpr R₀.signature) (P : DecoProgram) (y : List (Fin d)) (b : TDBase T Gl)
    {s : CExpr R₀.signature} {q v : ℕ} (hs : SubAt c 0 0 s q v) :
    (liftOutPP (elLRecs T LB Gl R₀ H d)).run ((envLP T LB Gl TL X letterP letter_run code act code₀).run
      (((c, P), y), b), rootAt q s) = outPC TL X (eraseDecorated P) s := by
  rw [liftOutPP_run, elLRecs_run, envLP_run, liftRecAt_root TL X (eraseDecorated P) code act y c hs]
  rfl

end Instance

end SymPlGH.Evaluation.Odd.Record.EvenProg
