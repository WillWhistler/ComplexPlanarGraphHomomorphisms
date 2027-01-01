module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenWalkLeaves

/-!
# The data of the walk read off the environment

Lemma 14.37: the walk reads the
data of the subterm at a token from the tokens and the records of the environment: the tag of the token, the first
token of the subterm, its number of variables, the length of its input word, its top label (`wTagP`, `wStartProgram`,
`wNVP`, `wILP`, `wTopProgram`), the island test on the tokens of the subterm (`wIslProgram`) and the test of an occurrence read at
its output (`wOccProgram`). On an environment holding the tokens of the term and their records these are the data of the walk
(`walkLayout_params`). The cuts of the terms are the descents along the tokens at the context of the environment
(`wTkProgram`, `wDrProgram`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record.EvenProg

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (CExpr CToken ctokenBits DecoNode decoNodeBits DecoProgram)
open SymPlGH.Record.Direct.CompileProg (NB BB)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}

section Params

variable (T : EvenTables M hsize Λ val) (LB : LedgerOps Λ) (Gl : List ℕ) (d : ℕ)

local notation "PI" => WEnv T Gl d × ℕ
local notation "PE" => prodBitEncoding (wenvBits T LB Gl d) NB

/-- The tokens of the environment. -/
def pToks : Program PI (List CToken) PE (listBitEncoding ctokenBits) :=
  (projectFirst _ _).comp ((projectFirst _ _).comp ((projectFirst _ _).comp (projectFirst _ _)))

/-- The records of the environment. -/
def pRecs : Program PI (List (ARec R.Perms)) PE (listBitEncoding (arecBits R)) :=
  (projectSecond _ _).comp ((projectFirst _ _).comp ((projectFirst _ _).comp (projectFirst _ _)))

/-- The position read. -/
def wPosProgram : Program PI ℕ PE NB := projectSecond _ _

/-- The token at a position. -/
def pTokAt (p : Program PI ℕ PE NB) : Program PI CToken PE ctokenBits :=
  getDP p (pToks T LB Gl d) (10, 0, (0, false), (0, false))

/-- The record at a position. -/
def pRecAt (p : Program PI ℕ PE NB) : Program PI (ARec R.Perms) PE (arecBits R) :=
  getDP p (pRecs T LB Gl d) (0, 0, 0, 1)

/-- The program of the tokens of the environment returns them. -/
@[simp] theorem pToks_run (x : PI) : (pToks T LB Gl d).run x = x.1.1.1.1 := rfl
/-- The program of the records of the environment returns them. -/
@[simp] theorem pRecs_run (x : PI) : (pRecs T LB Gl d).run x = x.1.1.1.2 := rfl
/-- The position program returns the position of the input. -/
@[simp] theorem wPosProgram_run (x : PI) : (wPosProgram T LB Gl d).run x = x.2 := rfl

/-- The token program returns the token at the computed position. -/
@[simp] theorem pTokAt_run (p : Program PI ℕ PE NB) (x : PI) :
    (pTokAt T LB Gl d p).run x = tokAt x.1.1.1.1 (p.run x) := by
  simp [pTokAt, tokAt]

/-- The record program returns the record at the computed position. -/
@[simp] theorem pRecAt_run (p : Program PI ℕ PE NB) (x : PI) :
    (pRecAt T LB Gl d p).run x = recAt x.1.1.1.2 (p.run x) := by
  simp [pRecAt, recAt]

/-- The tag of the token at the position. -/
def wTagP : Program PI ℕ PE NB := (projectFirst _ _).comp (pTokAt T LB Gl d (wPosProgram T LB Gl d))

/-- The first token of the subterm at the position. -/
def wStartProgram : Program PI ℕ PE NB := (projectFirst _ _).comp (pRecAt T LB Gl d (wPosProgram T LB Gl d))

/-- The number of variables of the subterm at the position. -/
def wNVP : Program PI ℕ PE NB := (projectFirst _ _).comp ((projectSecond _ _).comp (pRecAt T LB Gl d (wPosProgram T LB Gl d)))

/-- The length of the input word of the subterm at the position. -/
def wILP : Program PI ℕ PE NB :=
  (projectFirst _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp (pRecAt T LB Gl d (wPosProgram T LB Gl d))))

/-- The top label of the subterm at the position. -/
def wTopProgram : Program PI R.Perms PE permsBits :=
  (projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp (pRecAt T LB Gl d (wPosProgram T LB Gl d))))

/-- The tokens of the subterm whose root token is at the position. -/
def pSlice : Program PI (List CToken) PE (listBitEncoding ctokenBits) :=
  (takeFramedList _).comp ((subP (addP (wPosProgram T LB Gl d) (constant _ NB 1)) (wStartProgram T LB Gl d)).fanout
    ((dropVariableFramedList _).comp ((wStartProgram T LB Gl d).fanout (pToks T LB Gl d))))

/-- **The island test** on the tokens of the subterm at the position. -/
def wIslProgram (islandTokProgram : Program (List CToken) Bool (listBitEncoding ctokenBits) BB) : Program PI Bool PE BB :=
  islandTokProgram.comp (pSlice T LB Gl d)

/-- The conjunction of two tests. -/
def andBP {I : Type} {eI : BitEncoding I} (x y : Program I Bool eI BB) : Program I Bool eI BB :=
  (ofFiniteDomain (prodBitEncoding BB BB) BB fun q => q.1 && q.2).comp (x.fanout y)

/-- The disjunction of two tests. -/
def orBP {I : Type} {eI : BitEncoding I} (x y : Program I Bool eI BB) : Program I Bool eI BB :=
  (ofFiniteDomain (prodBitEncoding BB BB) BB fun q => q.1 || q.2).comp (x.fanout y)

/-- The conjunction program returns the conjunction of the two values. -/
@[simp] theorem andBP_run {I : Type} {eI : BitEncoding I} (x y : Program I Bool eI BB) (i : I) :
    (andBP x y).run i = (x.run i && y.run i) := by
  simp [andBP]

/-- The disjunction program returns the disjunction of the two values. -/
@[simp] theorem orBP_run {I : Type} {eI : BitEncoding I} (x y : Program I Bool eI BB) (i : I) :
    (orBP x y).run i = (x.run i || y.run i) := by
  simp [orBP]

/-- Whether a coupon carries positions, on numbers, as a table. -/
def carriesProgram (carries : Fin R.signature.coupons → Bool) : Program ℕ Bool NB BB :=
  fixedFiniteValueTableProgram NB BB (List.range R.signature.coupons) (carriesN carries) false

/-- The program of the carrying test of a coupon number returns `carriesN`. -/
theorem carriesProgram_run (carries : Fin R.signature.coupons → Bool) (k : ℕ) :
    (carriesProgram (R := R) carries).run k = carriesN carries k := by
  by_cases hk : k < R.signature.coupons
  · exact fixedFiniteValueTableProgram_mem _ _ _ _ _ _ (List.mem_range.mpr hk)
  · rw [carriesProgram, table_run_of_not_mem _ _ _ _ _ _ (by simpa using hk)]
    simp [carriesN, hk]

/-- **The test of an occurrence read at its output** at the composite whose root token is at the position. -/
def wOccProgram (carries : Fin R.signature.coupons → Bool) : Program PI Bool PE BB :=
  let pm := subP (wPosProgram T LB Gl d) (constant _ NB 1)
  let tf := pTokAt T LB Gl d (subP ((projectFirst _ _).comp (pRecAt T LB Gl d pm)) (constant _ NB 1))
  let tg := pTokAt T LB Gl d pm
  andBP (andBP (isNatProgram ((projectFirst _ _).comp tf) 0)
      (notP ((carriesProgram carries).comp ((projectFirst _ _).comp ((projectSecond _ _).comp tf)))))
    (orBP (isNatProgram ((projectFirst _ _).comp tg) 6) (isNatProgram ((projectFirst _ _).comp tg) 7))

/-- The tag program returns the tag of the token at the position. -/
@[simp] theorem wTagProgram_run (x : PI) : (wTagP T LB Gl d).run x = (tokAt x.1.1.1.1 x.2).1 := by
  simp [wTagP]

/-- The start program returns the start of the record at the position. -/
@[simp] theorem wStartProgram_run (x : PI) : (wStartProgram T LB Gl d).run x = (recAt x.1.1.1.2 x.2).1 := by
  simp [wStartProgram]

/-- The program of the number of variables returns it from the record at the position. -/
@[simp] theorem wNVP_run (x : PI) : (wNVP T LB Gl d).run x = (recAt x.1.1.1.2 x.2).2.1 := by
  simp [wNVP]

/-- The program of the input length returns it from the record at the position. -/
@[simp] theorem wILP_run (x : PI) : (wILP T LB Gl d).run x = (recAt x.1.1.1.2 x.2).2.2.1 := by
  simp [wILP]

/-- The top program returns the top label of the record at the position. -/
@[simp] theorem wTopProgram_run (x : PI) : (wTopProgram T LB Gl d).run x = (recAt x.1.1.1.2 x.2).2.2.2 := by
  simp [wTopProgram]

/-- The slice program returns the slice of the tokens at the position. -/
theorem pSlice_run (x : PI) : (pSlice T LB Gl d).run x = sliceAt x.1.1.1.1 x.1.1.1.2 x.2 := by
  simp [pSlice, sliceAt]

/-- The island program runs the island test on the slice at the position. -/
theorem wIslProgram_run (islandTokProgram : Program (List CToken) Bool (listBitEncoding ctokenBits) BB) (x : PI) :
    (wIslProgram T LB Gl d islandTokProgram).run x = islandTokProgram.run (sliceAt x.1.1.1.1 x.1.1.1.2 x.2) := by
  simp only [wIslProgram, Program.comp_run, pSlice_run]

/-- The occurrence program returns the occurrence test at the position. -/
theorem wOccProgram_run (carries : Fin R.signature.coupons → Bool) (x : PI) :
    (wOccProgram T LB Gl d carries).run x = occAt carries x.1.1.1.1 x.1.1.1.2 x.2 := by
  simp only [wOccProgram, andBP_run, orBP_run, isNatProgram_run, notP_run, Program.comp_run, projectFirst_run,
    projectSecond_run, pTokAt_run, pRecAt_run, subP_run, constant_run, wPosProgram_run, carriesProgram_run, occAt]
  rw [Bool.eq_iff_iff]
  simp [beq_iff_eq]

/-- **On an environment with the tokens of the term and their records, the programs give the data of the walk.** -/
theorem walkLayout_params {code : R.Perms ↪ Fin d} {ws : SymPlGH.Record.Direct.WordProgram} {y : List (Fin d)}
    {c : CExpr R.signature} (carries : Fin R.signature.coupons → Bool) (isIslandC : CExpr R.signature → Bool)
    (islandTokProgram : Program (List CToken) Bool (listBitEncoding ctokenBits) BB)
    (hisl : ∀ s : CExpr R.signature, islandTokProgram.run s.tokens = isIslandC s) (env : WEnv T Gl d)
    (htoks : env.1.1.1 = c.tokens) (hrecs : env.1.1.2 = recsOf code ws y c 0 0) :
    WalkLayout code ws carries isIslandC y (fun p => (wTagP T LB Gl d).run (env, p))
      (fun p => (wStartProgram T LB Gl d).run (env, p)) (fun p => (wNVP T LB Gl d).run (env, p))
      (fun p => (wILP T LB Gl d).run (env, p)) (fun p => (wTopProgram T LB Gl d).run (env, p))
      (fun p => (wIslProgram T LB Gl d islandTokProgram).run (env, p)) (fun p => (wOccProgram T LB Gl d carries).run (env, p)) c := by
  have h := walkLayout_of_recs code ws y c carries isIslandC islandTokProgram.run hisl
  simp only [wTagProgram_run, wStartProgram_run, wNVP_run, wILP_run, wTopProgram_run, wIslProgram_run, wOccProgram_run, htoks, hrecs]
  exact h

/-! ### The cuts of the terms -/

/-- The context of the descents, read off the environment. -/
def pCtx {Z : Type} {eZ : BitEncoding Z} : Program (WEnv T Gl d × Z) (DCtx R) (prodBitEncoding (wenvBits T LB Gl d) eZ)
    (dctxBits R) :=
  (xC T LB Gl).comp ((((projectFirst _ _).comp ((projectSecond _ _).comp (projectFirst _ _)))).fanout
    (constant _ decoNodeBits DecoNode.empty))

/-- The context program returns the decorated program context of the environment. -/
@[simp] theorem pCtx_run {Z : Type} {eZ : BitEncoding Z} (x : WEnv T Gl d × Z) :
    (pCtx T LB Gl d (eZ := eZ)).run x = x.1.2.1.1.1 := rfl

/-- **The prefix of a term** at the context of the environment. -/
def wTkProgram : Program (WEnv T Gl d × (List (Tok R) × ℕ)) (List (Tok R))
    (prodBitEncoding (wenvBits T LB Gl d) (prodBitEncoding (termBits R) NB)) (termBits R) :=
  (termTakeProgram R).comp ((pCtx T LB Gl d).fanout (projectSecond _ _))

/-- **The suffix of a term** at the context of the environment. -/
def wDrProgram : Program (WEnv T Gl d × (List (Tok R) × ℕ)) (List (Tok R))
    (prodBitEncoding (wenvBits T LB Gl d) (prodBitEncoding (termBits R) NB)) (termBits R) :=
  (termDropProgram R).comp ((pCtx T LB Gl d).fanout (projectSecond _ _))

/-- The prefix program of the walk returns the prefix of the term in the context of the environment. -/
theorem wTkProgram_run (x : WEnv T Gl d × (List (Tok R) × ℕ)) :
    (wTkProgram T LB Gl d).run x = (termTakeProgram R).run (x.1.2.1.1.1, x.2) := rfl

/-- The suffix program of the walk returns the suffix of the term in the context of the environment. -/
theorem wDrProgram_run (x : WEnv T Gl d × (List (Tok R) × ℕ)) :
    (wDrProgram T LB Gl d).run x = (termDropProgram R).run (x.1.2.1.1.1, x.2) := rfl

/-- **The term operations of the walk at an environment with the context of the program** are those of the
representation. -/
theorem walkOps_env (P : DecoProgram) (D : DecoReading R) (lens : List ℕ) (vals : List R.Perms)
    (hC : DCtx.Fits (P, lens, vals) D) (env : WEnv T Gl d) (hctx : env.2.1.1.1 = (P, lens, vals))
    (HoutO : CExpr R.signature → ℕ → DecoSel R R.Perms → DecoSel R R.Perms)
    (hout : ∀ c off σ, NoDupRef σ → NoDupRef (HoutO c off σ)) :
    WalkOps (decoAlg P D) HoutO DecoSel.tokens NoDupRef (fun σ n => (wTkProgram T LB Gl d).run (env, (σ, n)))
      (fun σ n => (wDrProgram T LB Gl d).run (env, (σ, n))) (fun h σ => σ.map (moveTok h))
      (fun a b => a ++ b ++ [catTok]) := by
  have e1 : (fun σ n => (wTkProgram T LB Gl d).run (env, (σ, n))) =
      fun σ n => (termTakeProgram R).run ((P, lens, vals), (σ, n)) := by
    funext σ n
    rw [wTkProgram_run]
    dsimp only
    rw [hctx]
  have e2 : (fun σ n => (wDrProgram T LB Gl d).run (env, (σ, n))) =
      fun σ n => (termDropProgram R).run ((P, lens, vals), (σ, n)) := by
    funext σ n
    rw [wDrProgram_run]
    dsimp only
    rw [hctx]
  rw [e1, e2]
  exact walkOps_deco P D lens vals hC HoutO hout

end Params

end SymPlGH.Evaluation.Odd.Record.EvenProg
