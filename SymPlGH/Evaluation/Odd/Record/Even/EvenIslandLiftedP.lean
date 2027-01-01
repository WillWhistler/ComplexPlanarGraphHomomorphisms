module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenIslandLiftedT
public import SymPlGH.Evaluation.Odd.Record.Even.EvenIslandLifted
public import SymPlGH.Evaluation.Odd.Record.Even.EvenProbeHook
public import SymPlGH.Evaluation.Odd.Record.Even.EvenWalkStepProgramL
public import SymPlGH.Evaluation.Odd.Record.Even.EvenWalkPass

/-!
# The hook at the lifts of an island core as a program

Lemma 14.37 at the lifts. At the frame of the end of an island core in the walk at the
lifts, the program `islandColLP` reads the hook at the lifts of the core (`islandHL`). It reads the tokens of the core
off the environment of the walk and types them at their lifts from the right lift of the frame (`coreTypedLP`, by
`liftsP` and `typedSliceP`); it reads the records of the typed core and the tuple of its variables and puts them on the
part of an environment at the typed datum that does not depend on the core, held by the environment of the walk
(`TDBase`, `tdEnv`); it types the input and the output selected words at the left lifts of the input and output words
of the core (`selTDLP`, by `typedSelProgram`); and it runs the hook of the probe evaluator at the typed datum
(`islandHookP`) on this input (`islandInLP`). Where the environment of the walk holds the tokens of the cores, the
permutations of the words of the subterms at their roots, the table of the permutations of the words of the word
program, the tuples of the variables and a base on which every core is an environment of the hook, and the selected
words are read off their encodings, the program is the hook at the lifts (`islandColLP_run`), at a core whose typed
node has the probe form. The hook reads the word program of the base through its port words (`islandH_congr`), which
are those of the typed word program. The typed node of a core keeps its local coupons and its word subdivisions
(`isLocalC_typedCExpr`, `isStripC_typedCExpr`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record.EvenProg

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (CExpr CToken ctokenBits liftBits liftTableBits DecoProgram eraseDecorated)
open SymPlGH.Record.Direct.CompileProg (NB BB WInfo wIsB)
open SymPlGH.Record.Direct.CoreProg (lengthProgram lengthProgram_run)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}

/-! ## The part of an environment that does not depend on the core -/

section Base

variable (T : EvenTables M hsize Λ val) (LB : LedgerOps Λ) (Gl : List ℕ)

/-- **The base of an environment**: the context of the program with the tables of its other line keys, the windows of
its port words and the oracle values; an environment is a core, its records and its variables on a base. -/
abbrev TDBase := (RCtx T × List (RestTab T Gl)) × (List WInfo × (OTab R × OTab R))

/-- The encoding of a base. -/
abbrev tdBaseBits : BitEncoding (TDBase T Gl) :=
  prodBitEncoding (prodBitEncoding (rctxBits T LB) (listBitEncoding (tabBits T LB (restKeyCard R Gl.length))))
    (prodBitEncoding wIsB (prodBitEncoding (otabBits R) (otabBits R)))

/-- The lengths of the nodes of the program of a base. -/
def baseLensProgram : Program (TDBase T Gl) (List ℕ) (tdBaseBits T LB Gl) (listBitEncoding NB) :=
  (projectFirst (listBitEncoding NB) (listBitEncoding (permsBits (R := R)))).comp
    ((projectSecond SymPlGH.Record.Direct.decoProgramBits
      (prodBitEncoding (listBitEncoding NB) (listBitEncoding (permsBits (R := R))))).comp
      ((projectFirst (dctxBits R) _).comp ((projectFirst (rctxBits T LB) _).comp
        (projectFirst _ (prodBitEncoding wIsB (prodBitEncoding (otabBits R) (otabBits R)))))))

/-- The base lengths program reads the lengths of the base. -/
@[simp] theorem baseLensProgram_run (b : TDBase T Gl) : (baseLensProgram T LB Gl).run b = b.1.1.1.2.1 := rfl

variable {d : ℕ} (code : R.Perms ↪ Fin d)

/-- **The environment of a compressed expression and a tuple on a base**: its tokens, its records and the tuple. -/
def tdEnv (P : DecoProgram) (c : CExpr R.signature) (y : List (Fin d)) (b : TDBase T Gl) : WEnv T Gl d :=
  (((c.tokens, recsOf code (eraseDecorated P) y c 0 0), y), b)

end Base

/-! ## The variables of the typed node -/

section Vars

variable {R₀ : RecordDatum L} {H : Type} [Group H] [Fintype H] (T : LiftedLetters R R₀.letters H)
  (lo : SymPlGH.Record.Direct.Letter → Fin R₀.letters)
  {mat : ∀ k, Matrix (WordIdx T.dim (R₀.signature.output k)) (WordIdx T.dim (R₀.signature.input k)) L.K}
  (I : T.CouponImage mat) (ws : SymPlGH.Record.Direct.WordProgram) (outP : CExpr R₀.signature → H)

end Vars

/-! ## The hook reads the word program through its port words -/

section Congr

open SymPlGH.Record.Direct (WordProgram portWordAt)

variable {d : ℕ} {code : R.Perms ↪ Fin d} {A : SelAlg R} {P : ProbeTables M hsize Λ val}
  {isLocal isStripP : CExpr R.signature → Bool} {LH : CExpr R.signature → List (Fin d) → ℕ → R.Perms → P.LEntry}
  {SH : CExpr R.signature → CExpr R.signature → CExpr R.signature → CExpr R.signature → List (Fin d) → ℕ →
    R.Perms → A.Sel → Fin M.blocks → (Fin M.blocks → P.Entry) → P.Entry}
  {PH : CExpr R.signature → List (Fin d) → ℕ → R.Perms → A.Sel → Fin M.blocks → P.Entry} {ws ws' : WordProgram}

end Congr

/-! ## The typed node keeps the probe form -/

section Form

open SymPlGH.Record.Direct (typedCExpr WordProgram)

variable {R₀ : RecordDatum L} {H : Type} [Group H] [Fintype H] (T : LiftedLetters R R₀.letters H)
  (lo : SymPlGH.Record.Direct.Letter → Fin R₀.letters)
  {mat : ∀ k, Matrix (WordIdx T.dim (R₀.signature.output k)) (WordIdx T.dim (R₀.signature.input k)) L.K}
  (I : T.CouponImage mat) (ws : WordProgram) (outP : CExpr R₀.signature → H) {closeL localL stripL leafL : ℕ → Bool}

end Form

/-! ## The input of the hook at the typed datum -/

section Input

variable {R₀ : RecordDatum L} {H : Type} [Group H] [Fintype H] (T : LiftedLetters R R₀.letters H)
  {mat : ∀ k, Matrix (WordIdx T.dim (R₀.signature.output k)) (WordIdx T.dim (R₀.signature.input k)) L.K}
  (I : T.CouponImage mat) (readers : Fin R₀.letters → ℕ) (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a)
  {d : ℕ} (code : R.Perms ↪ Fin d) (Tab : EvenTables M hsize Λ val) (LB : LedgerOps Λ) (Gl : List ℕ)
  {E : Type} (eE : BitEncoding E) {St : Type} (eSt : BitEncoding St)
  (sliceLP : Program (E × ℕ) (List CToken) (prodBitEncoding eE NB) (listBitEncoding ctokenBits))
  (inPP outPP : Program (E × ℕ) H (prodBitEncoding eE NB) (liftBits H))
  (tabLP : Program E (List (H × H)) eE (liftTableBits H))
  (ysLP : Program (E × (ℕ × ℕ)) (List (Fin d)) (prodBitEncoding eE (prodBitEncoding NB NB))
    (listBitEncoding (finBitEncoding d)))
  (baseLP : Program E (TDBase Tab Gl) eE (tdBaseBits Tab LB Gl))
  (denLP : Program (E × St) (TSel readers) (prodBitEncoding eE eSt) (listBitEncoding (tslotBits readers)))

/-- The input of the hook at the end of an island core in the walk at the lifts: the environment, the frame, the
output. -/
local notation "XT" => E × (WFrame (LiftSt H R.Perms) St × St)

/-- The encoding of the input of the hook at the end of an island core. -/
local notation "XL" => prodBitEncoding eE (prodBitEncoding (wgFrBits (liftStBits R H) eSt) eSt)

/-- The environment of the input. -/
def islEnvProgram : Program XT E XL eE := projectFirst _ _

/-- The fields of the frame from its position on. -/
def islPosRestProgram : Program XT (ℕ × ℕ × ℕ × LiftSt H R.Perms × St) XL
    (prodBitEncoding NB (prodBitEncoding NB (prodBitEncoding NB (prodBitEncoding (liftStBits R H) eSt)))) :=
  (projectSecond NB (prodBitEncoding NB (prodBitEncoding NB (prodBitEncoding NB (prodBitEncoding
    (liftStBits R H) eSt))))).comp ((projectFirst (wgFrBits (liftStBits R H) eSt) eSt).comp (projectSecond _ _))

/-- The position of the frame of the input. -/
def islPosProgram : Program XT ℕ XL NB :=
  (projectFirst NB (prodBitEncoding NB (prodBitEncoding NB (prodBitEncoding (liftStBits R H) eSt)))).comp
    (islPosRestProgram eE eSt)

/-- The fields of the frame after its position. -/
def islRestProgram : Program XT (ℕ × ℕ × LiftSt H R.Perms × St) XL
    (prodBitEncoding NB (prodBitEncoding NB (prodBitEncoding (liftStBits R H) eSt))) :=
  (projectSecond NB (prodBitEncoding NB (prodBitEncoding NB (prodBitEncoding (liftStBits R H) eSt)))).comp
    (islPosRestProgram eE eSt)

/-- The offset of variables of the frame of the input. -/
def islYvProgram : Program XT ℕ XL NB :=
  (projectFirst NB (prodBitEncoding NB (prodBitEncoding (liftStBits R H) eSt))).comp (islRestProgram eE eSt)

/-- The last fields of the frame. -/
def islLastProgram : Program XT (LiftSt H R.Perms × St) XL (prodBitEncoding (liftStBits R H) eSt) :=
  (projectSecond NB (prodBitEncoding (liftStBits R H) eSt)).comp
    ((projectSecond NB (prodBitEncoding NB (prodBitEncoding (liftStBits R H) eSt))).comp (islRestProgram eE eSt))

/-- The offset in the oracle of the frame of the input. -/
def islOffProgram : Program XT ℕ XL NB :=
  (projectFirst NB (prodBitEncoding (liftStBits R H) eSt)).comp
    ((projectSecond NB (prodBitEncoding NB (prodBitEncoding (liftStBits R H) eSt))).comp (islRestProgram eE eSt))

/-- The state at the lifts of the frame of the input. -/
def islStProgram : Program XT (LiftSt H R.Perms) XL (liftStBits R H) :=
  (projectFirst (liftStBits R H) eSt).comp (islLastProgram eE eSt)

/-- The input term of the frame of the input. -/
def islSigProgram : Program XT St XL eSt := (projectSecond (liftStBits R H) eSt).comp (islLastProgram eE eSt)

/-- The right lift of the frame of the input. -/
def islRhoProgram : Program XT H XL (liftBits H) :=
  (projectFirst (liftBits H) (prodBitEncoding (permsBits (R := R)) (liftBits H))).comp (islStProgram eE eSt)

/-- The output term of the input. -/
def islSvProgram : Program XT St XL eSt := (projectSecond (wgFrBits (liftStBits R H) eSt) eSt).comp (projectSecond _ _)

section Fields

variable (env : E) (t p yv off : ℕ) (st : LiftSt H R.Perms) (σ sv : St)

omit [Group H] in
/-- The island environment program reads the environment. -/
@[simp] theorem islEnvProgram_run : (islEnvProgram (R := R) eE eSt).run (env, ((t, p, yv, off, st, σ), sv)) = env := rfl
omit [Group H] in
/-- The island position program reads the position. -/
@[simp] theorem islPosProgram_run : (islPosProgram eE eSt).run (env, ((t, p, yv, off, st, σ), sv)) = p := rfl
omit [Group H] in
/-- The island tuple program returns the tuple component of the frame. -/
@[simp] theorem islYvProgram_run : (islYvProgram eE eSt).run (env, ((t, p, yv, off, st, σ), sv)) = yv := rfl
omit [Group H] in
/-- The island offset program returns the offset component of the frame. -/
@[simp] theorem islOffProgram_run : (islOffProgram eE eSt).run (env, ((t, p, yv, off, st, σ), sv)) = off := rfl
omit [Group H] in
/-- The island state program returns the state component of the frame. -/
@[simp] theorem islStProgram_run : (islStProgram eE eSt).run (env, ((t, p, yv, off, st, σ), sv)) = st := rfl
omit [Group H] in
/-- The island signature program returns the signature component of the frame. -/
@[simp] theorem islSigProgram_run : (islSigProgram eE eSt).run (env, ((t, p, yv, off, st, σ), sv)) = σ := rfl
omit [Group H] in
/-- The island lift program reads the first component of the state. -/
@[simp] theorem islRhoProgram_run : (islRhoProgram eE eSt).run (env, ((t, p, yv, off, st, σ), sv)) = st.1 := rfl
omit [Group H] in
/-- The island stored value program returns the stored values. -/
@[simp] theorem islSvProgram_run : (islSvProgram (R := R) (H := H) eE eSt).run (env, ((t, p, yv, off, st, σ), sv)) = sv := rfl

end Fields

variable (PT : ProbeTables M hsize Λ val) (Rd : ReadTables PT Tab)
  (locHP : Program (LIn Tab Gl d) PT.LEntry (linBits Tab LB Gl d) (plBits PT LB))
  (leafHP : Program (LIn Tab Gl d) (Fin M.blocks → PT.Entry) (linBits Tab LB Gl d) (pcolBits PT LB))
  (stripVP : Program (LIn Tab Gl d) (Fin M.blocks → StripVal PT) (linBits Tab LB Gl d) (svColBits PT LB))
  (locLP stripLP : Program ℕ Bool NB BB) (blkTokProgram : Program (List CToken) Bool (listBitEncoding ctokenBits) BB)
  (CL eL : ℕ)

end Input

/-! ## The runs -/

section Run

open SymPlGH.Record.Direct (CompressedExpansion WordProgram Letter typedCExpr typedProgram wordPermTable)

variable {R₀ : RecordDatum L} {H : Type} [Group H] [Fintype H] {T : LiftedLetters R R₀.letters H}
  {mat : ∀ k, Matrix (WordIdx T.dim (R₀.signature.output k)) (WordIdx T.dim (R₀.signature.input k)) L.K}
  {I : T.CouponImage mat} {readers : Fin R₀.letters → ℕ} {hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a}
  {d : ℕ} {code : R.Perms ↪ Fin d} {Tab : EvenTables M hsize Λ val} {LB : LedgerOps Λ} {Gl : List ℕ}
  {E : Type} {eE : BitEncoding E} {St : Type} {eSt : BitEncoding St}
  {sliceLP : Program (E × ℕ) (List CToken) (prodBitEncoding eE NB) (listBitEncoding ctokenBits)}
  {inPP outPP : Program (E × ℕ) H (prodBitEncoding eE NB) (liftBits H)}
  {tabLP : Program E (List (H × H)) eE (liftTableBits H)}
  {ysLP : Program (E × (ℕ × ℕ)) (List (Fin d)) (prodBitEncoding eE (prodBitEncoding NB NB))
    (listBitEncoding (finBitEncoding d))}
  {baseLP : Program E (TDBase Tab Gl) eE (tdBaseBits Tab LB Gl)}
  {denLP : Program (E × St) (TSel readers) (prodBitEncoding eE eSt) (listBitEncoding (tslotBits readers))}
  {X₀ : CompressedExpansion R₀.signature} {ws : WordProgram} {inProgram outP : CExpr R₀.signature → H}
  {c : CExpr R₀.signature} {y : List (Fin d)} {P' : DecoProgram} (env : E)

variable {mv : R.Perms → H → List (Σ a : Fin R₀.letters, Fin (readers a)) →
    List (Σ a : Fin R₀.letters, Fin (readers a))}
  {AL : LiftSelAlg R₀.letters readers R.Perms H mv} {enc : AL.Sel → St}

end Run

end SymPlGH.Evaluation.Odd.Record.EvenProg
