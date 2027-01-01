module

public import SymPlGH.Even.Direct.Core.CoreFuseProgBasic

/-!
# The payloads of the fusion as programs

Lemmas 14.20, 14.23 and 14.37 (Section 14): every operation on the payloads of the fusion
with the ledgers of their scales is a program on the context of the fusion and its arguments, for fixed tables: the
factor after a crossing (`crossFLP`), the ledger of a transport (`tauLP`), the identities and vacua of the factors
(`idOptLP`, `vexprLP`, `vacAddrsLP`), the bent transports (`tauOptLP`, `pairTransLP`), the rotation of a node
(`rotPayLP`), the joins and the prepending of a factor at either shore (`vjoinFLP`, `vjoinLLP`, `vjoinELP`, `vstepTP`,
`vstepFP`), whose fold is the normalization of the four factors of two nodes (`vnorm_eq_foldr`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct.CoreProg

open SymPlGH SymPlGH.NativeOwner SymPlGH.UnitEquation SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record SymPlGH.Record.Direct
open SymPlGH.Record.Direct.CompileProg (NB BB ifProgram ifProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run appP appP_run singleProgram singleProgram_run optCaseE
  optCaseE_run optMapProgram optMapProgram_run notP notP_run)

variable (tab : FuseTables) {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {k : ℕ} (lt : ScaleLedgers G k)

/-- The encoding of a ledger. -/
local notation "LB" => scalarLedgerBits G k

section Factors

variable {I : Type} {eI : BitEncoding I} (c : Program I FCtx eI fCtxBits)

/-- **The factor after its current crosses the word of the entry of `x`** (`crossFL`). -/
def crossFLP (x : Program I ℕ eI NB) (o : Program I (Option ℕ) eI optNB) : Program I (Option ℕ) eI optNB :=
  ifProgram (emptyAtProgram c x) o (optMapProgram o (Program.identity eI)
    (vacOfProgram tab (trProgram (inProgram c) tab (entryOfProgram (inProgram c) (inProgram x)) (vacLetterProgram tab (entProgram NB)))) 0 0)

/-- Running the program `crossFLP tab c x o` on `i` returns `crossFL tab (c.run i) (x.run i) (o.run
i)`. -/
@[simp] theorem crossFLP_run (x : Program I ℕ eI NB) (o : Program I (Option ℕ) eI optNB) (i : I) :
    (crossFLP tab c x o).run i = crossFL tab (c.run i) (x.run i) (o.run i) := by
  simp only [crossFLP, ifProgram_run, emptyAtProgram_run, optMapProgram_run, Program.identity_run, vacOfProgram_run, trProgram_run,
    entryOfProgram_run, inProgram_run, vacLetterProgram_run, entProgram_run]
  rfl

/-- **The ledger of the scale of the transport of a factor** across the word of the entry of `x` (`tauL`). -/
def tauLP (x : Program I ℕ eI NB) (o : Program I (Option ℕ) eI optNB) : Program I (ScalarLedger G k) eI LB :=
  optCaseE o
    (ifProgram (emptyAtProgram (inProgram c) (inProgram x)) (constant _ LB 1)
      (ledInvProgram (ledMulProgram (strandOfProgram lt (vacShoreProgram tab (entProgram NB)) (vacLetterProgram tab (entProgram NB)))
        (ledInvProgram (strandOfProgram lt (vacShoreProgram tab (entProgram NB))
          (trProgram (inProgram c) tab (entryOfProgram (inProgram c) (inProgram x)) (vacLetterProgram tab (entProgram NB))))))))
    (constant eI LB 1)

/-- Running the program `tauLP tab lt c x o` on `i` returns `tauL tab lt (c.run i) (x.run i) (o.run
i)`. -/
@[simp] theorem tauLP_run (x : Program I ℕ eI NB) (o : Program I (Option ℕ) eI optNB) (i : I) :
    (tauLP tab lt c x o).run i = tauL tab lt (c.run i) (x.run i) (o.run i) := by
  rw [tauLP, optCaseE_run]
  cases o.run i with
  | none => simp [tauL]
  | some ω => simp [tauL]

/-- **The identity of the word of a factor** (`idOptL`). -/
def idOptLP (o : Program I (Option ℕ) eI optNB) : Program I Expr eI exprBits :=
  optCaseE o (exprIdProgram (letterAddrProgram (inProgram c) tab.vacLetters (vacLetterProgram tab (entProgram NB)) (constant _ BB true)))
    (exprIdProgram (ctxLenProgram c))

/-- Running the program `idOptLP tab c o` on `i` returns `idOptL tab (c.run i) (o.run i)`. -/
@[simp] theorem idOptLP_run (o : Program I (Option ℕ) eI optNB) (i : I) :
    (idOptLP tab c o).run i = idOptL tab (c.run i) (o.run i) := by
  rw [idOptLP, optCaseE_run]
  cases o.run i with
  | none => rfl
  | some ω => simp [idOptL, addrsL]

/-- **The vacuum of a factor as a recipe** (`vexprL`). -/
def vexprLP (o : Program I (Option ℕ) eI optNB) : Program I Expr eI exprBits :=
  optCaseE o (exprCouponProgram (entProgram NB) (inProgram (ctxLenProgram c))
      (letterAddrProgram (inProgram c) tab.vacLetters (vacLetterProgram tab (entProgram NB)) (constant _ BB true)))
    (exprIdProgram (ctxLenProgram c))

/-- Running the program `vexprLP tab c o` on `i` returns `vexprL tab (c.run i) (o.run i)`. -/
@[simp] theorem vexprLP_run (o : Program I (Option ℕ) eI optNB) (i : I) :
    (vexprLP tab c o).run i = vexprL tab (c.run i) (o.run i) := by
  rw [vexprLP, optCaseE_run]
  cases o.run i with
  | none => rfl
  | some ω => simp [vexprL, addrsL]; rfl

/-- **The addresses of the word of a factor** (`vacAddrsL`). -/
def vacAddrsLP (o : Program I (Option ℕ) eI optNB) : Program I (List ℕ) eI nsB :=
  optCaseE o (singleProgram (letterAddrProgram (inProgram c) tab.vacLetters (vacLetterProgram tab (entProgram NB)) (constant _ BB true)))
    (constant eI nsB [])

/-- Running the program `vacAddrsLP tab c o` on `i` returns `vacAddrsL tab (c.run i) (o.run i)`. -/
@[simp] theorem vacAddrsLP_run (o : Program I (Option ℕ) eI optNB) (i : I) :
    (vacAddrsLP tab c o).run i = vacAddrsL tab (c.run i) (o.run i) := by
  rw [vacAddrsLP, optCaseE_run]
  cases o.run i with
  | none => rfl
  | some ω => simp [vacAddrsL, addrsL]

/-- **The transport of a factor across the word at `x`**, its current legs bent (`tauOptL`). -/
def tauOptLP (x : Program I ℕ eI NB) (o : Program I (Option ℕ) eI optNB) : Program I Expr eI exprBits :=
  let L : Program (ℕ × I) ℕ (prodBitEncoding NB eI) NB := vacLetterProgram tab (entProgram NB)
  let L' : Program (ℕ × I) ℕ (prodBitEncoding NB eI) NB := trProgram (inProgram c) tab (entryOfProgram (inProgram c) (inProgram x)) L
  optCaseE o (ifProgram (emptyAtProgram (inProgram c) (inProgram x)) (exprIdProgram (letterAddrProgram (inProgram c) tab.vacLetters L (constant _ BB true)))
      (tauELP tab (inProgram (ctxLenProgram c)) (inProgram x) (transCutProgram (inProgram c) (inProgram x) L) (transWordProgram (inProgram c) (inProgram x) L)
        (letterAddrProgram (inProgram c) tab.vacLetters L (constant _ BB false))
        (letterAddrProgram (inProgram c) tab.vacLetters L (constant _ BB true))
        (letterAddrProgram (inProgram c) tab.vacLetters L' (constant _ BB false))
        (letterAddrProgram (inProgram c) tab.vacLetters L' (constant _ BB true))))
    (exprIdProgram x)

/-- Running the program `tauOptLP tab c x o` on `i` returns `tauOptL tab (c.run i) (x.run i) (o.run
i)`. -/
@[simp] theorem tauOptLP_run (x : Program I ℕ eI NB) (o : Program I (Option ℕ) eI optNB) (i : I) :
    (tauOptLP tab c x o).run i = tauOptL tab (c.run i) (x.run i) (o.run i) := by
  rw [tauOptLP]
  first | rw [optCaseE_run] | (dsimp only; rw [optCaseE_run])
  cases o.run i with
  | none => rfl
  | some ω =>
    simp only [ifProgram_run, emptyAtProgram_run, exprIdProgram_run, tauELP_run, inProgram_run, ctxLenProgram_run,
      transCutProgram_run (vl := tab.vacLetters), transWordProgram_run (vl := tab.vacLetters),
      letterAddrProgram_run, constant_run, vacLetterProgram_run, entProgram_run, trProgram_run, entryOfProgram_run]
    rfl

/-- **The transport of the two factors across the word at `x`** (`pairTransL`). -/
def pairTransLP (x : Program I ℕ eI NB) (fb fa : Program I (Option ℕ) eI optNB) : Program I Expr eI exprBits :=
  exprCompProgram (exprTensorProgram (idOptLP tab c (crossFLP tab c x fb)) (tauOptLP tab c x fa))
    (exprTensorProgram (tauOptLP tab c x fb) (idOptLP tab c fa))

/-- Running the program `pairTransLP tab c x fb fa` on `i` returns `pairTransL tab (c.run i) (x.run
i) (fb.run i) (fa.run i)`. -/
@[simp] theorem pairTransLP_run (x : Program I ℕ eI NB) (fb fa : Program I (Option ℕ) eI optNB) (i : I) :
    (pairTransLP tab c x fb fa).run i = pairTransL tab (c.run i) (x.run i) (fb.run i) (fa.run i) := by
  simp [pairTransLP, pairTransL]

end Factors

/-! ## The rotation of a node -/

section Rot

/-- The input of a rotation: the context, the rotated port, the rest of the row and the payload. -/
abbrev RotIn (G : Type) [CommGroup G] (k : ℕ) := FCtx × ((ℕ × Bool) × (List (ℕ × Bool) × PayL G k))

/-- The encoding of the input of a rotation. -/
abbrev rotInB (G : Type) [CommGroup G] [Fintype (CommGroup.torsion G)] (k : ℕ) : BitEncoding (RotIn G k) :=
  prodBitEncoding fCtxBits (prodBitEncoding PortB (prodBitEncoding (listBitEncoding PortB) (payLB G k)))

/-- The input of a rotation with the address of the word of the other end of the rotated port. -/
abbrev rotXB (G : Type) [CommGroup G] [Fintype (CommGroup.torsion G)] (k : ℕ) : BitEncoding (ℕ × RotIn G k) :=
  prodBitEncoding NB (rotInB G k)

section Fields

variable (G) (k)

/-- The context of a rotation. -/
def rotCtxProgram : Program (ℕ × RotIn G k) FCtx (rotXB G k) fCtxBits := (projectFirst _ _).comp (projectSecond NB _)

/-- The address of the other end. -/
def rotXP : Program (ℕ × RotIn G k) ℕ (rotXB G k) NB := projectFirst NB _

/-- The rotated port. -/
def rotPortProgram : Program (ℕ × RotIn G k) (ℕ × Bool) (rotXB G k) PortB :=
  (projectFirst _ _).comp ((projectSecond _ _).comp (projectSecond NB _))

/-- The rest of the row. -/
def rotRestProgram : Program (ℕ × RotIn G k) (List (ℕ × Bool)) (rotXB G k) (listBitEncoding PortB) :=
  (projectFirst _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp (projectSecond NB _)))

/-- The payload. -/
def rotPayProgram : Program (ℕ × RotIn G k) (PayL G k) (rotXB G k) (payLB G k) :=
  (projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp (projectSecond NB _)))

/-- Running the program `rotCtxProgram G k` on `y` returns `y.2.1`. -/
@[simp] theorem rotCtxProgram_run (y : ℕ × RotIn G k) : (rotCtxProgram G k).run y = y.2.1 := rfl
/-- Running the program `rotXP G k` on `y` returns `y.1`. -/
@[simp] theorem rotXP_run (y : ℕ × RotIn G k) : (rotXP G k).run y = y.1 := rfl
/-- Running the program `rotPortProgram G k` on `y` returns `y.2.2.1`. -/
@[simp] theorem rotPortProgram_run (y : ℕ × RotIn G k) : (rotPortProgram G k).run y = y.2.2.1 := rfl
/-- Running the program `rotRestProgram G k` on `y` returns `y.2.2.2.1`. -/
@[simp] theorem rotRestProgram_run (y : ℕ × RotIn G k) : (rotRestProgram G k).run y = y.2.2.2.1 := rfl
/-- Running the program `rotPayProgram G k` on `y` returns `y.2.2.2.2`. -/
@[simp] theorem rotPayProgram_run (y : ℕ × RotIn G k) : (rotPayProgram G k).run y = y.2.2.2.2 := rfl

end Fields

section PayFields

variable {I : Type} {eI : BitEncoding I} (q : Program I (PayL G k) eI (payLB G k))

/-- The map of a payload. -/
def payMapProgram : Program I Expr eI exprBits := (projectFirst _ _).comp q

/-- The first factor of a payload. -/
def payFbProgram : Program I (Option ℕ) eI optNB := (projectFirst _ _).comp ((projectSecond _ _).comp q)

/-- The second factor of a payload. -/
def payFaProgram : Program I (Option ℕ) eI optNB :=
  (projectFirst _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp q))

/-- The ledger of a payload. -/
def payLedProgram : Program I (ScalarLedger G k) eI LB :=
  (projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp q))

/-- Running the program `payMapProgram q` on `i` returns `(q.run i).1`. -/
@[simp] theorem payMapProgram_run (i : I) : (payMapProgram q).run i = (q.run i).1 := rfl
/-- Running the program `payFbProgram q` on `i` returns `(q.run i).2.1`. -/
@[simp] theorem payFbProgram_run (i : I) : (payFbProgram q).run i = (q.run i).2.1 := rfl
/-- Running the program `payFaProgram q` on `i` returns `(q.run i).2.2.1`. -/
@[simp] theorem payFaProgram_run (i : I) : (payFaProgram q).run i = (q.run i).2.2.1 := rfl
/-- Running the program `payLedProgram q` on `i` returns `(q.run i).2.2.2`. -/
@[simp] theorem payLedProgram_run (i : I) : (payLedProgram q).run i = (q.run i).2.2.2 := rfl

/-- A payload from its four parts. -/
def mkPayProgram (m : Program I Expr eI exprBits) (fb fa : Program I (Option ℕ) eI optNB)
    (l : Program I (ScalarLedger G k) eI LB) : Program I (PayL G k) eI (payLB G k) :=
  m.fanout (fb.fanout (fa.fanout l))

/-- Running the program `mkPayProgram m fb fa l` on `i` returns `(m.run i, fb.run i, fa.run i, l.run i)`. -/
@[simp] theorem mkPayProgram_run (m : Program I Expr eI exprBits) (fb fa : Program I (Option ℕ) eI optNB)
    (l : Program I (ScalarLedger G k) eI LB) (i : I) :
    (mkPayProgram m fb fa l).run i = (m.run i, fb.run i, fa.run i, l.run i) := rfl

end PayFields

/-- The rotation with the address of the other end given. -/
def rotPayCoreProgram : Program (ℕ × RotIn G k) (PayL G k) (rotXB G k) (payLB G k) :=
  let c := rotCtxProgram G k
  let x := rotXP G k
  let q := rotPayProgram G k
  mkPayProgram
    (rotPastEP (ctxLenProgram c) (paProgram c (rotPortProgram G k)) x
      (appP (vacAddrsLP tab c (crossFLP tab c x (payFbProgram q))) (vacAddrsLP tab c (crossFLP tab c x (payFaProgram q))))
      (mapWithProgram (rotRestProgram G k) (paProgram (inProgram c) (entProgram PortB))) (pairTransLP tab c x (payFbProgram q) (payFaProgram q)) (payMapProgram q))
    (crossFLP tab c x (payFbProgram q)) (crossFLP tab c x (payFaProgram q))
    (ledMulProgram (payLedProgram q) (ledInvProgram (ledMulProgram (tauLP tab lt c x (payFbProgram q)) (tauLP tab lt c x (payFaProgram q)))))

/-- **The rotation of the first port of a node to the end**, with the ledger of its scale (`rotPayL`). -/
def rotPayLP : Program (RotIn G k) (PayL G k) (rotInB G k) (payLB G k) :=
  (rotPayCoreProgram tab lt).comp ((paProgram (projectFirst _ _)
    ((portFstProgram ((projectFirst _ _).comp (projectSecond _ _))).fanout
      (notP (portSndProgram ((projectFirst _ _).comp (projectSecond _ _)))))).fanout (Program.identity _))

/-- Running the program `rotPayLP tab lt` on `x` returns `rotPayL tab lt x.1 x.2.1 x.2.2.1 x.2.2.2`. -/
theorem rotPayLP_run (x : RotIn G k) :
    (rotPayLP tab lt).run x = rotPayL tab lt x.1 x.2.1 x.2.2.1 x.2.2.2 := by
  obtain ⟨c, p, rest, q⟩ := x
  simp only [rotPayLP, rotPayCoreProgram, Program.comp_run, Program.fanout_run, Program.identity_run, mkPayProgram_run,
    rotPastEP_run, ctxLenProgram_run, paProgram_run, rotCtxProgram_run, rotXP_run, rotPortProgram_run, rotRestProgram_run, rotPayProgram_run,
    appP_run, vacAddrsLP_run, crossFLP_run, payFbProgram_run, payFaProgram_run, payMapProgram_run, payLedProgram_run, mapWithProgram_run,
    inProgram_run, entProgram_run, pairTransLP_run, ledMulProgram_run, ledInvProgram_run, tauLP_run, portFstProgram_run, portSndProgram_run, notP_run]
  rfl

end Rot

/-! ## The joins and the prepending of a factor -/

section Join

variable {I : Type} {eI : BitEncoding I} (c : Program I FCtx eI fCtxBits)

/-- **The factor after a vacuum joins a factor of its shore** (`vjoinFL`). -/
def vjoinFLP (ω : Program I ℕ eI NB) (o : Program I (Option ℕ) eI optNB) : Program I (Option ℕ) eI optNB :=
  optCaseE o ((optionSome NB).comp (vacOfProgram tab (prodLP tab (vacLetterProgram tab (entProgram NB))
      (vacLetterProgram tab (inProgram ω))))) ((optionSome NB).comp ω)

/-- Running the program `vjoinFLP tab ω o` on `i` returns `vjoinFL tab (ω.run i) (o.run i)`. -/
@[simp] theorem vjoinFLP_run (ω : Program I ℕ eI NB) (o : Program I (Option ℕ) eI optNB) (i : I) :
    (vjoinFLP tab ω o).run i = vjoinFL tab (ω.run i) (o.run i) := by
  rw [vjoinFLP, optCaseE_run]
  cases o.run i with
  | none => simp [vjoinFL, optionSome_run]
  | some ω₂ => simp [vjoinFL, optionSome_run]

/-- **The ledger of the scale of a join** (`vjoinLL`). -/
def vjoinLLP (ω : Program I ℕ eI NB) (o : Program I (Option ℕ) eI optNB) : Program I (ScalarLedger G k) eI LB :=
  optCaseE o (adjointOfProgram lt (vacLetterProgram tab (entProgram NB)) (vacLetterProgram tab (inProgram ω))) (constant eI LB 1)

/-- Running the program `vjoinLLP tab lt ω o` on `i` returns `vjoinLL tab lt (ω.run i) (o.run i)`. -/
@[simp] theorem vjoinLLP_run (ω : Program I ℕ eI NB) (o : Program I (Option ℕ) eI optNB) (i : I) :
    (vjoinLLP tab lt ω o).run i = vjoinLL tab lt (ω.run i) (o.run i) := by
  rw [vjoinLLP, optCaseE_run]
  cases o.run i with
  | none => simp [vjoinLL]
  | some ω₂ => simp [vjoinLL]

/-- **The splitting of a joined factor** (`vjoinEL`). -/
def vjoinELP (ω : Program I ℕ eI NB) (o : Program I (Option ℕ) eI optNB) : Program I Expr eI exprBits :=
  let L₂ : Program (ℕ × I) ℕ (prodBitEncoding NB eI) NB := vacLetterProgram tab (entProgram NB)
  let L : Program (ℕ × I) ℕ (prodBitEncoding NB eI) NB := vacLetterProgram tab (inProgram ω)
  let P : Program (ℕ × I) ℕ (prodBitEncoding NB eI) NB := prodLP tab L₂ L
  optCaseE o (currentSplitEP (inProgram (ctxLenProgram c)) (letterAddrProgram (inProgram c) tab.vacLetters P (constant _ BB true))
      (letterAddrProgram (inProgram c) tab.vacLetters P (constant _ BB false)) (prodWordP (inProgram c) L L₂)
      (letterAddrProgram (inProgram c) tab.vacLetters L (constant _ BB true))
      (letterAddrProgram (inProgram c) tab.vacLetters L₂ (constant _ BB true)) (prodAP tab L₂ L))
    (idOptLP tab c ((optionSome NB).comp ω))

/-- Running the program `vjoinELP tab c ω o` on `i` returns `vjoinEL tab (c.run i) (ω.run i) (o.run
i)`. -/
@[simp] theorem vjoinELP_run (ω : Program I ℕ eI NB) (o : Program I (Option ℕ) eI optNB) (i : I) :
    (vjoinELP tab c ω o).run i = vjoinEL tab (c.run i) (ω.run i) (o.run i) := by
  rw [vjoinELP]
  first | rw [optCaseE_run] | (dsimp only; rw [optCaseE_run])
  cases o.run i with
  | none => simp [vjoinEL, optionSome_run]
  | some ω₂ =>
    simp only [currentSplitEP_run, inProgram_run, ctxLenProgram_run, letterAddrProgram_run, constant_run, prodLP_run, vacLetterProgram_run,
      entProgram_run, prodWordP_run (vl := tab.vacLetters), prodAP_run]
    rfl

/-- The address of the flagged one-letter word of the current of a vacuum (`flagAddrL`). -/
def flagAddrLP (ω : Program I ℕ eI NB) : Program I ℕ eI NB :=
  letterAddrProgram c tab.vacLetters (vacLetterProgram tab ω) (constant _ BB true)

/-- Running the program `flagAddrLP tab c ω` on `i` returns `flagAddrL tab (c.run i) (ω.run i)`. -/
@[simp] theorem flagAddrLP_run (ω : Program I ℕ eI NB) (i : I) :
    (flagAddrLP tab c ω).run i = flagAddrL tab (c.run i) (ω.run i) := by
  simp [flagAddrLP, flagAddrL, addrsL]

end Join

/-! ## The normalization of the four factors of two nodes -/

section Norm

/-- The state of the normalization: the two factors, the map and the ledger of the scale. -/
abbrev NormSt (G : Type) [CommGroup G] (k : ℕ) := (Option ℕ × Option ℕ) × (Expr × ScalarLedger G k)

/-- The encoding of the state of the normalization. -/
abbrev normStB (G : Type) [CommGroup G] [Fintype (CommGroup.torsion G)] (k : ℕ) : BitEncoding (NormSt G k) :=
  prodBitEncoding (prodBitEncoding optNB optNB) (prodBitEncoding exprBits (scalarLedgerBits G k))

/-- The input of one step of the normalization: the context, the prepended factor and the state. -/
abbrev NormIn (G : Type) [CommGroup G] (k : ℕ) := FCtx × (Option ℕ × NormSt G k)

/-- The encoding of the input of one step of the normalization. -/
abbrev NormInB (G : Type) [CommGroup G] [Fintype (CommGroup.torsion G)] (k : ℕ) : BitEncoding (NormIn G k) :=
  prodBitEncoding fCtxBits (prodBitEncoding optNB (normStB G k))

/-- **One step of the normalization**: the factor prepended, at the shore `s`, to the two factors of the state. -/
def vstep (c : FCtx) (s : Bool) (o : Option ℕ) (st : NormSt G k) : NormSt G k :=
  (vprependFL tab c o s st.1.1 st.1.2,
    (.comp (vprependEL tab c o s st.1.1 st.1.2) (.tensor (idOptL tab c o) st.2.1),
      vprependLL tab lt c o s st.1.1 st.1.2 * st.2.2))

/-- The start of the normalization. -/
def vstart (c : FCtx) : NormSt G k := ((none, none), (.identity c.1, 1))

omit [Fintype (CommGroup.torsion G)] in
/-- Folding the vacuum step from the right computes the three parts of the vacuum normal form. -/
theorem vnorm_eq_foldr (c : FCtx) : ∀ fs : List (Option ℕ × Bool),
    fs.foldr (fun f st => vstep tab lt c f.2 f.1 st) (vstart c) =
      (vnormFL tab c fs, (vnormEL tab c fs, vnormLL tab lt c fs))
  | [] => rfl
  | (o, s) :: fs => by
    rw [List.foldr_cons, vnorm_eq_foldr c fs]
    rfl

section Step

variable (G) (k)

/-- The context of a step of the normalization. -/
def nCtxProgram : Program (NormIn G k) FCtx (NormInB G k) fCtxBits := projectFirst _ _

/-- The prepended factor. -/
def nFacProgram : Program (NormIn G k) (Option ℕ) (NormInB G k) optNB := (projectFirst _ _).comp (projectSecond _ _)

/-- The first factor of the state. -/
def nFbProgram : Program (NormIn G k) (Option ℕ) (NormInB G k) optNB :=
  (projectFirst _ _).comp ((projectFirst _ _).comp ((projectSecond _ _).comp (projectSecond _ _)))

/-- The second factor of the state. -/
def nFaProgram : Program (NormIn G k) (Option ℕ) (NormInB G k) optNB :=
  (projectSecond _ _).comp ((projectFirst _ _).comp ((projectSecond _ _).comp (projectSecond _ _)))

/-- The map of the state. -/
def nMapProgram : Program (NormIn G k) Expr (NormInB G k) exprBits :=
  (projectFirst _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp (projectSecond _ _)))

/-- The ledger of the state. -/
def nLedProgram : Program (NormIn G k) (ScalarLedger G k) (NormInB G k) LB :=
  (projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp (projectSecond _ _)))

/-- Running the program `nCtxProgram G k` on `y` returns `y.1`. -/
@[simp] theorem nCtxProgram_run (y : NormIn G k) : (nCtxProgram G k).run y = y.1 := rfl
/-- Running the program `nFacProgram G k` on `y` returns `y.2.1`. -/
@[simp] theorem nFacProgram_run (y : NormIn G k) : (nFacProgram G k).run y = y.2.1 := rfl
/-- Running the program `nFbProgram G k` on `y` returns `y.2.2.1.1`. -/
@[simp] theorem nFbProgram_run (y : NormIn G k) : (nFbProgram G k).run y = y.2.2.1.1 := rfl
/-- Running the program `nFaProgram G k` on `y` returns `y.2.2.1.2`. -/
@[simp] theorem nFaProgram_run (y : NormIn G k) : (nFaProgram G k).run y = y.2.2.1.2 := rfl
/-- Running the program `nMapProgram G k` on `y` returns `y.2.2.2.1`. -/
@[simp] theorem nMapProgram_run (y : NormIn G k) : (nMapProgram G k).run y = y.2.2.2.1 := rfl
/-- Running the program `nLedProgram G k` on `y` returns `y.2.2.2.2`. -/
@[simp] theorem nLedProgram_run (y : NormIn G k) : (nLedProgram G k).run y = y.2.2.2.2 := rfl

end Step

/-- **One step of the normalization at the first shore** (the factor joins the first factor). -/
def vstepTP : Program (NormIn G k) (NormSt G k) (NormInB G k) (normStB G k) :=
  let c := nCtxProgram G k
  let fb := nFbProgram G k
  let fa := nFaProgram G k
  let o := nFacProgram G k
  let F : Program (NormIn G k) (Option ℕ × Option ℕ) (NormInB G k) (prodBitEncoding optNB optNB) :=
    optCaseE o ((vjoinFLP tab (entProgram NB) (inProgram fb)).fanout (inProgram fa)) (fb.fanout fa)
  let E : Program (NormIn G k) Expr (NormInB G k) exprBits :=
    optCaseE o (exprTensorProgram (vjoinELP tab (inProgram c) (entProgram NB) (inProgram fb)) (idOptLP tab (inProgram c) (inProgram fa)))
      (exprTensorProgram (idOptLP tab c fb) (idOptLP tab c fa))
  let L : Program (NormIn G k) (ScalarLedger G k) (NormInB G k) LB :=
    optCaseE o (vjoinLLP tab lt (entProgram NB) (inProgram fb)) (constant _ LB 1)
  F.fanout ((exprCompProgram E (exprTensorProgram (idOptLP tab c o) (nMapProgram G k))).fanout (ledMulProgram L (nLedProgram G k)))

/-- **One step of the normalization at the second shore** (the factor crosses the first factor and joins the
second). -/
def vstepFP : Program (NormIn G k) (NormSt G k) (NormInB G k) (normStB G k) :=
  let c := nCtxProgram G k
  let fb := nFbProgram G k
  let fa := nFaProgram G k
  let o := nFacProgram G k
  let x : Program (ℕ × NormIn G k) ℕ (prodBitEncoding NB (NormInB G k)) NB := flagAddrLP tab (inProgram c) (entProgram NB)
  let F : Program (NormIn G k) (Option ℕ × Option ℕ) (NormInB G k) (prodBitEncoding optNB optNB) :=
    optCaseE o ((crossFLP tab (inProgram c) x (inProgram fb)).fanout (vjoinFLP tab (entProgram NB) (inProgram fa))) (fb.fanout fa)
  let E : Program (NormIn G k) Expr (NormInB G k) exprBits :=
    optCaseE o (exprCompProgram (exprTensorProgram (idOptLP tab (inProgram c) (crossFLP tab (inProgram c) x (inProgram fb)))
        (vjoinELP tab (inProgram c) (entProgram NB) (inProgram fa)))
        (exprTensorProgram (tauOptLP tab (inProgram c) x (inProgram fb)) (idOptLP tab (inProgram c) (inProgram fa))))
      (exprTensorProgram (idOptLP tab c fb) (idOptLP tab c fa))
  let L : Program (NormIn G k) (ScalarLedger G k) (NormInB G k) LB :=
    optCaseE o (ledMulProgram (tauLP tab lt (inProgram c) x (inProgram fb)) (vjoinLLP tab lt (entProgram NB) (inProgram fa))) (constant _ LB 1)
  F.fanout ((exprCompProgram E (exprTensorProgram (idOptLP tab c o) (nMapProgram G k))).fanout (ledMulProgram L (nLedProgram G k)))

/-- Running the program `vstepTP tab lt` on `y` returns `vstep tab lt y.1 true y.2.1 y.2.2`. -/
theorem vstepTP_run (y : NormIn G k) : (vstepTP tab lt).run y = vstep tab lt y.1 true y.2.1 y.2.2 := by
  obtain ⟨c, o, ⟨fb, fa⟩, m, l⟩ := y
  simp only [vstepTP, Program.fanout_run, exprCompProgram_run, exprTensorProgram_run, idOptLP_run, nCtxProgram_run, nFacProgram_run,
    nMapProgram_run, ledMulProgram_run, nLedProgram_run, nFbProgram_run, nFaProgram_run, optCaseE_run, constant_run]
  cases o with
  | none => simp [vstep, vprependFL, vprependEL, vprependLL]
  | some ω =>
    simp only [Program.fanout_run, vjoinFLP_run, entProgram_run, inProgram_run, nFbProgram_run, nFaProgram_run, exprTensorProgram_run,
      vjoinELP_run, idOptLP_run, nCtxProgram_run, vjoinLLP_run]
    rfl

/-- Running the program `vstepFP tab lt` on `y` returns `vstep tab lt y.1 false y.2.1 y.2.2`. -/
theorem vstepFP_run (y : NormIn G k) : (vstepFP tab lt).run y = vstep tab lt y.1 false y.2.1 y.2.2 := by
  obtain ⟨c, o, ⟨fb, fa⟩, m, l⟩ := y
  simp only [vstepFP, Program.fanout_run, exprCompProgram_run, exprTensorProgram_run, idOptLP_run, nCtxProgram_run, nFacProgram_run,
    nMapProgram_run, ledMulProgram_run, nLedProgram_run, nFbProgram_run, nFaProgram_run, optCaseE_run, constant_run]
  cases o with
  | none => simp [vstep, vprependFL, vprependEL, vprependLL]
  | some ω =>
    simp only [Program.fanout_run, vjoinFLP_run, entProgram_run, inProgram_run, nFbProgram_run, nFaProgram_run, exprTensorProgram_run,
      exprCompProgram_run, vjoinELP_run, idOptLP_run, nCtxProgram_run, vjoinLLP_run, crossFLP_run, flagAddrLP_run,
      tauOptLP_run, ledMulProgram_run, tauLP_run]
    rfl

end Norm

end SymPlGH.Record.Direct.CoreProg
