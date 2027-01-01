module

public import SymPlGH.Evaluation.Odd.Record.Core.CoreValueCoder
public import SymPlGH.Evaluation.Odd.Record.Core.CoreValues
public import SymPlGH.Evaluation.Odd.Record.Core.CoreSupportClosed
public import SymPlGH.Evaluation.Odd.Record.Even.EvenWalkStepProgramL
public import SymPlGH.Evaluation.Odd.Record.Even.EvenWalkLiftOps
public import SymPlGH.Evaluation.Odd.Record.Even.EvenProbeOps

/-!
# The programs of the labels of the readings of the island cores

Lemma 14.36 (the readings at the local legs are positions and lists; the
direction fibres, the fibres of the label of the representative computed at a complete assignment by Lemma 14.37),
Lemma 14.37 (the tables of the local maps and of the leaves read the turn tuples of the oracle, at the lifts), with the
quotient lemma of Lemma 12.4 (a label read at a complete assignment).

The label of a reading of an island core at a point is the code of its value in the values of its shape
(`coreCoderP`). The value is read off the input of the hook of the core at the point (`islInP`: an environment, the
frame of the root of the core at the lifts and its output term), at the token of the reading among the tokens of the
environment (`relTok`), by programs of the data of the visit frame there: its codes (`ysP`), its turn tuple (`tnP`),
its label (`twP`), the letters of its selected word (`svLP`) and the letters of the input selected word of the core
(`inLP`):

* the input letter of the core: the first letter of the input selected word (`inValueProgram`);
* the closure and a local composite: the turn tuple, with the code of the label at a local composite (`clValueProgram`,
  `locValueProgram`);
* a leaf: its codes, its turn tuple, the code of its label and its output selected word (`leafValueProgram`);
* the label of the directions of a word subdivision at a column: the representative of the entry of the probe
  evaluator at the lifts at the column, the top label and the label (`dirP`), coded (`coreDirQ`).

`coreKq` reads the label of a reading by the kind of its shape (`coreKindOf`). The run lemmas give the codes of the
values of the readings of the nested fold where the programs read the data of the visit (`coreKq_in_value`,
`coreKq_cl_value`, `coreKq_loc_value`, `coreKq_leaf_value`, `coreDirQ_value`: `coreInValue`, `coreClosureValue`,
`coreLocalValue`, `coreLeafValue` and `dirLabel`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (CExpr CToken ctokenBits finTypeBits)
open SymPlGH.Record.Direct.CompileProg (NB BB)
open EvenProg

/-- **The token of a reading among the tokens of its core**: the core rooted at the token `tc` holds the tokens
`toks` of the environment of its hook, the last of them at `tc`. -/
def relTok (toks : List CToken) (tc t : ℕ) : ℕ := t + (toks.length - 1) - tc

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}

/-- **The code of a label as a number.** -/
def twistCodeP {d : ℕ} (code : R.Perms ↪ Fin d) : Program R.Perms ℕ permsBits NB :=
  ofFiniteDomain permsBits NB fun h => (code h : ℕ)

/-- The twist code program computes the code of a twist. -/
@[simp] theorem twistCodeP_run {d : ℕ} (code : R.Perms ↪ Fin d) (h : R.Perms) :
    (twistCodeP code).run h = (code h : ℕ) := by
  simp [twistCodeP]

/-- The input of a block at a token: the island input and the token. -/
abbrev VisitIn (R : RecordDatum L) (E St H : Type) : Type := (E × (WFrame (LiftSt H R.Perms) St × St)) × ℕ

/-- A query of a descriptor: the context, the descriptor and the point. -/
abbrev KQuery (Context X : Type) (q : ℕ) : Type := (Context × (ℕ × ℕ × X)) × List (Fin q)

/-- The bits of an input of a block at a token: the island input and the token. -/
abbrev vilBits {E St : Type} (eE : BitEncoding E) (eSt : BitEncoding St) (H : Type) [Fintype H] :
    BitEncoding (VisitIn R E St H) :=
  prodBitEncoding (prodBitEncoding eE (prodBitEncoding (wgFrBits (liftStBits R H) eSt) eSt)) NB

/-- The bits of a word of lifted letters. -/
abbrev lettersBits {n : ℕ} (readers : Fin n → ℕ) : BitEncoding (List (Σ a : Fin n, Fin (readers a))) :=
  listBitEncoding (finiteTypeBitEncoding (Σ a : Fin n, Fin (readers a)))

/-- **The kind of a shape**: the input letter `0`, the closure `1`, a local composite `2`, a leaf `3`. -/
def coreKindOf {Kmax Omax : ℕ} : CoreShape Kmax Omax → Fin 4
  | .inLetter => 0
  | .closure _ => 1
  | .local _ => 2
  | .leaf _ _ => 3

/-! ## The input of the hook of the core of a descriptor -/

section Island

variable {H : Type} [Fintype H] {E St : Type} (eE : BitEncoding E) (eSt : BitEncoding St) {Context : Type}
  (bits : BitEncoding Context) (q : ℕ)
  (islInP : Program ((Context × List (Fin q)) × ℕ) (E × (WFrame (LiftSt H R.Perms) St × St))
    (prodBitEncoding (prodBitEncoding bits (listBitEncoding (finBitEncoding q))) NB)
    (prodBitEncoding eE (prodBitEncoding (wgFrBits (liftStBits R H) eSt) eSt)))
  (toksP : Program E (List CToken) eE (listBitEncoding ctokenBits)) {X : Type} (eX : BitEncoding X)

/-- The encoding of a query of a descriptor: the context, the descriptor and the point. -/
abbrev kQueryBits : BitEncoding ((Context × (ℕ × ℕ × X)) × List (Fin q)) :=
  prodBitEncoding (prodBitEncoding bits (prodBitEncoding NB (prodBitEncoding NB eX)))
    (listBitEncoding (finBitEncoding q))

/-- **The input of the hook of the core of a descriptor** at the point of a query: at its context, its point and the
root token of the core. -/
def kIslProgram : Program ((Context × (ℕ × ℕ × X)) × List (Fin q)) (E × (WFrame (LiftSt H R.Perms) St × St))
    (kQueryBits bits q eX) (prodBitEncoding eE (prodBitEncoding (wgFrBits (liftStBits R H) eSt) eSt)) :=
  islInP.comp ((((projectFirst _ _).comp (projectFirst _ _)).fanout (projectSecond _ _)).fanout
    ((projectFirst _ _).comp ((projectSecond _ _).comp (projectFirst _ _))))

/-- The island key program computes the key. -/
@[simp] theorem kIslProgram_run (x : Context) (tc t : ℕ) (a : X) (y : List (Fin q)) :
    (kIslProgram eE eSt bits q islInP eX).run ((x, (tc, t, a)), y) = islInP.run ((x, y), tc) := by
  simp [kIslProgram]

/-- **The token of the reading of a descriptor among the tokens of the environment** (`relTok`). -/
def kRelProgram : Program ((Context × (ℕ × ℕ × X)) × List (Fin q)) ℕ (kQueryBits bits q eX) NB :=
  subP (addP ((projectFirst _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp (projectFirst _ _))))
      (subP ((lengthFramedList ctokenBits).comp (toksP.comp ((projectFirst _ _).comp
        (kIslProgram eE eSt bits q islInP eX)))) (constant _ NB 1)))
    ((projectFirst _ _).comp ((projectSecond _ _).comp (projectFirst _ _)))

/-- **The input of the hook and the token of the reading of a descriptor**: the point at which the data of the visit
frame are read. -/
def kAtProgram : Program ((Context × (ℕ × ℕ × X)) × List (Fin q)) (VisitIn R E St H)
    (kQueryBits bits q eX)
    (prodBitEncoding (prodBitEncoding eE (prodBitEncoding (wgFrBits (liftStBits R H) eSt) eSt)) NB) :=
  (kIslProgram eE eSt bits q islInP eX).fanout (kRelProgram eE eSt bits q islInP toksP eX)

/-- The key program at a site computes the key. -/
theorem kAtProgram_run (x : Context) (tc t : ℕ) (a : X) (y : List (Fin q)) {env : E}
    {fr₀ : WFrame (LiftSt H R.Perms) St} {sv : St} (hisl : islInP.run ((x, y), tc) = (env, (fr₀, sv))) :
    (kAtProgram eE eSt bits q islInP toksP eX).run ((x, (tc, t, a)), y) =
      ((env, (fr₀, sv)), relTok (toksP.run env) tc t) := by
  simp [kAtProgram, kRelProgram, hisl, relTok]

end Island

/-! ## The values of the readings and their labels -/

section Values

variable {H : Type} [Fintype H] {E St : Type} (eE : BitEncoding E) (eSt : BitEncoding St) {Context : Type}
  (bits : BitEncoding Context) (q : ℕ)
  (islInP : Program ((Context × List (Fin q)) × ℕ) (E × (WFrame (LiftSt H R.Perms) St × St))
    (prodBitEncoding (prodBitEncoding bits (listBitEncoding (finBitEncoding q))) NB)
    (prodBitEncoding eE (prodBitEncoding (wgFrBits (liftStBits R H) eSt) eSt)))
  (toksP : Program E (List CToken) eE (listBitEncoding ctokenBits)) {n : ℕ} (readers : Fin n → ℕ) (d : ℕ)
  {Kmax : ℕ} (Omax : ℕ)


variable (ysP tnP : Program (VisitIn R E St H) (List (Fin d)) (vilBits (R := R) eE eSt H)
    (listBitEncoding (finBitEncoding d)))
  (twP : Program (VisitIn R E St H) R.Perms (vilBits (R := R) eE eSt H) permsBits)
  (inLP svLP : Program (VisitIn R E St H) (List (Σ a : Fin n, Fin (readers a))) (vilBits (R := R) eE eSt H)
    (lettersBits readers)) (code : R.Perms ↪ Fin d)


/-- The point of a query of a reading. -/
abbrev kAtV : Program (KQuery Context (CoreShape Kmax Omax) q) (VisitIn R E St H)
    (kQueryBits bits q (finTypeBits (CoreShape Kmax Omax))) (vilBits (R := R) eE eSt H) :=
  kAtProgram eE eSt bits q islInP toksP (finTypeBits (CoreShape Kmax Omax))

/-- **The value of the input letter of a core**: the first letter of its input selected word. -/
def inValueProgram : Program (KQuery Context (CoreShape Kmax Omax) q) (CoreValue readers d)
    (kQueryBits bits q (finTypeBits (CoreShape Kmax Omax))) (coreValueBits readers d) :=
  (constant _ (listBitEncoding (finBitEncoding d)) []).fanout ((constant _ NB 0).fanout ((takeFramedList _).comp
    ((constant _ NB 1).fanout
    (inLP.comp (kAtV eE eSt bits q islInP toksP Omax)))))

/-- **The value of the closure of a core**: its turn tuple. -/
def clValueProgram : Program (KQuery Context (CoreShape Kmax Omax) q) (CoreValue readers d)
    (kQueryBits bits q (finTypeBits (CoreShape Kmax Omax))) (coreValueBits readers d) :=
  (tnP.comp (kAtV eE eSt bits q islInP toksP Omax)).fanout
    ((constant _ NB 0).fanout (constant _ (lettersBits readers) []))

/-- **The value of a local composite**: its turn tuple and the code of its label. -/
def locValueProgram : Program (KQuery Context (CoreShape Kmax Omax) q) (CoreValue readers d)
    (kQueryBits bits q (finTypeBits (CoreShape Kmax Omax))) (coreValueBits readers d) :=
  (tnP.comp (kAtV eE eSt bits q islInP toksP Omax)).fanout
    (((twistCodeP code).comp (twP.comp (kAtV eE eSt bits q islInP toksP Omax))).fanout
      (constant _ (lettersBits readers) []))

/-- **The value of a leaf**: its codes followed by its turn tuple, the code of its label and the first `Omax + 1`
letters of its output selected word. -/
def leafValueProgram : Program (KQuery Context (CoreShape Kmax Omax) q) (CoreValue readers d)
    (kQueryBits bits q (finTypeBits (CoreShape Kmax Omax))) (coreValueBits readers d) :=
  (appP (ysP.comp (kAtV eE eSt bits q islInP toksP Omax)) (tnP.comp (kAtV eE eSt bits q islInP toksP Omax))).fanout
    (((twistCodeP code).comp (twP.comp (kAtV eE eSt bits q islInP toksP Omax))).fanout
      ((takeFramedList _).comp ((constant _ NB (Omax + 1)).fanout (svLP.comp (kAtV eE eSt bits q islInP toksP Omax)))))

/-- **The value of a reading of the kind `k`** (`coreKindOf`). -/
def coreValueProgram (k : Fin 4) : Program (KQuery Context (CoreShape Kmax Omax) q) (CoreValue readers d)
    (kQueryBits bits q (finTypeBits (CoreShape Kmax Omax))) (coreValueBits readers d) :=
  match k.val with
  | 0 => inValueProgram eE eSt bits q islInP toksP readers d Omax inLP
  | 1 => clValueProgram eE eSt bits q islInP toksP readers d Omax tnP
  | 2 => locValueProgram eE eSt bits q islInP toksP readers d Omax tnP twP code
  | _ => leafValueProgram eE eSt bits q islInP toksP readers d Omax ysP tnP twP svLP code

/-- The core value program at `0` is the input value program. -/
theorem coreValueProgram_zero :
    coreValueProgram eE eSt bits q islInP toksP readers d Omax ysP tnP twP inLP svLP code (Kmax := Kmax) 0 =
      inValueProgram eE eSt bits q islInP toksP readers d Omax inLP := rfl

/-- The core value program at `1` is the closed value program. -/
theorem coreValueProgram_one :
    coreValueProgram eE eSt bits q islInP toksP readers d Omax ysP tnP twP inLP svLP code (Kmax := Kmax) 1 =
      clValueProgram eE eSt bits q islInP toksP readers d Omax tnP := rfl

/-- The core value program at `2` is the local value program. -/
theorem coreValueProgram_two :
    coreValueProgram eE eSt bits q islInP toksP readers d Omax ysP tnP twP inLP svLP code (Kmax := Kmax) 2 =
      locValueProgram eE eSt bits q islInP toksP readers d Omax tnP twP code := rfl

/-- The core value program at `3` is the leaf value program. -/
theorem coreValueProgram_three :
    coreValueProgram eE eSt bits q islInP toksP readers d Omax ysP tnP twP inLP svLP code (Kmax := Kmax) 3 =
      leafValueProgram eE eSt bits q islInP toksP readers d Omax ysP tnP twP svLP code := rfl

variable (r : ℕ) (hr0 : 0 < r)

/-- **The label of a reading of the kind `k` at a point**: the code of its value among the values of its shape. -/
def coreKq (k : Fin 4) : Program (KQuery Context (CoreShape Kmax Omax) q) (Fin r)
    (kQueryBits bits q (finTypeBits (CoreShape Kmax Omax))) (finBitEncoding r) :=
  (coreCoderP readers d r hr0).comp (((projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp
    (projectFirst _ _)))).fanout (coreValueProgram eE eSt bits q islInP toksP readers d Omax ysP tnP twP inLP svLP code k))

/-- The core key query program computes the key. -/
theorem coreKq_run (k : Fin 4) (x : Context) (dsc : ℕ × ℕ × CoreShape Kmax Omax) (y : List (Fin q)) :
    (coreKq eE eSt bits q islInP toksP readers d Omax ysP tnP twP inLP svLP code r hr0 k).run ((x, dsc), y) =
      (coreCoderP readers d r hr0).run (dsc.2.2,
        (coreValueProgram eE eSt bits q islInP toksP readers d Omax ysP tnP twP inLP svLP code k).run ((x, dsc), y)) := by
  simp [coreKq]

/-! ## The labels at the visits -/

variable {S : CouponSignature n}
  {mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))} {N : ℕ}
  {Wk : CoreWalk R S H d mv (Fin N → Fin q)} (x : Context) (tc t : ℕ) (y : List (Fin q)) {env : E}
  {fr₀ : WFrame (LiftSt H R.Perms) St} {sv : St}

/-- **The label of the input letter of a core is the code of its value** (`coreInValue`), when the letters of the
input selected word at the point are the letter. -/
theorem coreKq_in_value (hisl : islInP.run ((x, y), tc) = (env, (fr₀, sv))) (s : Σ a : Fin n, Fin (readers a))
    (hs : inLP.run ((env, (fr₀, sv)), relTok (toksP.run env) tc t) = [s])
    (hcount : shapeCount readers d (CoreShape.inLetter : CoreShape Kmax Omax) ≤ r) :
    ((coreKq eE eSt bits q islInP toksP readers d Omax ysP tnP twP inLP svLP code r hr0 0).run
      ((x, (tc, t, (CoreShape.inLetter : CoreShape Kmax Omax))), y) : ℕ) =
      valueCode readers d (CoreShape.inLetter : CoreShape Kmax Omax) (coreInValue s) := by
  rw [coreKq_run, coreValueProgram_zero]
  simp only [inValueProgram, kAtV, Program.fanout_run, Program.comp_run, constant_run, takeFramedList_run,
    kAtProgram_run eE eSt bits q islInP toksP _ x tc t _ y hisl, hs]
  exact coreCoderProgram_run readers d r hr0 (coreInValue_mem (d := d) s) hcount

/-- **The label of the closure of a core is the code of its value** (`coreClosureValue` at the turn tuple `τ`), when
the closure has no variables and the turn tuple at the point is `τ`. -/
theorem coreKq_cl_value (hisl : islInP.run ((x, y), tc) = (env, (fr₀, sv))) (v : CoreVisit.Of Wk) (cl : CExpr S)
    (τ : List (Fin d)) (z : Fin N → Fin q) (k : Fin (Kmax + 1)) (hcl : nVars cl = 0)
    (hτ : tnP.run ((env, (fr₀, sv)), relTok (toksP.run env) tc t) = τ)
    (hk : ((v.row.y z).take (nVars cl) ++ τ).length = k)
    (hcount : shapeCount readers d (CoreShape.closure k : CoreShape Kmax Omax) ≤ r) :
    ((coreKq eE eSt bits q islInP toksP readers d Omax ysP tnP twP inLP svLP code r hr0 1).run
      ((x, (tc, t, .closure k)), y) : ℕ) =
      valueCode readers d (CoreShape.closure k : CoreShape Kmax Omax) (coreClosureValue v cl τ z) := by
  have hv : coreClosureValue v cl τ z = (τ, 0, []) := by simp [coreClosureValue, hcl]
  rw [coreKq_run, coreValueProgram_one]
  simp only [clValueProgram, kAtV, Program.fanout_run, Program.comp_run, constant_run,
    kAtProgram_run eE eSt bits q islInP toksP _ x tc t _ y hisl, hτ]
  rw [← hv]
  exact coreCoderProgram_run readers d r hr0 (coreClosureValue_mem v cl τ z k hk) hcount

/-- **The label of a local composite is the code of its value** (`coreLocalValue` at the turn tuple `τ`), when its
local coupon has no variables and the turn tuple and the label at the point are `τ` and the label of the visit. -/
theorem coreKq_loc_value (hisl : islInP.run ((x, y), tc) = (env, (fr₀, sv))) (w : CoreVisit.Of Wk) (f : CExpr S)
    (τ : List (Fin d)) (z : Fin N → Fin q) (k : Fin (Kmax + 1)) (hf : nVars f = 0)
    (hτ : tnP.run ((env, (fr₀, sv)), relTok (toksP.run env) tc t) = τ)
    (hh : twP.run ((env, (fr₀, sv)), relTok (toksP.run env) tc t) = w.tw z)
    (hk : ((w.row.y z).take (nVars f) ++ τ).length = k)
    (hcount : shapeCount readers d (CoreShape.local k : CoreShape Kmax Omax) ≤ r) :
    ((coreKq eE eSt bits q islInP toksP readers d Omax ysP tnP twP inLP svLP Wk.code r hr0 2).run
      ((x, (tc, t, .local k)), y) : ℕ) =
      valueCode readers d (CoreShape.local k : CoreShape Kmax Omax) (coreLocalValue Wk.code w f τ z) := by
  have hv : coreLocalValue Wk.code w f τ z = (τ, (Wk.code (w.tw z) : ℕ), []) := by simp [coreLocalValue, hf]
  rw [coreKq_run, coreValueProgram_two]
  simp only [locValueProgram, kAtV, Program.fanout_run, Program.comp_run, constant_run, twistCodeP_run,
    kAtProgram_run eE eSt bits q islInP toksP _ x tc t _ y hisl, hτ, hh]
  rw [← hv]
  exact coreCoderProgram_run readers d r hr0 (coreLocalValue_mem Wk.code w f τ z k hk) hcount

/-- **The label of a leaf is the code of its value** (`coreLeafValue` at the turn tuple `τ`), when the codes, the turn
tuple, the label and the letters of the output selected word at the point are those of the visit, the output selected
word of at most `Omax` letters. -/
theorem coreKq_leaf_value (hisl : islInP.run ((x, y), tc) = (env, (fr₀, sv))) (w : CoreVisit.Of Wk)
    (τ : List (Fin d)) (z : Fin N → Fin q) (k : Fin (Kmax + 1)) (m : Fin (Omax + 1))
    (hy : ysP.run ((env, (fr₀, sv)), relTok (toksP.run env) tc t) = w.row.y z)
    (hτ : tnP.run ((env, (fr₀, sv)), relTok (toksP.run env) tc t) = τ)
    (hh : twP.run ((env, (fr₀, sv)), relTok (toksP.run env) tc t) = w.tw z)
    (hsv : svLP.run ((env, (fr₀, sv)), relTok (toksP.run env) tc t) = (Wk.AL z).den (w.sv z))
    (hk : (w.row.y z ++ τ).length = k) (hm : ((Wk.AL z).den (w.sv z)).length = m)
    (hcount : shapeCount readers d (CoreShape.leaf k m : CoreShape Kmax Omax) ≤ r) :
    ((coreKq eE eSt bits q islInP toksP readers d Omax ysP tnP twP inLP svLP Wk.code r hr0 3).run
      ((x, (tc, t, .leaf k m)), y) : ℕ) =
      valueCode readers d (CoreShape.leaf k m : CoreShape Kmax Omax) (coreLeafValue Wk.code w τ z) := by
  have hsw : ((Wk.AL z).den (w.sv z)).take (Omax + 1) = (Wk.AL z).den (w.sv z) :=
    List.take_of_length_le (by have := m.isLt; omega)
  rw [coreKq_run, coreValueProgram_three]
  simp only [leafValueProgram, kAtV, Program.fanout_run, Program.comp_run, constant_run, twistCodeP_run, appP_run,
    takeFramedList_run, kAtProgram_run eE eSt bits q islInP toksP _ x tc t _ y hisl, hy, hτ, hh, hsv, hsw]
  exact coreCoderProgram_run readers d r hr0 (coreLeafValue_mem Wk.code w τ z k m hk hm) hcount

end Values

/-! ## The labels of the directions -/

section Dirs

variable {H : Type} [Fintype H] {E St : Type} (eE : BitEncoding E) (eSt : BitEncoding St) {Context : Type}
  (bits : BitEncoding Context) (q : ℕ)
  (islInP : Program ((Context × List (Fin q)) × ℕ) (E × (WFrame (LiftSt H R.Perms) St × St))
    (prodBitEncoding (prodBitEncoding bits (listBitEncoding (finBitEncoding q))) NB)
    (prodBitEncoding eE (prodBitEncoding (wgFrBits (liftStBits R H) eSt) eSt)))
  (toksP : Program E (List CToken) eE (listBitEncoding ctokenBits)) (PT : ProbeTables M hsize Λ val)
  (LB : LedgerOps Λ)
  (dirP : Program (VisitIn R E St H) ((Fin M.blocks → PT.Entry) × R.Perms × R.Perms)
    (prodBitEncoding (prodBitEncoding eE (prodBitEncoding (wgFrBits (liftStBits R H) eSt) eSt)) NB)
    (prodBitEncoding (pcolBits PT LB) (prodBitEncoding permsBits permsBits)))
  (r : ℕ) (codeDir : Fin (coreDirN PT + 1) → Fin r)


/-- **The representative of a probe entry**, none off the entries with a representative. -/
def entryRep : PT.Entry → Option (Fin PT.n)
  | some (some (_, i)) => some i
  | _ => none

/-- **The code of the label of the directions** at the representative of an entry, a top label and a label: the code
of the triple (`coreDirCode`), the last code off the entries with a representative. -/
def dirLabCode (o : Option (Fin PT.n)) (top tw : R.Perms) : Fin r :=
  codeDir (match o with
    | some i => (coreDirCode PT (i, top, tw)).castSucc
    | none => Fin.last _)

/-- The data of the label of the directions at the token of a direction descriptor: the column of the probe evaluator
at the lifts, the top label and the label. -/
def kDirProgram : Program (KQuery Context (Fin M.blocks) q) ((Fin M.blocks → PT.Entry) × R.Perms × R.Perms)
    (kQueryBits bits q (finBitEncoding M.blocks))
    (prodBitEncoding (pcolBits PT LB) (prodBitEncoding permsBits permsBits)) :=
  dirP.comp (kAtProgram eE eSt bits q islInP toksP (finBitEncoding M.blocks))

/-- The representative of the entry of the probe evaluator at the column of a direction descriptor. -/
def kRepProgram : Program (KQuery Context (Fin M.blocks) q) (Option (Fin PT.n)) (kQueryBits bits q (finBitEncoding M.blocks))
    (optionBitEncoding (finBitEncoding PT.n)) :=
  optCaseE ((pColGetProgram PT LB).comp (((projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp
      (projectFirst _ _)))).fanout ((projectFirst _ _).comp (kDirProgram eE eSt bits q islInP toksP PT LB dirP))))
    (optCaseE (projectFirst _ _) ((optionSome (finBitEncoding PT.n)).comp ((projectSecond _ _).comp (projectFirst _ _)))
      (constant _ _ none))
    (constant _ _ none)

/-- **The label of the directions of a word subdivision at a column, as a program** (Lemma 14.36). -/
def coreDirQ : Program (KQuery Context (Fin M.blocks) q) (Fin r) (kQueryBits bits q (finBitEncoding M.blocks))
    (finBitEncoding r) :=
  (ofFiniteDomain (prodBitEncoding (optionBitEncoding (finBitEncoding PT.n)) (prodBitEncoding permsBits permsBits))
      (finBitEncoding r) fun o => dirLabCode PT r codeDir o.1 o.2.1 o.2.2).comp
    ((kRepProgram eE eSt bits q islInP toksP PT LB dirP).fanout
      (((projectFirst _ _).comp ((projectSecond _ _).comp (kDirProgram eE eSt bits q islInP toksP PT LB dirP))).fanout
        ((projectSecond _ _).comp ((projectSecond _ _).comp (kDirProgram eE eSt bits q islInP toksP PT LB dirP)))))

/-- **The label of the directions at a column** is the code of the representative of the entry of the column read by
the probe evaluator at the token, with the top label and the label read there. -/
theorem coreDirQ_run (x : Context) (tc t : ℕ) (col : Fin M.blocks) (y : List (Fin q)) {env : E}
    {fr₀ : WFrame (LiftSt H R.Perms) St} {sv : St} (hisl : islInP.run ((x, y), tc) = (env, (fr₀, sv)))
    {colv : Fin M.blocks → PT.Entry} {top tw : R.Perms}
    (hdir : dirP.run ((env, (fr₀, sv)), relTok (toksP.run env) tc t) = (colv, top, tw)) :
    (coreDirQ eE eSt bits q islInP toksP PT LB dirP r codeDir).run ((x, (tc, t, col)), y) =
      dirLabCode PT r codeDir (entryRep PT (colv col)) top tw := by
  have hd : (kDirProgram eE eSt bits q islInP toksP PT LB dirP).run ((x, (tc, t, col)), y) = (colv, top, tw) := by
    simp only [kDirProgram, Program.comp_run, kAtProgram_run eE eSt bits q islInP toksP _ x tc t col y hisl, hdir]
  have hrep : (kRepProgram eE eSt bits q islInP toksP PT LB dirP).run ((x, (tc, t, col)), y) = entryRep PT (colv col) := by
    unfold kRepProgram
    rw [optCaseE_run]
    simp only [Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run, hd, pColGetProgram_run]
    rcases colv col with _ | _ | ⟨g, i⟩
    · rfl
    · simp [optCaseE_run, entryRep]
    · simp [optCaseE_run, entryRep]
  simp only [coreDirQ, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run, hd, hrep,
    ofFiniteDomain_run]

end Dirs

section DirValue

variable {H : Type} [Group H] [Fintype H] {E St : Type} (eE : BitEncoding E) (eSt : BitEncoding St)
  {Context : Type} (bits : BitEncoding Context) (q : ℕ)
  (islInP : Program ((Context × List (Fin q)) × ℕ) (E × (WFrame (LiftSt H R.Perms) St × St))
    (prodBitEncoding (prodBitEncoding bits (listBitEncoding (finBitEncoding q))) NB)
    (prodBitEncoding eE (prodBitEncoding (wgFrBits (liftStBits R H) eSt) eSt)))
  (toksP : Program E (List CToken) eE (listBitEncoding ctokenBits)) (LB : LedgerOps Λ) {n : ℕ}
  {S : CouponSignature n} {readers : Fin n → ℕ} {d : ℕ}
  {mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))} {N : ℕ}
  {Wk : CoreWalk R S H d mv (Fin N → Fin q)} (Ev : CoreEval Wk M hsize Λ val)
  (dirP : Program (VisitIn R E St H) ((Fin M.blocks → Ev.P.Entry) × R.Perms × R.Perms)
    (prodBitEncoding (prodBitEncoding eE (prodBitEncoding (wgFrBits (liftStBits R H) eSt) eSt)) NB)
    (prodBitEncoding (pcolBits Ev.P LB) (prodBitEncoding permsBits permsBits)))
  (r : ℕ) (codeDir : Fin (coreDirN Ev.P + 1) → Fin r)

/-- **The label of the directions at a column is the code of the label of the directions of the visit**
(`dirLabel`, Lemma 14.36), when the probe evaluator at the lifts at the token reads the entries, the top label and the
label of the visit. -/
theorem coreDirQ_value (x : Context) (tc t : ℕ) (col : Fin M.blocks) (y : List (Fin q)) {env : E}
    {fr₀ : WFrame (LiftSt H R.Perms) St} {sv : St} (hisl : islInP.run ((x, y), tc) = (env, (fr₀, sv)))
    (w : CoreVisit.Of Wk) (z : Fin N → Fin q)
    (hdir : dirP.run ((env, (fr₀, sv)), relTok (toksP.run env) tc t) =
      (fun c => CoreVisit.entryOf Wk Ev w z c, CoreVisit.topOf Wk w z, w.tw z)) :
    (coreDirQ eE eSt bits q islInP toksP Ev.P LB dirP r codeDir).run ((x, (tc, t, col)), y) =
      codeDir (dirLabel Wk Ev w col z) := by
  rw [coreDirQ_run eE eSt bits q islInP toksP Ev.P LB dirP r codeDir x tc t col y hisl hdir]
  unfold dirLabCode dirLabel
  rcases CoreVisit.entryOf Wk Ev w z col with _ | _ | ⟨g, i⟩ <;> rfl

end DirValue

end SymPlGH.Evaluation.Odd.Record
