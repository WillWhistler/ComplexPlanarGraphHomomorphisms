module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenProbeLeafP
public import SymPlGH.Evaluation.Odd.Record.Even.EvenWalkEnvL
public import SymPlGH.Evaluation.Odd.Record.Even.EvenWalkStepProgramL
public import SymPlGH.Even.Direct.LiftSelTypedProg

/-!
# The keyed handles at the lifts as programs

Lemma 14.37 (the transition tables: for every node of kind F, the value of its local multilinear map), at the
lifts of the letters (Lemmas 13.25 and 14.24).

The probe walk at the lifts runs over an expression of the untyped letters at frames `(ρ, h, s)` (a right lift, a
label and a twist) with output terms on annotated tokens. Its handles at a local coupon and at a leaf are the keyed
handles at the lifts (`localHKL`, `leafHKL`). They read the expression only through the label and the port words of
its word nodes over the untyped word program, the turn tuple of the oracle, the frame and, at a leaf, the selected
output word at the lifts; on bounded keys they are fixed finite tables read at the key of the frame (`locHPKL`,
`leafHPKL`, with `locHPKL_run_eq`, `leafHPKL_run_eq`).

The key is read by the programs of the walk at the typed datum on the frame seen at the typed datum (`adaptLP`): the
tokens of the untyped expression, its records with the labels dropped, its tuple, and the base of the environment with
the windows of the short port words of the untyped word program (read by a program `uW` off the environment); the
frame keeps its offsets and its label, the output term its tokens. The oracle of the turn slots and the program of the
typed datum are those of the base (`BaseOK`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (CExpr CToken ctokenBits CompressedExpansion OExpr WordProgram Word DecoProgram
  portWordAt eraseDecorated)
open SymPlGH.Record.Direct.CompileProg (NB BB RB PB WInfo wIsB ifProgram ifProgram_run portBW windowsOf)

variable {L : ExactFieldPresentation} {RT : RecordDatum L} {laws : RT.Laws} {M : MoritaLines RT laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}

/-! ## The entry of a local map at the lifts at its key -/

section KeyL

variable {n : ℕ} {S : CouponSignature n} {H : Type} [Group H] {readers : Fin n → ℕ}
variable {d : ℕ} (code : RT.Perms ↪ Fin d) (hrL : ∀ a, readers a ≤ d) (P : ProbeTables M hsize Λ val)
  (X : CompressedExpansion S) (wt : Λ → ℕ)
  (Cons : H → ∀ {u v : List (Fin n)} (e : Expr S u v), Expr.Labels RT.Perms readers e → Prop) (lift : Fin n → H)
  (ty : List (Fin n) → H → List (Fin RT.letters))
  (lmatL : H → ∀ {u v : List (Fin n)} (e : Expr S u v), Expr.Labels RT.Perms readers e → RT.Perms → H → M.LMat)

/-- **The entry of a local map at the lifts at its key** (Lemmas 13.25, 14.24 and 14.37): at the label and the port
words of a table entry, a turn tuple, a right lift, a label and a twist, the entry of least weight representing the
local matrix at the lifts of the entry into the typed output word at its left lift, at every labelling consistent at
the lift whose reader slots read the turn tuple. -/
def localKeyL (l : ℕ) (u v : Word) (τ : List (Fin d)) (ρ : H) (h : RT.Perms) (s : H) : P.LEntry :=
  choiceEntryW (P.plw wt) fun x => ∀ e, X.table l u v = some e → ∀ ℓ, Cons ρ e ℓ →
    Agrees code hrL e ℓ (readSlots e) τ →
      P.LRepresents x (ty (v.map X.letterOf) (leftLift lift (v.map X.letterOf) ρ)) (lmatL ρ e ℓ h s)

variable {code hrL P X wt Cons lift ty lmatL}

/-- **Without a listed entry the local key at the lifts gives the entry of least weight.** -/
theorem localKeyL_none {l : ℕ} {u v : Word} (hX : X.table l u v = none) (τ : List (Fin d)) (ρ : H) (h : RT.Perms)
    (s : H) : localKeyL code hrL P X wt Cons lift ty lmatL l u v τ ρ h s = localNone P wt := by
  unfold localKeyL localNone
  congr 1
  funext x
  apply propext
  constructor
  · intro _
    trivial
  · intro _ e he
    rw [hX] at he
    cases he

/-- **The local key at the lifts reads the first `KT + 1` slots of the turn tuple** when the reader slots of the listed
entry are at most `KT`. -/
theorem localKeyL_take {l : ℕ} {u v : Word} {KT : ℕ} (hKT : ∀ e, X.table l u v = some e → (readSlots e).length ≤ KT)
    (τ : List (Fin d)) (ρ : H) (h : RT.Perms) (s : H) :
    localKeyL code hrL P X wt Cons lift ty lmatL l u v (τ.take (KT + 1)) ρ h s =
      localKeyL code hrL P X wt Cons lift ty lmatL l u v τ ρ h s := by
  by_cases hτ : τ.length ≤ KT + 1
  · rw [List.take_of_length_le hτ]
  · unfold localKeyL
    congr 1
    funext x
    apply propext
    have hno : ∀ e, X.table l u v = some e → ∀ (ℓ : Expr.Labels RT.Perms readers e) (τ' : List (Fin d)),
        τ'.length ≠ (readSlots e).length → ¬ Agrees code hrL e ℓ (readSlots e) τ' := by
      intro e _ ℓ τ' hl ha
      exact hl ha.length_eq.symm
    constructor
    · intro _ e he ℓ _ ha
      exact absurd ha (hno e he ℓ τ (by have := hKT e he; omega))
    · intro _ e he ℓ _ ha
      exact absurd ha (hno e he ℓ _ (by rw [List.length_take]; have := hKT e he; omega))

variable (hr : ∀ a, RT.readerCount a ≤ d) (ws : WordProgram) (wp : CExpr S → List ℕ) (A : SelAlg RT)
  (O : ℕ → A.Sel)

/-- **At a table entry the keyed handle of a local map at the lifts is the local key at the lifts** of its label, its
port words and the turn tuple of its oracle value, when the word coordinates of the table entries are their reader
slots. -/
theorem localHKL_table
    (hwp : ∀ l s t e, X.table l (portWordAt ws s) (portWordAt ws t) = some e → wp (.table l s t) = readSlots e)
    (l : ℕ) (s t : ℕ × Bool) (off : ℕ) (ρ : H) (h : RT.Perms) (s' : H) :
    localHKL code hr hrL ws wp A P X O wt Cons lift ty lmatL (.table l s t) [] off ρ h s' =
      localKeyL code hrL P X wt Cons lift ty lmatL l (portWordAt ws s) (portWordAt ws t)
        (selTurns hr (A.den (O off))) ρ h s' := by
  unfold localHKL localKeyL
  congr 1
  funext x
  apply propext
  constructor
  · intro H e he ℓ hc hw
    refine H ⟨_, _, e⟩ [] (by simp [CExpr.expandVars, he]) ℓ hc List.Forall₂.nil ?_
    simpa [wordCoords, oracleTurns, hwp l s t e he] using hw
  · intro H E ps hE ℓ hc _ hw
    simp only [CExpr.expandVars, Option.map_eq_some_iff] at hE
    obtain ⟨e, he, hEe⟩ := hE
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEe
    exact H e he ℓ hc (by simpa [wordCoords, oracleTurns, hwp l s t e he] using hw)

end KeyL

/-! ## The entry of a leaf at the lifts at its key -/

section LeafKeyL

variable {R₀ : RecordDatum L} {H : Type} {readers : Fin R₀.letters → ℕ}
variable {d : ℕ} (code : RT.Perms ↪ Fin d) (hrL : ∀ a, readers a ≤ d) (P : ProbeTables M hsize Λ val)
  (X : CompressedExpansion R₀.signature) (ws : WordProgram) (wt : Λ → ℕ) (wp : CExpr R₀.signature → List ℕ)
  (Cons : H → ∀ {u v : List (Fin R₀.letters)} (e : Expr R₀.signature u v), Expr.Labels RT.Perms readers e → Prop)
  (prowL : H → ∀ {u v : List (Fin R₀.letters)} (e : Expr R₀.signature u v), Expr.Labels RT.Perms readers e →
    RT.Perms → H → ∀ tv : List (Σ a : Fin R₀.letters, Fin (readers a)), tv.map Sigma.fst = v → Fin M.blocks →
      M.PRow)

/-- **The entry of a leaf at the lifts at its key** (Lemmas 13.25, 14.24 and 14.37): at a shape key over a word
program, a tuple, turn slots, a right lift, a label, a twist, a selected word at the lifts and a column, the entry of
least weight representing the probe row at the lifts of the expansion of the key at every labelling consistent at the
lift reading the tuple and the turn slots at the coordinates of the key. -/
def leafKeyValL (k : List CToken × List (Word × Word)) (y τ : List (Fin d)) (ρ : H) (h : RT.Perms) (s : H)
    (svw : List (Σ a : Fin R₀.letters, Fin (readers a))) (col : Fin M.blocks) : P.Entry :=
  choiceEntryW (P.pew wt) fun x => ∀ (E : Σ u v, OExpr R₀.signature u v) (ps : List ℕ),
    expOfKey X ws k = some (E, ps) → ∀ ℓ, Cons ρ E.2.2 ℓ → Agrees code hrL E.2.2 ℓ ps y →
      Agrees code hrL E.2.2 ℓ (coordsOfKey X ws wp k) τ →
        ∀ ev : svw.map Sigma.fst = E.2.1, P.Represents x (prowL ρ E.2.2 ℓ h s svw ev col)

variable (expK : List CToken × List (Word × Word) → Option ((Σ u v, OExpr R₀.signature u v) × List ℕ))
  (coordsK : List CToken × List (Word × Word) → List ℕ)

/-- **The entry of a leaf at the lifts at its key, at key functions** (Lemmas 13.25, 14.24 and 14.37): at a key, a
tuple, turn slots, a right lift, a label, a twist, a selected word at the lifts and a column, the entry of least weight
representing the probe row at the lifts of the expansion `expK` of the key at every labelling consistent at the lift
reading the tuple and the turn slots at the coordinates `coordsK` of the key. The key functions are fixed before any
word program; `leafKeyValL` is this entry at the expansion and the coordinates over one word program. -/
def leafKeyValU (k : List CToken × List (Word × Word)) (y τ : List (Fin d)) (ρ : H) (h : RT.Perms) (s : H)
    (svw : List (Σ a : Fin R₀.letters, Fin (readers a))) (col : Fin M.blocks) : P.Entry :=
  choiceEntryW (P.pew wt) fun x => ∀ (E : Σ u v, OExpr R₀.signature u v) (ps : List ℕ),
    expK k = some (E, ps) → ∀ ℓ, Cons ρ E.2.2 ℓ → Agrees code hrL E.2.2 ℓ ps y →
      Agrees code hrL E.2.2 ℓ (coordsK k) τ →
        ∀ ev : svw.map Sigma.fst = E.2.1, P.Represents x (prowL ρ E.2.2 ℓ h s svw ev col)

variable {code hrL P X ws wt wp Cons prowL expK coordsK}

/-- **The keyed handle of a leaf at the lifts is the entry at its key, at key functions agreeing at the key of the
leaf**: the key functions give at the shape key of the leaf its expansion and the coordinates of its word nodes. -/
theorem leafHKLw_eq_leafKeyValU (hr : ∀ a, RT.readerCount a ≤ d) (A : SelAlg RT) (O : ℕ → A.Sel) (KT : ℕ)
    {c : CExpr R₀.signature} (hexp : expK (shapeKey ws c) = CExpr.expandVars X ws c)
    (hco : coordsK (shapeKey ws c) = wordCoords ws X wp c)
    (y : List (Fin d)) (off : ℕ) (ρ : H) (h : RT.Perms) (s : H) (svw : List (Σ a : Fin R₀.letters, Fin (readers a)))
    (col : Fin M.blocks) :
    leafHKLw code hr hrL ws wp A P X O wt Cons prowL KT c y off ρ h s svw col =
      leafKeyValU code hrL P wt Cons prowL expK coordsK (shapeKey ws c) y (oracleTurnsK hr A O KT c off) ρ h s svw
        col := by
  unfold leafHKLw leafKeyValU
  rw [hexp, hco]

/-- **Without an expansion the keyed handle of a leaf at the lifts is the entry of least weight.** -/
theorem leafHKLw_none {c : CExpr R₀.signature} (hc : CExpr.expandVars X ws c = none) (hr : ∀ a, RT.readerCount a ≤ d)
    (A : SelAlg RT) (O : ℕ → A.Sel) (KT : ℕ) (y : List (Fin d)) (off : ℕ) (ρ : H) (h : RT.Perms) (s : H)
    (svw : List (Σ a : Fin R₀.letters, Fin (readers a))) (col : Fin M.blocks) :
    leafHKLw code hr hrL ws wp A P X O wt Cons prowL KT c y off ρ h s svw col = leafNone P wt := by
  unfold leafHKLw leafNone
  congr 1
  funext x
  apply propext
  constructor
  · intro _
    trivial
  · intro _ E ps hE
    rw [hc] at hE
    cases hE

/-- **The keyed handle of a leaf at the lifts reads the first `KO + 1` slots of the selected word** when the output
words of its expansions have at most `KO` letters. -/
theorem leafHKLw_take {KO : ℕ} {c : CExpr R₀.signature}
    (hKO : ∀ (E : Σ u v, OExpr R₀.signature u v) (ps : List ℕ), CExpr.expandVars X ws c = some (E, ps) →
      E.2.1.length ≤ KO)
    (hr : ∀ a, RT.readerCount a ≤ d) (A : SelAlg RT) (O : ℕ → A.Sel) (KT : ℕ) (y : List (Fin d)) (off : ℕ) (ρ : H)
    (h : RT.Perms) (s : H) (svw : List (Σ a : Fin R₀.letters, Fin (readers a))) (col : Fin M.blocks) :
    leafHKLw code hr hrL ws wp A P X O wt Cons prowL KT c y off ρ h s (svw.take (KO + 1)) col =
      leafHKLw code hr hrL ws wp A P X O wt Cons prowL KT c y off ρ h s svw col := by
  by_cases hs : svw.length ≤ KO + 1
  · rw [List.take_of_length_le hs]
  · unfold leafHKLw
    congr 1
    funext x
    apply propext
    constructor
    · intro _ E ps hE _ _ _ _ ev
      have := congrArg List.length ev
      have hk := hKO E ps hE
      simp only [List.length_map] at this
      omega
    · intro _ E ps hE _ _ _ _ ev
      have := congrArg List.length ev
      have hk := hKO E ps hE
      simp only [List.length_map, List.length_take] at this
      omega

end LeafKeyL

namespace EvenProg

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct (liftBits)

/-! ## The frame at the lifts seen at the typed datum -/

section Adapt

variable (Tb : EvenTables M hsize Λ val) (LB : LedgerOps Λ) (Gl : List ℕ) (R₀ : RecordDatum L) (H : Type)
  [Group H] [Fintype H] [DecidableEq H] (d : ℕ)

/-- The input of a handle at the lifts: the environment at the lifts and a frame at the lifts. -/
abbrev LInL := WEnvL Tb Gl R₀ H d × WFrame (LiftSt H RT.Perms) (List (Tok RT × (H × H)))

/-- The encoding of the input of a handle at the lifts. -/
abbrev linLBits : BitEncoding (LInL Tb Gl R₀ H d) :=
  prodBitEncoding (wenvLBits Tb LB Gl R₀ H d) (wgFrBits (liftStBits RT H) (SymPlGH.Record.Direct.aToksBits RT H))

/-- A record over the untyped datum with its label dropped. -/
def eraseARec (r : ARec R₀.Perms) : ARec RT.Perms := (r.1, r.2.1, r.2.2.1, 1)

/-- The record with its label dropped, as a program. -/
def eraseARecProgram : Program (ARec R₀.Perms) (ARec RT.Perms) (arecBits R₀) (arecBits RT) :=
  (projectFirst _ _).fanout (((projectFirst _ _).comp (projectSecond _ _)).fanout
    (((projectFirst _ _).comp ((projectSecond _ _).comp (projectSecond _ _))).fanout (constant _ permsBits 1)))

/-- The erase program erases the lifts of a record. -/
@[simp] theorem eraseARecProgram_run (r : ARec R₀.Perms) : (eraseARecProgram (RT := RT) R₀).run r = eraseARec R₀ r := rfl

variable (uW : Program (WEnvL Tb Gl R₀ H d) (List WInfo) (wenvLBits Tb LB Gl R₀ H d) wIsB)

/-- **The frame at the lifts seen at the typed datum**: the environment of the tokens of the expression with its
records with the labels dropped and its tuple, on the base of the environment with the windows `uW`; the frame with its
kind, root, offsets and label, and the tokens of its output term. -/
def adaptEnv (x : LInL Tb Gl R₀ H d) : LIn Tb Gl d :=
  ((((x.1.1.1.1, x.1.1.1.2.map (eraseARec R₀)), x.1.1.2), (x.1.2.2.1, (uW.run x.1, x.1.2.2.2.2))),
    (x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2.1.2.1, x.2.2.2.2.2.2.map Prod.fst))

/-- **The frame at the lifts seen at the typed datum, as a program.** -/
def adaptLP : Program (LInL Tb Gl R₀ H d) (LIn Tb Gl d) (linLBits Tb LB Gl R₀ H d) (linBits Tb LB Gl d) :=
  let e : Program (LInL Tb Gl R₀ H d) (WEnvL Tb Gl R₀ H d) (linLBits Tb LB Gl R₀ H d) (wenvLBits Tb LB Gl R₀ H d) :=
    projectFirst _ _
  let fr : Program (LInL Tb Gl R₀ H d) (WFrame (LiftSt H RT.Perms) (List (Tok RT × (H × H))))
      (linLBits Tb LB Gl R₀ H d) (wgFrBits (liftStBits RT H) (SymPlGH.Record.Direct.aToksBits RT H)) :=
    projectSecond _ _
  let base : Program (LInL Tb Gl R₀ H d) (TDBase Tb Gl) (linLBits Tb LB Gl R₀ H d) (tdBaseBits Tb LB Gl) :=
    (elBaseProgram Tb LB Gl R₀ H d).comp e
  let toks := (elToks Tb LB Gl R₀ H d).comp e
  let recs := (mapFramedList (eraseARecProgram (RT := RT) R₀)).comp ((elRecs Tb LB Gl R₀ H d).comp e)
  let ys := (elYs Tb LB Gl R₀ H d).comp e
  let env : Program (LInL Tb Gl R₀ H d) (WEnv Tb Gl d) (linLBits Tb LB Gl R₀ H d) (wenvBits Tb LB Gl d) :=
    ((toks.fanout recs).fanout ys).fanout (((projectFirst _ _).comp base).fanout
      ((uW.comp e).fanout ((projectSecond _ _).comp ((projectSecond _ _).comp base))))
  let tag : Program (LInL Tb Gl R₀ H d) ℕ (linLBits Tb LB Gl R₀ H d) NB := (projectFirst _ _).comp fr
  let p1 : Program (LInL Tb Gl R₀ H d) ℕ (linLBits Tb LB Gl R₀ H d) NB :=
    (projectFirst _ _).comp ((projectSecond _ _).comp fr)
  let p2 : Program (LInL Tb Gl R₀ H d) ℕ (linLBits Tb LB Gl R₀ H d) NB :=
    (projectFirst _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp fr))
  let p3 : Program (LInL Tb Gl R₀ H d) ℕ (linLBits Tb LB Gl R₀ H d) NB :=
    (projectFirst _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp fr)))
  let st : Program (LInL Tb Gl R₀ H d) (LiftSt H RT.Perms) (linLBits Tb LB Gl R₀ H d) (liftStBits RT H) :=
    (projectFirst _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp
      ((projectSecond _ _).comp fr))))
  let sg : Program (LInL Tb Gl R₀ H d) (List (Tok RT × (H × H))) (linLBits Tb LB Gl R₀ H d)
      (SymPlGH.Record.Direct.aToksBits RT H) :=
    (projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp
      ((projectSecond _ _).comp fr))))
  let lab : Program (LInL Tb Gl R₀ H d) RT.Perms (linLBits Tb LB Gl R₀ H d) permsBits :=
    (projectFirst _ _).comp ((projectSecond _ _).comp st)
  env.fanout (tag.fanout (p1.fanout (p2.fanout (p3.fanout (lab.fanout
    ((mapFramedList (projectFirst (tokBits RT) (SymPlGH.Record.Direct.liftPairBits H))).comp sg))))))

omit [Group H] in
/-- The adapt program turns an input at the lifts into an input of the plain walk. -/
@[simp] theorem adaptLP_run (x : LInL Tb Gl R₀ H d) :
    (adaptLP Tb LB Gl R₀ H d uW).run x = adaptEnv Tb LB Gl R₀ H d uW x := by
  simp [adaptLP, adaptEnv, mapFramedList_run]

end Adapt

/-! ## The base of the environment -/

section Base

variable (Tb : EvenTables M hsize Λ val) (Gl : List ℕ) (PT : DecoProgram) (DT : DecoReading RT) (lens : List ℕ)
  (vals : List RT.Perms) (Ks : ℕ)

/-- **The base of an environment holds a decorated program of the typed datum** with its lengths and values and its
slot data. -/
structure BaseOK (b : TDBase Tb Gl) : Prop where
  ctx : b.1.1.1 = (PT, lens, vals)
  fits : DCtx.Fits (PT, lens, vals) DT
  slots : ∀ j, b.1.1.2.1.getD j emptySlots = wordSlots Ks DT (PT.word j)
  ks : 1 ≤ Ks

variable {Tb Gl PT DT lens vals Ks}

/-- The selected prefix of a selection in a good base. -/
theorem BaseOK.denPrefix {b : TDBase Tb Gl} (hB : BaseOK Tb Gl PT DT lens vals Ks b) (σ : DecoSel RT RT.Perms)
    (hσ : NoDupRef σ) (n : ℕ) : EvenProg.denPrefix b.1.1.1 b.1.1.2.1 σ.tokens (List.range n) =
      (DecoSel.den PT DT σ).take n := by
  rw [hB.ctx]
  exact denPrefix_tokens PT DT hB.ks lens vals hB.fits _ hB.slots σ hσ n

end Base

/-! ## Windows agreeing at the ports of a token -/

section Agree

/-- **Two lists of windows agree at the ports of a token**: at a word node, at its first port, and at the second port of
a table entry. -/
def PortsAgree (KW : ℕ) (wins wins' : List WInfo) (t : CToken) : Prop :=
  2 ≤ t.1 → t.1 ≤ 5 → portBW KW wins t.2.2.1 = portBW KW wins' t.2.2.1 ∧
    (t.1 = 2 → portBW KW wins t.2.2.2 = portBW KW wins' t.2.2.2)

variable {KW : ℕ} {wins wins' : List WInfo} {t : CToken}

/-- The words of a token depend only on the agreeing ports. -/
theorem tokWords_congr (h : PortsAgree KW wins wins' t) : tokWords KW wins t = tokWords KW wins' t := by
  unfold tokWords
  by_cases ht : 2 ≤ t.1 ∧ t.1 ≤ 5
  · obtain ⟨h1, h2⟩ := h ht.1 ht.2
    simp only [ht, and_self, ↓reduceIte, h1]
    by_cases h3 : t.1 = 2
    · simp only [h3, ↓reduceIte, h2 h3]
    · simp only [h3, ↓reduceIte]
  · simp only [ht, ↓reduceIte]

/-- The shortness of a token depends only on the agreeing ports. -/
theorem tokShort_congr (h : PortsAgree KW wins wins' t) : tokShort KW wins t = tokShort KW wins' t := by
  unfold tokShort
  by_cases ht : 2 ≤ t.1 ∧ t.1 ≤ 5
  · obtain ⟨h1, h2⟩ := h ht.1 ht.2
    simp only [ht, and_self, ↓reduceIte, h1]
    by_cases h3 : t.1 = 2
    · simp only [h3, ↓reduceIte, h2 h3]
    · simp only [h3, ↓reduceIte]
  · simp only [ht, ↓reduceIte]

end Agree

/-! ## The local maps at the lifts -/

section LocalL

open SymPlGH.Record.Direct.CompileProg (portBW_eq)

variable (Tb : EvenTables M hsize Λ val) (LB : LedgerOps Λ) (Gl : List ℕ) (R₀ : RecordDatum L) (H : Type)
  [Group H] [Fintype H] [DecidableEq H] (d : ℕ) (hr : ∀ a, RT.readerCount a ≤ d) (Pt : ProbeTables M hsize Λ val)
  (code : RT.Perms ↪ Fin d) {readers : Fin R₀.letters → ℕ} (hrL : ∀ a, readers a ≤ d)
  (X : CompressedExpansion R₀.signature) (wt : Λ → ℕ)
  (Cons : H → ∀ {u v : List (Fin R₀.letters)} (e : Expr R₀.signature u v), Expr.Labels RT.Perms readers e → Prop)
  (lift : Fin R₀.letters → H) (ty : List (Fin R₀.letters) → H → List (Fin RT.letters))
  (lmatL : H → ∀ {u v : List (Fin R₀.letters)} (e : Expr R₀.signature u v), Expr.Labels RT.Perms readers e →
    RT.Perms → H → M.LMat)
  (KLE : List (ℕ × Word × Word)) (KT KW : ℕ)
  (uW : Program (WEnvL Tb Gl R₀ H d) (List WInfo) (wenvLBits Tb LB Gl R₀ H d) wIsB)

/-- The right lift and the twist of the frame at the lifts. -/
def liftTwProgram : Program (LInL Tb Gl R₀ H d) (H × H) (linLBits Tb LB Gl R₀ H d)
    (SymPlGH.Record.Direct.liftPairBits H) :=
  let st : Program (LInL Tb Gl R₀ H d) (LiftSt H RT.Perms) (linLBits Tb LB Gl R₀ H d) (liftStBits RT H) :=
    (projectFirst _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp
      ((projectSecond _ _).comp (projectSecond _ _)))))
  ((projectFirst _ _).comp st).fanout ((projectSecond _ _).comp ((projectSecond _ _).comp st))

omit [Group H] in
/-- The lift twist program reads the twist of the input. -/
@[simp] theorem liftTwProgram_run (x : LInL Tb Gl R₀ H d) :
    (liftTwProgram Tb LB Gl R₀ H d).run x = (x.2.2.2.2.2.1.1, x.2.2.2.2.2.1.2.2) := rfl

/-- The encoding of the key of a local map at the lifts. -/
abbrev locKeyLBits : BitEncoding ((ℕ × Word × Word × List (Fin d) × RT.Perms) × (H × H)) :=
  prodBitEncoding (locKeyBits (R := RT) d) (SymPlGH.Record.Direct.liftPairBits H)

/-- **The keys of the local maps at the lifts**: a key of a local map, a right lift and a twist. -/
def locKeysL : List ((ℕ × Word × Word × List (Fin d) × RT.Perms) × (H × H)) :=
  (locKeys (R := RT) (d := d) KLE KT).flatMap fun k => (Finset.univ : Finset H).toList.flatMap fun ρ =>
    (Finset.univ : Finset H).toList.map fun s => (k, (ρ, s))

/-- **The table of the local maps at the lifts** at their keys. -/
def locTabPL : Program ((ℕ × Word × Word × List (Fin d) × RT.Perms) × (H × H)) Pt.LEntry (locKeyLBits H d)
    (plBits Pt LB) :=
  fixedFiniteValueTableProgram _ _ (locKeysL H d KLE KT)
    (fun k => localKeyL code hrL Pt X wt Cons lift ty lmatL k.1.1 k.1.2.1 k.1.2.2.1 k.1.2.2.2.1 k.2.1 k.1.2.2.2.2
      k.2.2) (localNone Pt wt)

/-- **The keyed handle of a local map at the lifts as a program**: the table at the key of the frame seen at the typed
datum, with the right lift and the twist of the frame, at short port words; the entry of least weight otherwise. -/
def locHPKL : Program (LInL Tb Gl R₀ H d) Pt.LEntry (linLBits Tb LB Gl R₀ H d) (plBits Pt LB) :=
  ifProgram ((andTP (wSome Tb LB Gl (portP Tb LB Gl KW false)) (wSome Tb LB Gl (portP Tb LB Gl KW true))).comp
      (adaptLP Tb LB Gl R₀ H d uW))
    ((locTabPL LB R₀ H d Pt code hrL X wt Cons lift ty lmatL KLE KT).comp
      (((locKeyProgram Tb LB Gl hr KT KW).comp (adaptLP Tb LB Gl R₀ H d uW)).fanout (liftTwProgram Tb LB Gl R₀ H d)))
    (constant _ (plBits Pt LB) (localNone Pt wt))

omit [Group H] in
/-- The tuple segment of a table expression is empty. -/
theorem yseg_table (y : List (Fin d)) (v l : ℕ) (s t : ℕ × Bool) :
    yseg y v (CExpr.table (S := R₀.signature) l s t) = [] := by
  simp [yseg, nVars, CExpr.varKinds]

/-- **The program is the keyed handle at the lifts at every closure or local coupon** (Lemmas 13.25, 14.24 and 14.37):
on an environment at the lifts of an expression whose windows `uW` agree at the ports of the coupon with the windows of
the short port words of at most `KW` letters of the untyped word program, on a base holding the program of the typed
datum with its slot data and oracle values without repeated references, at a coupon whose entries are listed with port
words of at most `KW` letters and at most `KT` reader slots. -/
theorem locHPKL_run_eq {c : CExpr R₀.signature} {P₀ : DecoProgram} {e : WEnvL Tb Gl R₀ H d}
    (htoks : e.1.1.1 = c.tokens)
    {PT : DecoProgram} {DT : DecoReading RT} {lens : List ℕ} {vals : List RT.Perms} {Ks : ℕ}
    (hB : BaseOK Tb Gl PT DT lens vals Ks e.2.2)
    {O : ℕ → (decoAlg PT DT).Sel} (hturns : ∀ off, otAt e.2.2.2.2.1 off = DecoSel.tokens (O off))
    (hO : ∀ off, NoDupRef (O off)) {wp : CExpr R₀.signature → List ℕ}
    (hwp : ∀ l s t e, X.table l (portWordAt (eraseDecorated P₀) s) (portWordAt (eraseDecorated P₀) t) = some e →
      wp (.table l s t) = readSlots e)
    {l : ℕ} (hKLE : ∀ u v e, X.table l u v = some e → (l, u, v) ∈ KLE)
    (hKLEK : ∀ k ∈ KLE, k.2.1.length ≤ KW ∧ k.2.2.length ≤ KW)
    (hKT : ∀ u v e, X.table l u v = some e → (readSlots e).length ≤ KT)
    {s t : ℕ × Bool} {q v : ℕ} (hs : SubAt c 0 0 (CExpr.table (S := R₀.signature) l s t) q v)
    (hag : PortsAgree KW (uW.run e) (windowsOf KW (eraseDecorated P₀)) (2, l, s, t))
    (kind off : ℕ) (st : LiftSt H RT.Perms) (σ : List (Tok RT × (H × H))) :
    (locHPKL Tb LB Gl R₀ H d hr Pt code hrL X wt Cons lift ty lmatL KLE KT KW uW).run
        (e, (kind, rootAt q (CExpr.table (S := R₀.signature) l s t), v, off, st, σ)) =
      localHKL code hr hrL (eraseDecorated P₀) wp (decoAlg PT DT) Pt X O wt Cons lift ty lmatL (.table l s t)
        (yseg e.1.2 v (CExpr.table (S := R₀.signature) l s t)) off st.1 st.2.1 st.2.2 := by
  have htok : tokAt e.1.1.1 (rootAt q (CExpr.table (S := R₀.signature) l s t)) = (2, l, s, t) := by
    rw [htoks, tokAt_root_eq hs]
    rfl
  have hps : portBW KW (uW.run e) s = portBW KW (windowsOf KW (eraseDecorated P₀)) s :=
    (hag (by norm_num) (by norm_num)).1
  have hpt : portBW KW (uW.run e) t = portBW KW (windowsOf KW (eraseDecorated P₀)) t :=
    (hag (by norm_num) (by norm_num)).2 rfl
  rw [yseg_table, localHKL_table hr _ wp _ O hwp]
  simp only [locHPKL, ifProgram_run, Program.comp_run, adaptLP_run, adaptEnv, andTP_run, wSome_run, portP_run,
    Bool.false_eq_true, ↓reduceIte, htok, hps, hpt, portBW_eq]
  by_cases hshort : (portWordAt (eraseDecorated P₀) s).length ≤ KW ∧
      (portWordAt (eraseDecorated P₀) t).length ≤ KW
  · obtain ⟨hu, hv⟩ := hshort
    simp only [hu, hv, ↓reduceIte, Option.isSome_some, Bool.and_self, Program.fanout_run, liftTwProgram_run]
    have hkey : (locKeyProgram Tb LB Gl hr KT KW).run (adaptEnv Tb LB Gl R₀ H d uW
        (e, (kind, rootAt q (CExpr.table (S := R₀.signature) l s t), v, off, st, σ))) =
        (l, portWordAt (eraseDecorated P₀) s, portWordAt (eraseDecorated P₀) t,
          (selTurns hr ((decoAlg PT DT).den (O off))).take (KT + 1), st.2.1) := by
      simp only [adaptEnv, locKeyProgram, Program.fanout_run, Program.comp_run, tNum_run, tokP_run, wGet_run, portP_run,
        Bool.false_eq_true, ↓reduceIte, htok, hps, hpt, portBW_eq, hu, hv, Option.getD_some, selTurnsProgram_run,
        denPrefixProgram_run, lC_run, lSl_run, orTP_run, constant_run, lH_run, hturns]
      rw [hB.denPrefix (O off) (hO off)]
      simp only [selTurns, List.map_take]
      rfl
    rw [Program.comp_run, adaptLP_run, hkey]
    by_cases hmem : (l, portWordAt (eraseDecorated P₀) s, portWordAt (eraseDecorated P₀) t) ∈ KLE
    · rw [locTabPL, fixedFiniteValueTableProgram_mem _ _ _ _ _ _ ?_]
      · exact localKeyL_take (fun e he => hKT _ _ e he) _ _ _ _
      · simp only [locKeysL, locKeys, List.mem_flatMap, List.mem_map, Finset.mem_toList, Finset.mem_univ,
          true_and]
        exact ⟨_, ⟨_, hmem, _, mem_listsUpTo _ (KT + 1) _ (by simp) (mem_finRange_all _), st.2.1,
          mem_permsList st.2.1, rfl⟩, st.1, st.2.2, rfl⟩
    · have hX : X.table l (portWordAt (eraseDecorated P₀) s) (portWordAt (eraseDecorated P₀) t) = none := by
        rcases hx : X.table l (portWordAt (eraseDecorated P₀) s) (portWordAt (eraseDecorated P₀) t) with _ | e
        · rfl
        · exact absurd (hKLE _ _ e hx) hmem
      rw [localKeyL_none hX, locTabPL, table_run_of_not_mem]
      intro hm
      rw [locKeysL, List.mem_flatMap] at hm
      obtain ⟨k, hk, hm2⟩ := hm
      simp only [List.mem_flatMap, List.mem_map] at hm2
      obtain ⟨_, _, _, _, hke⟩ := hm2
      have hk1 := (Prod.mk.inj hke).1
      subst hk1
      simp only [locKeys, List.mem_flatMap, List.mem_map, Prod.mk.injEq] at hk
      obtain ⟨e, he, _, _, _, _, h1, h2, h3, -⟩ := hk
      exact hmem (by rw [← h1, ← h2, ← h3]; exact he)
  · have hX : X.table l (portWordAt (eraseDecorated P₀) s) (portWordAt (eraseDecorated P₀) t) = none := by
      rcases hx : X.table l (portWordAt (eraseDecorated P₀) s) (portWordAt (eraseDecorated P₀) t) with _ | e
      · rfl
      · exact absurd (hKLEK _ (hKLE _ _ e hx)) hshort
    rw [localKeyL_none hX]
    by_cases hu : (portWordAt (eraseDecorated P₀) s).length ≤ KW <;>
      by_cases hv : (portWordAt (eraseDecorated P₀) t).length ≤ KW <;>
      simp_all

/-- **The program reads the local entries at the lifts of the probe walk** (Lemmas 13.25, 14.24 and 14.37): at the
first arm of every composite whose first arm is a closure or local coupon, at every frame and every output term, the
program is the keyed handle at the lifts at the state of the frame, when the entries of every label are listed with
port words of at most `KW` letters and at most `KT` reader slots. -/
theorem locHPKL_sub {c : CExpr R₀.signature} {P₀ : DecoProgram} {e : WEnvL Tb Gl R₀ H d}
    (htoks : e.1.1.1 = c.tokens) {y : List (Fin d)}
    (hy : e.1.2 = y) {PT : DecoProgram} {DT : DecoReading RT} {lens : List ℕ} {vals : List RT.Perms} {Ks : ℕ}
    (hB : BaseOK Tb Gl PT DT lens vals Ks e.2.2)
    {O : ℕ → (decoAlg PT DT).Sel} (hturns : ∀ off, otAt e.2.2.2.2.1 off = DecoSel.tokens (O off))
    (hO : ∀ off, NoDupRef (O off)) {wp : CExpr R₀.signature → List ℕ}
    (hwp : ∀ l s t e, X.table l (portWordAt (eraseDecorated P₀) s) (portWordAt (eraseDecorated P₀) t) = some e →
      wp (.table l s t) = readSlots e)
    {closeL localL : ℕ → Bool}
    (hKLE : ∀ l, (closeL l || localL l) = true → ∀ u v e, X.table l u v = some e → (l, u, v) ∈ KLE)
    (hKLEK : ∀ k ∈ KLE, k.2.1.length ≤ KW ∧ k.2.2.length ≤ KW)
    (hKT : ∀ l, (closeL l || localL l) = true → ∀ u v e, X.table l u v = some e → (readSlots e).length ≤ KT)
    (hag : ∀ f g q v, SubAt c 0 0 (.comp f g) q v → isLocalC closeL localL f = true → ∀ t ∈ f.tokens,
      PortsAgree KW (uW.run e) (windowsOf KW (eraseDecorated P₀)) t)
    {Sel : Type} (enc : Sel → List (Tok RT × (H × H))) (Inv : Sel → Prop) :
    ∀ f g q v, SubAt c 0 0 (.comp f g) q v → isLocalC closeL localL f = true →
      ∀ off (st : LiftSt H RT.Perms) σ, Inv σ →
        (locHPKL Tb LB Gl R₀ H d hr Pt code hrL X wt Cons lift ty lmatL KLE KT KW uW).run
            (e, (0, rootAt q f, v, off, st, enc σ)) =
          localHKL code hr hrL (eraseDecorated P₀) wp (decoAlg PT DT) Pt X O wt Cons lift ty lmatL f (yseg y v f) off
            st.1 st.2.1 st.2.2 := by
  intro f g q v hs hl off st σ _
  subst hy
  cases f with
  | table l s t =>
      exact locHPKL_run_eq Tb LB Gl R₀ H d hr Pt code hrL X wt Cons lift ty lmatL KLE KT KW uW htoks hB hturns
        hO hwp (hKLE l hl) hKLEK (hKT l hl) (SubAt.compL hs) (hag _ g q v hs hl _ (by simp [CExpr.tokens])) 0 off st
        (enc σ)
  | _ => simp [isLocalC] at hl

end LocalL

/-! ## The leaves at the lifts -/

section LeafL

variable (Tb : EvenTables M hsize Λ val) (LB : LedgerOps Λ) (Gl : List ℕ) (R₀ : RecordDatum L) (H : Type)
  [Group H] [Fintype H] [DecidableEq H] (d : ℕ) (hr : ∀ a, RT.readerCount a ≤ d) (Pt : ProbeTables M hsize Λ val)
  (code : RT.Perms ↪ Fin d) {readers : Fin R₀.letters → ℕ} (hrL : ∀ a, readers a ≤ d)
  (un : Fin RT.letters → Fin R₀.letters) (hun : ∀ x, RT.readerCount x = readers (un x))
  (X : CompressedExpansion R₀.signature) (ws : WordProgram) (wt : Λ → ℕ) (wp : CExpr R₀.signature → List ℕ)
  (Cons : H → ∀ {u v : List (Fin R₀.letters)} (e : Expr R₀.signature u v), Expr.Labels RT.Perms readers e → Prop)
  (prowL : H → ∀ {u v : List (Fin R₀.letters)} (e : Expr R₀.signature u v), Expr.Labels RT.Perms readers e →
    RT.Perms → H → ∀ tv : List (Σ a : Fin R₀.letters, Fin (readers a)), tv.map Sigma.fst = v → Fin M.blocks →
      M.PRow)
  (KLF : List (List CToken × List (Word × Word))) (NV NW KT KO KW : ℕ)
  (uW : Program (WEnvL Tb Gl R₀ H d) (List WInfo) (wenvLBits Tb LB Gl R₀ H d) wIsB)

/-- The encoding of the key of a leaf at the lifts. -/
abbrev leafKeyLBits : BitEncoding (((List CToken × List (Word × Word)) × List (Fin d) × List (Fin d) × RT.Perms ×
    SelWord RT) × (H × H)) :=
  prodBitEncoding (leafKeyBits (R := RT) d) (SymPlGH.Record.Direct.liftPairBits H)

/-- **The keys of the leaves at the lifts**: a key of a leaf, a right lift and a twist. -/
def leafKeysL : List (((List CToken × List (Word × Word)) × List (Fin d) × List (Fin d) × RT.Perms × SelWord RT) ×
    (H × H)) :=
  (leafKeys (R := RT) (d := d) KLF NV NW KT KO).flatMap fun k => (Finset.univ : Finset H).toList.flatMap fun ρ =>
    (Finset.univ : Finset H).toList.map fun s => (k, (ρ, s))

/-- **The table of the leaves at the lifts** at their keys: the column of the entry at the key, at the selected word
at the lifts of the typed selected word of the key. -/
def leafTabPL : Program (((List CToken × List (Word × Word)) × List (Fin d) × List (Fin d) × RT.Perms ×
    SelWord RT) × (H × H)) (Fin M.blocks → Pt.Entry) (leafKeyLBits H d) (pcolBits Pt LB) :=
  fixedFiniteValueTableProgram _ _ (leafKeysL H d KLF NV NW KT KO)
    (fun k col => leafKeyValL code hrL Pt X ws wt wp Cons prowL k.1.1 k.1.2.1 k.1.2.2.1 k.2.1 k.1.2.2.2.1 k.2.2
      (SymPlGH.Record.Direct.untypeSel readers un hun k.1.2.2.2.2) col)
    (fun _ => leafNone Pt wt)

/-- **The keyed handle of a leaf at the lifts as a program**: the table of the leaves at the lifts at the key of the
frame seen at the typed datum, with the right lift and the twist of the frame, where the port words of its word nodes
are short; the entry of least weight otherwise. -/
def leafHPKL : Program (LInL Tb Gl R₀ H d) (Fin M.blocks → Pt.Entry) (linLBits Tb LB Gl R₀ H d) (pcolBits Pt LB) :=
  ifProgram ((shortProgram Tb LB Gl KW).comp (adaptLP Tb LB Gl R₀ H d uW))
    ((leafTabPL LB R₀ H d Pt code hrL un hun X ws wt wp Cons prowL KLF NV NW KT KO).comp
      (((leafKeyP Tb LB Gl hr KT KO KW).comp (adaptLP Tb LB Gl R₀ H d uW)).fanout (liftTwProgram Tb LB Gl R₀ H d)))
    (constant _ (pcolBits Pt LB) fun _ => leafNone Pt wt)

variable (expK : List CToken × List (Word × Word) → Option ((Σ u v, OExpr R₀.signature u v) × List ℕ))
  (coordsK : List CToken × List (Word × Word) → List ℕ)

/-- **The table of the leaves at the lifts at key functions** (Lemma 14.37): the column of the entry at
the key functions (`leafKeyValU`) at the key, at the selected word at the lifts of the typed selected word of the key.
With key functions fixed before any word program the table is fixed before any input. -/
def leafTabPU : Program (((List CToken × List (Word × Word)) × List (Fin d) × List (Fin d) × RT.Perms ×
    SelWord RT) × (H × H)) (Fin M.blocks → Pt.Entry) (leafKeyLBits H d) (pcolBits Pt LB) :=
  fixedFiniteValueTableProgram _ _ (leafKeysL H d KLF NV NW KT KO)
    (fun k col => leafKeyValU code hrL Pt wt Cons prowL expK coordsK k.1.1 k.1.2.1 k.1.2.2.1 k.2.1 k.1.2.2.2.1 k.2.2
      (SymPlGH.Record.Direct.untypeSel readers un hun k.1.2.2.2.2) col)
    (fun _ => leafNone Pt wt)

/-- **The keyed handle of a leaf at the lifts as a program at key functions** (Lemma 14.37): the table
`leafTabPU` at the key of the frame seen at the typed datum, with the right lift and the twist of the frame, where the
port words of its word nodes are short; the entry of least weight otherwise. -/
def leafHPKU : Program (LInL Tb Gl R₀ H d) (Fin M.blocks → Pt.Entry) (linLBits Tb LB Gl R₀ H d) (pcolBits Pt LB) :=
  ifProgram ((shortProgram Tb LB Gl KW).comp (adaptLP Tb LB Gl R₀ H d uW))
    ((leafTabPU LB R₀ H d Pt code hrL un hun wt Cons prowL KLF NV NW KT KO expK coordsK).comp
      (((leafKeyP Tb LB Gl hr KT KO KW).comp (adaptLP Tb LB Gl R₀ H d uW)).fanout (liftTwProgram Tb LB Gl R₀ H d)))
    (constant _ (pcolBits Pt LB) fun _ => leafNone Pt wt)

omit [Group H] in
/-- The keyed handle program of the leaves over a word program is the program at the key functions of that word
program. -/
theorem leafHPKL_eq_U :
    leafHPKL Tb LB Gl R₀ H d hr Pt code hrL un hun X ws wt wp Cons prowL KLF NV NW KT KO KW uW =
      leafHPKU Tb LB Gl R₀ H d hr Pt code hrL un hun wt Cons prowL KLF NV NW KT KO KW uW (expOfKey X ws)
        (coordsOfKey X ws wp) := rfl

omit [Group H] [Fintype H] [DecidableEq H] in
/-- Erasing the lifts commutes with reading a record. -/
theorem recAt_map_eraseARec (recs : List (ARec R₀.Perms)) (p : ℕ) :
    recAt (recs.map (eraseARec (RT := RT) R₀)) p = eraseARec R₀ (recAt recs p) := by
  unfold recAt
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases recs[p]? <;> rfl

omit [Group H] [Fintype H] [DecidableEq H] in
/-- Erasing the lifts commutes with slicing. -/
theorem sliceAt_map_eraseARec (toks : List CToken) (recs : List (ARec R₀.Perms)) (p : ℕ) :
    sliceAt toks (recs.map (eraseARec (RT := RT) R₀)) p = sliceAt toks recs p := by
  unfold sliceAt
  rw [recAt_map_eraseARec]
  rfl

omit [Group H] in
/-- **The program reads the key of the leaf at the frame** (Lemma 14.37): on an environment at the lifts of an
expression with its tokens and records, whose windows `uW` agree at the ports of the leaf with the windows of the
short port words of at most `KW` letters of the untyped word program, on a base holding the program of the typed
datum with its slot data and oracle values without repeated references, at a leaf whose port words have at most `KW`
letters, with an output term whose tokens are those of a term without repeated references. -/
theorem leafKeyPL_run_eq {c : CExpr R₀.signature} {P₀ : DecoProgram} {d₀ : ℕ} (code₀ : R₀.Perms ↪ Fin d₀)
    {e : WEnvL Tb Gl R₀ H d} (htoks : e.1.1.1 = c.tokens)
    (hrecs : e.1.1.2 = recsOf code₀ (eraseDecorated P₀) [] c 0 0)
    {PT : DecoProgram} {DT : DecoReading RT} {lens : List ℕ} {vals : List RT.Perms} {Ks : ℕ}
    (hB : BaseOK Tb Gl PT DT lens vals Ks e.2.2)
    {O : ℕ → (decoAlg PT DT).Sel} (hturns : ∀ off, otAt e.2.2.2.2.1 off = DecoSel.tokens (O off))
    (hO : ∀ off, NoDupRef (O off)) {s : CExpr R₀.signature} {q v : ℕ} (hs : SubAt c 0 0 s q v)
    (hag : ∀ t ∈ s.tokens, PortsAgree KW (uW.run e) (windowsOf KW (eraseDecorated P₀)) t)
    (hKW : ∀ p ∈ CExpr.portWords (eraseDecorated P₀) s, p.1.length ≤ KW ∧ p.2.length ≤ KW)
    (kind off : ℕ) (st : LiftSt H RT.Perms) (σ : List (Tok RT × (H × H))) (τ : DecoSel RT RT.Perms)
    (hτ : NoDupRef τ) (hσ : σ.map Prod.fst = τ.tokens) :
    (leafKeyP Tb LB Gl hr KT KO KW).run (adaptEnv Tb LB Gl R₀ H d uW (e, (kind, rootAt q s, v, off, st, σ))) =
      (shapeKey (eraseDecorated P₀) s, yseg e.1.2 v s, oracleTurnsK hr (decoAlg PT DT) O KT s off, st.2.1,
        (DecoSel.den PT DT τ).take (KO + 1)) := by
  have hslice : sliceAt e.1.1.1 (e.1.1.2.map (eraseARec (RT := RT) R₀)) (rootAt q s) = s.tokens := by
    rw [sliceAt_map_eraseARec, htoks, hrecs]
    exact sliceAt_root code₀ _ [] c hs
  have hrec : (recAt (e.1.1.2.map (eraseARec (RT := RT) R₀)) (rootAt q s)).2.1 = nVars s := by
    rw [recAt_map_eraseARec, hrecs, recAt_root code₀ _ [] c hs]
    rfl
  have hnw : min (s.tokens.map wordInd).sum s.tokens.length = nWord s := by
    rw [Nat.min_eq_left (sum_wordInd_le _), nWord_tokens]
  have hτ' : ((List.range (nWord s)).flatMap fun i => (turnAtProgram Tb LB Gl hr KT).run
      (i, adaptEnv Tb LB Gl R₀ H d uW (e, (kind, rootAt q s, v, off, st, σ)))) =
        oracleTurnsK hr (decoAlg PT DT) O KT s off := by
    rw [oracleTurnsK_eq_flatMap]
    congr 1
    funext i
    rw [turnAtProgram_run]
    simp only [adaptEnv]
    rw [hturns, hB.denPrefix (O (off + i)) (hO (off + i))]
    simp only [selTurns, List.map_take]
    rfl
  have hden : EvenProg.denPrefix e.2.2.1.1.1 e.2.2.1.1.2.1 τ.tokens (List.range (KO + 1)) =
      (DecoSel.den PT DT τ).take (KO + 1) := hB.denPrefix τ hτ (KO + 1)
  simp only [adaptEnv, hσ] at hτ'
  simp only [leafKeyP, Program.fanout_run, erasedProgram_run, keyWordsProgram_run, turnsProgram_run, svwProgram_run, lYs_run, lYv_run,
    rNV_run, lRec_run, lProgram_run, lH_run, adaptEnv]
  have hfw : s.tokens.flatMap (tokWords KW (uW.run e)) = CExpr.portWords (eraseDecorated P₀) s := by
    rw [← flatMap_tokWords KW _ s hKW, List.flatMap_def, List.flatMap_def,
      List.map_congr_left fun t ht => tokWords_congr (hag t ht)]
  simp only [hslice, hrec, hnw, hσ, hden, hfw, hτ']
  rfl

omit [Group H] in
/-- **The program at key functions is the keyed handle at the lifts at every leaf** (Lemmas 13.25, 14.24 and 14.37):
on an environment at the lifts of an expression with its tokens and records, whose windows `uW` agree at the ports of
the leaf with the windows of the short port words of at most `KW` letters of the untyped word program, on a base
holding the program of the typed datum with its slot data and oracle values without repeated references, at a leaf
which, if it has an expansion, has a listed shape key, port words of at most `KW` letters, at most `NV` variables, at
most `NW` word nodes and an output word of at most `KO` letters, at key functions giving at the shape key of the leaf
its expansion and the coordinates of its word nodes; the output term is read through its tokens, those of a term
without repeated references, at the selected word at the lifts of that term. -/
theorem leafHPKU_run_eq {c : CExpr R₀.signature} {P₀ : DecoProgram} {d₀ : ℕ} (code₀ : R₀.Perms ↪ Fin d₀)
    {e : WEnvL Tb Gl R₀ H d} (htoks : e.1.1.1 = c.tokens)
    (hrecs : e.1.1.2 = recsOf code₀ (eraseDecorated P₀) [] c 0 0)
    {PT : DecoProgram} {DT : DecoReading RT} {lens : List ℕ} {vals : List RT.Perms} {Ks : ℕ}
    (hB : BaseOK Tb Gl PT DT lens vals Ks e.2.2)
    {O : ℕ → (decoAlg PT DT).Sel} (hturns : ∀ off, otAt e.2.2.2.2.1 off = DecoSel.tokens (O off))
    (hO : ∀ off, NoDupRef (O off))
    {s : CExpr R₀.signature} {q v : ℕ} (hs : SubAt c 0 0 s q v)
    (hexp : expK (shapeKey (eraseDecorated P₀) s) = CExpr.expandVars X (eraseDecorated P₀) s)
    (hco : coordsK (shapeKey (eraseDecorated P₀) s) = wordCoords (eraseDecorated P₀) X wp s)
    (hag : ∀ t ∈ s.tokens, PortsAgree KW (uW.run e) (windowsOf KW (eraseDecorated P₀)) t)
    (hfin : ∀ (E : Σ u v, OExpr R₀.signature u v) (ps : List ℕ),
      CExpr.expandVars X (eraseDecorated P₀) s = some (E, ps) →
      shapeKey (eraseDecorated P₀) s ∈ KLF ∧ (∀ p ∈ CExpr.portWords (eraseDecorated P₀) s, p.1.length ≤ KW ∧
        p.2.length ≤ KW) ∧ nVars s ≤ NV ∧ nWord s ≤ NW ∧ E.2.1.length ≤ KO)
    (kind off : ℕ) (st : LiftSt H RT.Perms) (σ : List (Tok RT × (H × H))) (τ : DecoSel RT RT.Perms)
    (hτ : NoDupRef τ) (hσ : σ.map Prod.fst = τ.tokens) :
    (leafHPKU Tb LB Gl R₀ H d hr Pt code hrL un hun wt Cons prowL KLF NV NW KT KO KW uW expK coordsK).run
        (e, (kind, rootAt q s, v, off, st, σ)) =
      fun col => leafHKLw code hr hrL (eraseDecorated P₀) wp (decoAlg PT DT) Pt X O wt Cons prowL KT s
        (yseg e.1.2 v s) off st.1 st.2.1 st.2.2
        (SymPlGH.Record.Direct.untypeSel readers un hun (DecoSel.den PT DT τ)) col := by
  have hsh : (shortProgram Tb LB Gl KW).run (adaptEnv Tb LB Gl R₀ H d uW (e, (kind, rootAt q s, v, off, st, σ))) = true ↔
      ∀ p ∈ CExpr.portWords (eraseDecorated P₀) s, p.1.length ≤ KW ∧ p.2.length ≤ KW := by
    rw [shortProgram_run]
    simp only [adaptEnv]
    rw [sliceAt_map_eraseARec, htoks, hrecs, sliceAt_root code₀ _ [] c hs, ← tokShort_iff KW _ s]
    exact forall₂_congr fun t ht => by rw [tokShort_congr (hag t ht)]
  rw [leafHPKU, ifProgram_run, Program.comp_run, adaptLP_run]
  by_cases hKW : ∀ p ∈ CExpr.portWords (eraseDecorated P₀) s, p.1.length ≤ KW ∧ p.2.length ≤ KW
  swap
  · have hE : CExpr.expandVars X (eraseDecorated P₀) s = none := by
      rcases hE : CExpr.expandVars X (eraseDecorated P₀) s with _ | ⟨E, ps⟩
      · rfl
      · exact absurd (hfin E ps hE).2.1 hKW
    have hneg : ¬ ((shortProgram Tb LB Gl KW).run (adaptEnv Tb LB Gl R₀ H d uW (e, (kind, rootAt q s, v, off, st, σ))) =
        true) := by
      rw [hsh]
      exact hKW
    rw [ite_eq_right hneg, constant_run]
    funext col
    exact (leafHKLw_none hE _ _ _ _ _ _ _ _ _ _ col).symm
  rw [ite_eq_left (hsh.mpr hKW), Program.comp_run, Program.fanout_run, Program.comp_run, adaptLP_run,
    leafKeyPL_run_eq Tb LB Gl R₀ H d hr KT KO KW uW code₀ htoks hrecs hB hturns hO hs hag hKW kind off st σ τ hτ hσ,
    liftTwProgram_run, leafTabPU]
  rcases hE : CExpr.expandVars X (eraseDecorated P₀) s with _ | ⟨E, ps⟩
  · have hnone : ∀ svw col, leafHKLw code hr hrL (eraseDecorated P₀) wp (decoAlg PT DT) Pt X O wt Cons prowL KT s
        (yseg e.1.2 v s) off st.1 st.2.1 st.2.2 svw col = leafNone Pt wt :=
      fun svw col => leafHKLw_none hE _ _ _ _ _ _ _ _ _ svw col
    by_cases hmem : ((shapeKey (eraseDecorated P₀) s, yseg e.1.2 v s, oracleTurnsK hr (decoAlg PT DT) O KT s off,
        st.2.1, (DecoSel.den PT DT τ).take (KO + 1)), (st.1, st.2.2)) ∈ leafKeysL H d KLF NV NW KT KO
    · rw [fixedFiniteValueTableProgram_mem _ _ _ _ _ _ hmem]
      funext col
      dsimp only
      rw [← leafHKLw_eq_leafKeyValU hr _ O KT hexp hco, hnone]
      exact (hnone _ col).symm
    · rw [table_run_of_not_mem _ _ _ _ _ _ hmem]
      funext col
      exact (hnone _ col).symm
  · obtain ⟨hKLF, -, hNV, hNW, hKO⟩ := hfin E ps hE
    have hmem : ((shapeKey (eraseDecorated P₀) s, yseg e.1.2 v s, oracleTurnsK hr (decoAlg PT DT) O KT s off,
        st.2.1, (DecoSel.den PT DT τ).take (KO + 1)), (st.1, st.2.2)) ∈ leafKeysL H d KLF NV NW KT KO := by
      simp only [leafKeysL, leafKeys, List.mem_flatMap, List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and]
      exact ⟨_, ⟨_, hKLF, _, mem_listsUpTo _ NV _ ((List.length_take_le _ _).trans hNV) (mem_finRange_all _), _,
        mem_listsUpTo _ _ _ ((length_oracleTurnsK_le hr _ O KT s off).trans (Nat.mul_le_mul_right _ hNW))
          (mem_finRange_all _), st.2.1, mem_permsList st.2.1, _,
        mem_listsUpTo _ (KO + 1) _ (List.length_take_le _ _) (mem_slotsList_all _), rfl⟩, st.1, st.2.2, rfl⟩
    rw [fixedFiniteValueTableProgram_mem _ _ _ _ _ _ hmem]
    funext col
    dsimp only
    rw [← leafHKLw_eq_leafKeyValU hr _ O KT hexp hco, SymPlGH.Record.Direct.untypeSel_take,
      leafHKLw_take (KO := KO) fun E' ps' hE' => ?_]
    obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj (hE.symm.trans hE'))
    exact hKO

omit [Group H] in
/-- **The program is the keyed handle at the lifts at every leaf** (Lemmas 13.25, 14.24 and 14.37): on an environment
at the lifts of an expression with its tokens and records, whose windows `uW` agree at the ports of the leaf with the
windows of the short port words of at most `KW` letters of the untyped word program, on a base holding the program of
the typed datum with its slot data and oracle values without repeated references, at a leaf which, if it has an
expansion, has a listed shape key, port words of at most `KW` letters, at most `NV` variables, at most `NW` word nodes
and an output word of at most `KO` letters, when the coordinates of the word nodes are read off their shapes and port
words; the output term is read through its tokens, those of a term without repeated references, at the selected word at
the lifts of that term. -/
theorem leafHPKL_run_eq {c : CExpr R₀.signature} {P₀ : DecoProgram} {d₀ : ℕ} (code₀ : R₀.Perms ↪ Fin d₀)
    {e : WEnvL Tb Gl R₀ H d} (htoks : e.1.1.1 = c.tokens)
    (hrecs : e.1.1.2 = recsOf code₀ (eraseDecorated P₀) [] c 0 0)
    {PT : DecoProgram} {DT : DecoReading RT} {lens : List ℕ} {vals : List RT.Perms} {Ks : ℕ}
    (hB : BaseOK Tb Gl PT DT lens vals Ks e.2.2)
    {O : ℕ → (decoAlg PT DT).Sel} (hturns : ∀ off, otAt e.2.2.2.2.1 off = DecoSel.tokens (O off))
    (hO : ∀ off, NoDupRef (O off))
    (hwp : ∀ a b : CExpr R₀.signature, IsWordNode a → CExpr.eraseAddr a = CExpr.eraseAddr b →
      CExpr.portWords (eraseDecorated P₀) a = CExpr.portWords (eraseDecorated P₀) b → wp a = wp b)
    {s : CExpr R₀.signature} {q v : ℕ} (hs : SubAt c 0 0 s q v)
    (hag : ∀ t ∈ s.tokens, PortsAgree KW (uW.run e) (windowsOf KW (eraseDecorated P₀)) t)
    (hfin : ∀ (E : Σ u v, OExpr R₀.signature u v) (ps : List ℕ),
      CExpr.expandVars X (eraseDecorated P₀) s = some (E, ps) →
      shapeKey (eraseDecorated P₀) s ∈ KLF ∧ (∀ p ∈ CExpr.portWords (eraseDecorated P₀) s, p.1.length ≤ KW ∧
        p.2.length ≤ KW) ∧ nVars s ≤ NV ∧ nWord s ≤ NW ∧ E.2.1.length ≤ KO)
    (kind off : ℕ) (st : LiftSt H RT.Perms) (σ : List (Tok RT × (H × H))) (τ : DecoSel RT RT.Perms)
    (hτ : NoDupRef τ) (hσ : σ.map Prod.fst = τ.tokens) :
    (leafHPKL Tb LB Gl R₀ H d hr Pt code hrL un hun X (eraseDecorated P₀) wt wp Cons prowL KLF NV NW KT KO KW uW).run
        (e, (kind, rootAt q s, v, off, st, σ)) =
      fun col => leafHKLw code hr hrL (eraseDecorated P₀) wp (decoAlg PT DT) Pt X O wt Cons prowL KT s
        (yseg e.1.2 v s) off st.1 st.2.1 st.2.2
        (SymPlGH.Record.Direct.untypeSel readers un hun (DecoSel.den PT DT τ)) col := by
  rw [leafHPKL_eq_U]
  exact leafHPKU_run_eq Tb LB Gl R₀ H d hr Pt code hrL un hun X wt wp Cons prowL KLF NV NW KT KO KW uW _ _ code₀ htoks
    hrecs hB hturns hO hs (expOfKey_shapeKey X _ s) (coordsOfKey_shapeKey X _ wp hwp s) hag hfin kind off st σ τ hτ hσ

/-- **The program is the keyed handle at the lifts at every leaf, at the typed terms at the lifts**
(Lemmas 13.25, 14.24 and 14.37): `leafHPKL_run_eq` at an output term held on its annotated tokens
(`encTyped`), the selected words
at the lifts being the typed terms over the program of the base (`liftSelTyped`). -/
theorem leafHPKL_run_eq_typed {c : CExpr R₀.signature} {P₀ : DecoProgram} {d₀ : ℕ} (code₀ : R₀.Perms ↪ Fin d₀)
    {e : WEnvL Tb Gl R₀ H d} (htoks : e.1.1.1 = c.tokens)
    (hrecs : e.1.1.2 = recsOf code₀ (eraseDecorated P₀) [] c 0 0)
    {PT : DecoProgram} {DT : DecoReading RT} {lens : List ℕ} {vals : List RT.Perms} {Ks : ℕ}
    (hB : BaseOK Tb Gl PT DT lens vals Ks e.2.2)
    {O : ℕ → (decoAlg PT DT).Sel} (hturns : ∀ off, otAt e.2.2.2.2.1 off = DecoSel.tokens (O off))
    (hO : ∀ off, NoDupRef (O off))
    (hwp : ∀ a b : CExpr R₀.signature, IsWordNode a → CExpr.eraseAddr a = CExpr.eraseAddr b →
      CExpr.portWords (eraseDecorated P₀) a = CExpr.portWords (eraseDecorated P₀) b → wp a = wp b)
    {s : CExpr R₀.signature} {q v : ℕ} (hs : SubAt c 0 0 s q v)
    (hag : ∀ t ∈ s.tokens, PortsAgree KW (uW.run e) (windowsOf KW (eraseDecorated P₀)) t)
    (hfin : ∀ (E : Σ u v, OExpr R₀.signature u v) (ps : List ℕ),
      CExpr.expandVars X (eraseDecorated P₀) s = some (E, ps) →
      shapeKey (eraseDecorated P₀) s ∈ KLF ∧ (∀ p ∈ CExpr.portWords (eraseDecorated P₀) s, p.1.length ≤ KW ∧
        p.2.length ≤ KW) ∧ nVars s ≤ NV ∧ nWord s ≤ NW ∧ E.2.1.length ≤ KO)
    (T : LiftedLetters RT R₀.letters H) (hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a)
    (act : H → RT.Perms → RT.Perms) (hunlo : ∀ l a, un (T.lo l a) = a)
    (hS : T.ActsOnSorts readers hreaders act)
    (hcons : ∀ (a : ℕ) (m : RT.Perms) (b : Bool), SelWord.letters (DecoSel.den PT DT (.ref a m b)) =
      T.word ((SelWord.letters (DecoSel.den PT DT (.ref a m b))).map un)
        (SymPlGH.Record.Direct.refLift T un PT DT a b))
    (kind off : ℕ) (st : LiftSt H RT.Perms)
    (τ : (SymPlGH.Record.Direct.liftSelTyped T readers hreaders un hun act PT DT hunlo hS hcons).Sel) :
    (leafHPKL Tb LB Gl R₀ H d hr Pt code hrL un hun X (eraseDecorated P₀) wt wp Cons prowL KLF NV NW KT KO KW uW).run
        (e, (kind, rootAt q s, v, off, st, SymPlGH.Record.Direct.encTyped T un e.2.1.2 τ.1)) =
      fun col => leafHKL code hr hrL (eraseDecorated P₀) wp (decoAlg PT DT) Pt X O wt Cons
        (SymPlGH.Record.Direct.liftSelTyped T readers hreaders un hun act PT DT hunlo hS hcons) prowL KT s
        (yseg e.1.2 v s) off st.1 st.2.1 st.2.2 τ col :=
  leafHPKL_run_eq Tb LB Gl R₀ H d hr Pt code hrL un hun X wt wp Cons prowL KLF NV NW KT KO KW uW code₀ htoks hrecs
    hB hturns hO hwp hs hag hfin kind off st _ τ.1 τ.2
    (by simp [SymPlGH.Record.Direct.encTyped, SymPlGH.Record.Direct.annTok, List.map_map, Function.comp_def])

/-- **The program reads the leaf columns at the lifts of the probe walk** (Lemmas 13.25, 14.24 and 14.37): at every
leaf, at every frame and every output term held on its annotated tokens, the program is the keyed handle at the lifts
at the state of the frame, when every leaf with an expansion has a listed shape key and the bounds of
`leafHPKL_run_eq`. -/
theorem leafHPKL_sub {c : CExpr R₀.signature} {P₀ : DecoProgram} {d₀ : ℕ} (code₀ : R₀.Perms ↪ Fin d₀)
    {e : WEnvL Tb Gl R₀ H d} (htoks : e.1.1.1 = c.tokens)
    (hrecs : e.1.1.2 = recsOf code₀ (eraseDecorated P₀) [] c 0 0)
    {y : List (Fin d)} (hy : e.1.2 = y)
    {PT : DecoProgram} {DT : DecoReading RT} {lens : List ℕ} {vals : List RT.Perms} {Ks : ℕ}
    (hB : BaseOK Tb Gl PT DT lens vals Ks e.2.2)
    {O : ℕ → (decoAlg PT DT).Sel} (hturns : ∀ off, otAt e.2.2.2.2.1 off = DecoSel.tokens (O off))
    (hO : ∀ off, NoDupRef (O off))
    (hwp : ∀ a b : CExpr R₀.signature, IsWordNode a → CExpr.eraseAddr a = CExpr.eraseAddr b →
      CExpr.portWords (eraseDecorated P₀) a = CExpr.portWords (eraseDecorated P₀) b → wp a = wp b)
    {leafL : ℕ → Bool}
    (hag : ∀ s q v, SubAt c 0 0 s q v → isLeafC leafL s = true → ∀ t ∈ s.tokens,
      PortsAgree KW (uW.run e) (windowsOf KW (eraseDecorated P₀)) t)
    (hfin : ∀ (s : CExpr R₀.signature) (q v : ℕ), SubAt c 0 0 s q v → isLeafC leafL s = true →
      ∀ (E : Σ u v, OExpr R₀.signature u v) (ps : List ℕ),
      CExpr.expandVars X (eraseDecorated P₀) s = some (E, ps) →
      shapeKey (eraseDecorated P₀) s ∈ KLF ∧ (∀ p ∈ CExpr.portWords (eraseDecorated P₀) s, p.1.length ≤ KW ∧
        p.2.length ≤ KW) ∧ nVars s ≤ NV ∧ nWord s ≤ NW ∧ E.2.1.length ≤ KO)
    (T : LiftedLetters RT R₀.letters H) (hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a)
    (act : H → RT.Perms → RT.Perms) (hunlo : ∀ l a, un (T.lo l a) = a)
    (hS : T.ActsOnSorts readers hreaders act)
    (hcons : ∀ (a : ℕ) (m : RT.Perms) (b : Bool), SelWord.letters (DecoSel.den PT DT (.ref a m b)) =
      T.word ((SelWord.letters (DecoSel.den PT DT (.ref a m b))).map un)
        (SymPlGH.Record.Direct.refLift T un PT DT a b))
    (Inv : (SymPlGH.Record.Direct.liftSelTyped T readers hreaders un hun act PT DT hunlo hS hcons).Sel → Prop) :
    ∀ s q v, SubAt c 0 0 s q v → isLeafC leafL s = true → ∀ off (st : LiftSt H RT.Perms) σ, Inv σ →
      (leafHPKL Tb LB Gl R₀ H d hr Pt code hrL un hun X (eraseDecorated P₀) wt wp Cons prowL KLF NV NW KT KO KW
          uW).run (e, (0, rootAt q s, v, off, st, SymPlGH.Record.Direct.encTyped T un e.2.1.2 σ.1)) =
        fun col => leafHKL code hr hrL (eraseDecorated P₀) wp (decoAlg PT DT) Pt X O wt Cons
          (SymPlGH.Record.Direct.liftSelTyped T readers hreaders un hun act PT DT hunlo hS hcons) prowL KT s
          (yseg y v s) off st.1 st.2.1 st.2.2 σ col := by
  intro s q v hs hl off st σ _
  subst hy
  exact leafHPKL_run_eq_typed Tb LB Gl R₀ H d hr Pt code hrL un hun X wt wp Cons prowL KLF NV NW KT KO KW uW code₀
    htoks hrecs hB hturns hO hwp hs (hag s q v hs hl) (hfin s q v hs hl) T hreaders act hunlo hS hcons 0 off st σ

/-- **The program at key functions is the keyed handle at the lifts at every leaf, at the typed terms at the lifts**
(Lemmas 13.25, 14.24 and 14.37): `leafHPKU_run_eq` at an output term held on its annotated tokens
(`encTyped`), the selected words
at the lifts being the typed terms over the program of the base (`liftSelTyped`). -/
theorem leafHPKU_run_eq_typed {c : CExpr R₀.signature} {P₀ : DecoProgram} {d₀ : ℕ} (code₀ : R₀.Perms ↪ Fin d₀)
    {e : WEnvL Tb Gl R₀ H d} (htoks : e.1.1.1 = c.tokens)
    (hrecs : e.1.1.2 = recsOf code₀ (eraseDecorated P₀) [] c 0 0)
    {PT : DecoProgram} {DT : DecoReading RT} {lens : List ℕ} {vals : List RT.Perms} {Ks : ℕ}
    (hB : BaseOK Tb Gl PT DT lens vals Ks e.2.2)
    {O : ℕ → (decoAlg PT DT).Sel} (hturns : ∀ off, otAt e.2.2.2.2.1 off = DecoSel.tokens (O off))
    (hO : ∀ off, NoDupRef (O off))
    {s : CExpr R₀.signature} {q v : ℕ} (hs : SubAt c 0 0 s q v)
    (hexp : expK (shapeKey (eraseDecorated P₀) s) = CExpr.expandVars X (eraseDecorated P₀) s)
    (hco : coordsK (shapeKey (eraseDecorated P₀) s) = wordCoords (eraseDecorated P₀) X wp s)
    (hag : ∀ t ∈ s.tokens, PortsAgree KW (uW.run e) (windowsOf KW (eraseDecorated P₀)) t)
    (hfin : ∀ (E : Σ u v, OExpr R₀.signature u v) (ps : List ℕ),
      CExpr.expandVars X (eraseDecorated P₀) s = some (E, ps) →
      shapeKey (eraseDecorated P₀) s ∈ KLF ∧ (∀ p ∈ CExpr.portWords (eraseDecorated P₀) s, p.1.length ≤ KW ∧
        p.2.length ≤ KW) ∧ nVars s ≤ NV ∧ nWord s ≤ NW ∧ E.2.1.length ≤ KO)
    (T : LiftedLetters RT R₀.letters H) (hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a)
    (act : H → RT.Perms → RT.Perms) (hunlo : ∀ l a, un (T.lo l a) = a)
    (hS : T.ActsOnSorts readers hreaders act)
    (hcons : ∀ (a : ℕ) (m : RT.Perms) (b : Bool), SelWord.letters (DecoSel.den PT DT (.ref a m b)) =
      T.word ((SelWord.letters (DecoSel.den PT DT (.ref a m b))).map un)
        (SymPlGH.Record.Direct.refLift T un PT DT a b))
    (kind off : ℕ) (st : LiftSt H RT.Perms)
    (τ : (SymPlGH.Record.Direct.liftSelTyped T readers hreaders un hun act PT DT hunlo hS hcons).Sel) :
    (leafHPKU Tb LB Gl R₀ H d hr Pt code hrL un hun wt Cons prowL KLF NV NW KT KO KW uW expK coordsK).run
        (e, (kind, rootAt q s, v, off, st, SymPlGH.Record.Direct.encTyped T un e.2.1.2 τ.1)) =
      fun col => leafHKL code hr hrL (eraseDecorated P₀) wp (decoAlg PT DT) Pt X O wt Cons
        (SymPlGH.Record.Direct.liftSelTyped T readers hreaders un hun act PT DT hunlo hS hcons) prowL KT s
        (yseg e.1.2 v s) off st.1 st.2.1 st.2.2 τ col :=
  leafHPKU_run_eq Tb LB Gl R₀ H d hr Pt code hrL un hun X wt wp Cons prowL KLF NV NW KT KO KW uW expK coordsK code₀
    htoks hrecs hB hturns hO hs hexp hco hag hfin kind off st _ τ.1 τ.2
    (by simp [SymPlGH.Record.Direct.encTyped, SymPlGH.Record.Direct.annTok, List.map_map, Function.comp_def])

/-- **The program at key functions reads the leaf columns at the lifts of the probe walk**
(Lemmas 10.2, 14.24 and 14.37): at key functions giving at every shape key over the untyped word
program its expansion and the coordinates of
its word nodes, at every leaf, at every frame and every output term held on its annotated tokens, the program is the
keyed handle at the lifts at the state of the frame, when every leaf with an expansion has a listed shape key and the
bounds of `leafHPKU_run_eq`. -/
theorem leafHPKU_sub {c : CExpr R₀.signature} {P₀ : DecoProgram} {d₀ : ℕ} (code₀ : R₀.Perms ↪ Fin d₀)
    {e : WEnvL Tb Gl R₀ H d} (htoks : e.1.1.1 = c.tokens)
    (hrecs : e.1.1.2 = recsOf code₀ (eraseDecorated P₀) [] c 0 0)
    {y : List (Fin d)} (hy : e.1.2 = y)
    {PT : DecoProgram} {DT : DecoReading RT} {lens : List ℕ} {vals : List RT.Perms} {Ks : ℕ}
    (hB : BaseOK Tb Gl PT DT lens vals Ks e.2.2)
    {O : ℕ → (decoAlg PT DT).Sel} (hturns : ∀ off, otAt e.2.2.2.2.1 off = DecoSel.tokens (O off))
    (hO : ∀ off, NoDupRef (O off))
    (hexp : ∀ s : CExpr R₀.signature,
      expK (shapeKey (eraseDecorated P₀) s) = CExpr.expandVars X (eraseDecorated P₀) s)
    (hco : ∀ s : CExpr R₀.signature, coordsK (shapeKey (eraseDecorated P₀) s) = wordCoords (eraseDecorated P₀) X wp s)
    {leafL : ℕ → Bool}
    (hag : ∀ s q v, SubAt c 0 0 s q v → isLeafC leafL s = true → ∀ t ∈ s.tokens,
      PortsAgree KW (uW.run e) (windowsOf KW (eraseDecorated P₀)) t)
    (hfin : ∀ (s : CExpr R₀.signature) (q v : ℕ), SubAt c 0 0 s q v → isLeafC leafL s = true →
      ∀ (E : Σ u v, OExpr R₀.signature u v) (ps : List ℕ),
      CExpr.expandVars X (eraseDecorated P₀) s = some (E, ps) →
      shapeKey (eraseDecorated P₀) s ∈ KLF ∧ (∀ p ∈ CExpr.portWords (eraseDecorated P₀) s, p.1.length ≤ KW ∧
        p.2.length ≤ KW) ∧ nVars s ≤ NV ∧ nWord s ≤ NW ∧ E.2.1.length ≤ KO)
    (T : LiftedLetters RT R₀.letters H) (hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a)
    (act : H → RT.Perms → RT.Perms) (hunlo : ∀ l a, un (T.lo l a) = a)
    (hS : T.ActsOnSorts readers hreaders act)
    (hcons : ∀ (a : ℕ) (m : RT.Perms) (b : Bool), SelWord.letters (DecoSel.den PT DT (.ref a m b)) =
      T.word ((SelWord.letters (DecoSel.den PT DT (.ref a m b))).map un)
        (SymPlGH.Record.Direct.refLift T un PT DT a b))
    (Inv : (SymPlGH.Record.Direct.liftSelTyped T readers hreaders un hun act PT DT hunlo hS hcons).Sel → Prop) :
    ∀ s q v, SubAt c 0 0 s q v → isLeafC leafL s = true → ∀ off (st : LiftSt H RT.Perms) σ, Inv σ →
      (leafHPKU Tb LB Gl R₀ H d hr Pt code hrL un hun wt Cons prowL KLF NV NW KT KO KW uW expK
          coordsK).run (e, (0, rootAt q s, v, off, st, SymPlGH.Record.Direct.encTyped T un e.2.1.2 σ.1)) =
        fun col => leafHKL code hr hrL (eraseDecorated P₀) wp (decoAlg PT DT) Pt X O wt Cons
          (SymPlGH.Record.Direct.liftSelTyped T readers hreaders un hun act PT DT hunlo hS hcons) prowL KT s
          (yseg y v s) off st.1 st.2.1 st.2.2 σ col := by
  intro s q v hs hl off st σ _
  subst hy
  exact leafHPKU_run_eq_typed Tb LB Gl R₀ H d hr Pt code hrL un hun X wt wp Cons prowL KLF NV NW KT KO KW uW expK
    coordsK code₀ htoks hrecs hB hturns hO hs (hexp s) (hco s) (hag s q v hs hl) (hfin s q v hs hl) T hreaders act
    hunlo hS hcons 0 off st σ

end LeafL

end EvenProg

end SymPlGH.Evaluation.Odd.Record
