module

public import SymPlGH.Paper.Section14RecordPlusEntryProgram
public import SymPlGH.Even.Direct.RouteEntry.RouteEntryAt
public import SymPlGH.Even.Direct.RecordBankLedgers

/-!
# The entry program of the table through the walk at the lifts (Lemma 14.37)

The entry program of the table of the expansion `D⁺` of the closed record of an input is the program of an entry at a
typed datum (`tdEntryP`), gated by its domain and by the test of the carried positions (`gatedEntryP`), read on the
numbers at the positions (`plusEntryP`). Its environment (`plusEnvInP`) reads off the input the expression `D⁺` with
its decorated program, from a program printing the outcome of the run and a program of the expansion and decoration of
a closed record, and the base of the walk.

* `plusEnvInP`, `plusEnvInP_run`: the environment of an entry as a program;
* `PlusEntryLedger`: the programs and facts of an entry on one ledger, for the expressions of the inputs
  (`TDEntryLedger`), with the record of the expansion;
* `PlusEntryLedger.value`: the gated entry has the marginal of the record of the expansion as its value;
* `PlusEntryLedger.entry_value`: the entry program on the numbers has the table `F` as its value;
* `Lemma14_23LedgerWith`, `lemma14_20And23With_of_ledger`: Lemma 14.37 from the facts of Lemma 14.34 and the programs
  and facts of an entry on every ledger whose values contain a finite set of nonzero factors.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen
open SymPlGH.Evaluation.Summation SymPlGH.UnitEquation SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record
open SymPlGH.Record SymPlGH.Core SymPlGH.Bridge
open SymPlGH.Record.Direct.CompileProg (NB BB PB)
open SymPlGH.Evaluation.Odd.Record.EvenProg (LedgerOps Tok WEnvL wenvLBits WFrame wgFrBits LiftSt liftStBits colBits
  WRes wgRsBits TDBase tdBaseBits envLInBits)
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators

attribute [local instance] SymPlGH.Evaluation.Odd.Record.Expr.labelsFintype

/-! ## The environment of an entry -/

section Env

variable {L : ExactFieldPresentation} {RT : RecordDatum L} {laws : RT.Laws} {M : MoritaLines RT laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} (Tb : EvenTables M hsize Λ val)
  (LB : LedgerOps Λ) (Gl : List ℕ) {R₀ : RecordDatum L} {d : ℕ} {Ctx : Type} (cb : BitEncoding Ctx)

/-- **The environment of an entry as a program**: the expression and its decorated program read off the input, the
tuple, and the base of the walk. -/
def plusEnvInP (exprDecoP : Program Ctx (CExpr R₀.signature × DecoProgram) cb
      (prodBitEncoding compressBits decoProgramBits))
    (BaseP : Program (Ctx × List (Fin d)) (TDBase Tb Gl) (prodBitEncoding cb (listBitEncoding (finBitEncoding d)))
      (tdBaseBits Tb LB Gl)) :
    Program (Ctx × List (Fin d)) (((CExpr R₀.signature × DecoProgram) × List (Fin d)) × TDBase Tb Gl)
      (prodBitEncoding cb (listBitEncoding (finBitEncoding d))) (envLInBits Tb LB Gl (R₀ := R₀) (d := d)) :=
  ((exprDecoP.comp (projectFirst _ _)).fanout (projectSecond _ _)).fanout BaseP

theorem plusEnvInP_run (exprDecoP : Program Ctx (CExpr R₀.signature × DecoProgram) cb
      (prodBitEncoding compressBits decoProgramBits))
    (BaseP : Program (Ctx × List (Fin d)) (TDBase Tb Gl) (prodBitEncoding cb (listBitEncoding (finBitEncoding d)))
      (tdBaseBits Tb LB Gl)) (x : Ctx) (y : List (Fin d)) :
    (plusEnvInP Tb LB Gl cb exprDecoP BaseP).run (x, y) = ((exprDecoP.run x, y), BaseP.run (x, y)) := by
  simp only [plusEnvInP, Program.fanout_run, Program.comp_run, projectFirst_run, projectSecond_run]

/-- The expression of an input, from the program of the expression with its decorated program. -/
def plusExprP (exprDecoP : Program Ctx (CExpr R₀.signature × DecoProgram) cb
      (prodBitEncoding compressBits decoProgramBits)) : Program Ctx (CExpr R₀.signature) cb compressBits :=
  (projectFirst _ _).comp exprDecoP

@[simp] theorem plusExprP_run (exprDecoP : Program Ctx (CExpr R₀.signature × DecoProgram) cb
      (prodBitEncoding compressBits decoProgramBits)) (x : Ctx) :
    (plusExprP cb exprDecoP).run x = (exprDecoP.run x).1 := by
  simp only [plusExprP, Program.comp_run, projectFirst_run]

end Env

/-! ## The programs and facts of an entry on one ledger -/

/-- **The programs and facts of an entry of the table on one ledger**: a typed datum `RT` with its lifted letters
over the datum of the expansion and the record `recOf` of a closed expression on its lists, whose record on tuples is
that of the expansion; the lines, the tables of the ledger, the programs of the walk at the lifts, of the environment
(the expression with its decorated program, `exprDecoP`, and the base, `BaseP`), of the domain and of the test of the
carried positions; and the facts of the entry at the expressions `cOf x` over the programs `wsOf x`
(`TDEntryLedger`). -/
structure PlusEntryLedger (Q : PlusData) {Ctx : Type} (cb : BitEncoding Ctx) (wsOf : Ctx → WordProgram)
    (cOf : Ctx → CExpr Q.R.signature) (Γ : Type) [CommGroup Γ] [Fintype (CommGroup.torsion Γ)] (k : ℕ)
    (val : ScalarLedger Γ k →* Q.L.Kˣ) : Type 1 where
  RT : RecordDatum Q.L
  laws : RT.Laws
  H : Type
  [group : Group H]
  [fintype : Fintype H]
  [decEq : DecidableEq H]
  T : LiftedLetters RT Q.R.letters H
  hreaders : ∀ l a, RT.readerCount (T.lo l a) = Q.readers a
  code : RT.Perms ↪ Fin Q.labels
  recOf : ∀ E : OExpr Q.R.signature [] [], SymPlGH.Evaluation.Odd.Record.Expr.Labels RT.Perms Q.readers E → Q.L.K
  hrec : ∀ E : OExpr Q.R.signature [] [],
    SymPlGH.Evaluation.Odd.Record.Expr.tupleRecord code (recOf E) =
      SymPlGH.Evaluation.Odd.Record.Expr.tupleRecord Q.code (Q.recOf E)
  M : MoritaLines RT laws
  hsize : ∀ b, 0 < M.size b
  Tb : EvenTables M hsize (ScalarLedger Γ k) val
  Gl : List ℕ
  un : Fin RT.letters → Fin Q.R.letters
  hun : ∀ x, RT.readerCount x = Q.readers (un x)
  act : H → RT.Perms → RT.Perms
  leafRP : Program (WEnvL Tb Gl Q.R H Q.labels × WFrame (LiftSt H RT.Perms) (List (Tok RT × (H × H))))
    (WRes (Fin M.blocks → Tb.Entry) (List (Tok RT × (H × H))))
    (prodBitEncoding (wenvLBits Tb (EvenProg.scalarLedgerOps Γ k) Gl Q.R H Q.labels)
      (wgFrBits (liftStBits RT H) (aToksBits RT H)))
    (wgRsBits (aToksBits RT H) Tb (EvenProg.scalarLedgerOps Γ k))
  leafOP : Program (WEnvL Tb Gl Q.R H Q.labels × WFrame (LiftSt H RT.Perms) (List (Tok RT × (H × H))))
    (WRes (Fin M.blocks → Tb.Entry) (List (Tok RT × (H × H))))
    (prodBitEncoding (wenvLBits Tb (EvenProg.scalarLedgerOps Γ k) Gl Q.R H Q.labels)
      (wgFrBits (liftStBits RT H) (aToksBits RT H)))
    (wgRsBits (aToksBits RT H) Tb (EvenProg.scalarLedgerOps Γ k))
  islandColP : Program (WEnvL Tb Gl Q.R H Q.labels × (WFrame (LiftSt H RT.Perms) (List (Tok RT × (H × H))) ×
      List (Tok RT × (H × H)))) (Fin M.blocks → Tb.Entry)
    (prodBitEncoding (wenvLBits Tb (EvenProg.scalarLedgerOps Γ k) Gl Q.R H Q.labels)
      (prodBitEncoding (wgFrBits (liftStBits RT H) (aToksBits RT H)) (aToksBits RT H)))
    (colBits Tb (EvenProg.scalarLedgerOps Γ k))
  islandTokProgram : Program (List CToken) Bool (listBitEncoding ctokenBits) BB
  carriesC : Fin Q.R.signature.coupons → Bool
  exprDecoP : Program Ctx (CExpr Q.R.signature × DecoProgram) cb (prodBitEncoding compressBits decoProgramBits)
  BaseP : Program (Ctx × List (Fin Q.labels)) (TDBase Tb Gl)
    (prodBitEncoding cb (listBitEncoding (finBitEncoding Q.labels))) (tdBaseBits Tb (EvenProg.scalarLedgerOps Γ k) Gl)
  hexpr : ∀ x, (exprDecoP.run x).1 = cOf x
  domP : Program (Ctx × List (Fin Q.labels)) Bool (prodBitEncoding cb (listBitEncoding (finBitEncoding Q.labels))) BB
  zstarProgram : Program (Ctx × List (Fin Q.labels)) Bool (prodBitEncoding cb (listBitEncoding (finBitEncoding Q.labels)))
    BB
  letterP : Program (ℕ × Bool) ℕ PB NB
  letter_run : ∀ x, letterP.run x = (Q.X.letterOf x).val
  d₀ : ℕ
  code₀ : Q.R.Perms ↪ Fin d₀
  mvProgram : ATokMoveEP T Q.readers hreaders un hun act (wenvLBits Tb (EvenProg.scalarLedgerOps Γ k) Gl Q.R H Q.labels)
  Cw : ℕ
  ew : ℕ
  c₀ : Fin M.blocks
  ledger : TDEntryLedger Tb (EvenProg.scalarLedgerOps Γ k) Gl Q.R H Q.labels T Q.readers hreaders un hun act leafRP
    leafOP islandColP islandTokProgram carriesC cb
    (plusEnvInP Tb (EvenProg.scalarLedgerOps Γ k) Gl cb exprDecoP BaseP) domP zstarProgram Q.X letterP letter_run code
    code₀ mvProgram Cw ew c₀ Q.readers_le wsOf cOf recOf

attribute [instance] PlusEntryLedger.group PlusEntryLedger.fintype PlusEntryLedger.decEq

namespace PlusEntryLedger

variable {Q : PlusData} {Ctx : Type} {cb : BitEncoding Ctx} {wsOf : Ctx → WordProgram}
  {cOf : Ctx → CExpr Q.R.signature} {Γ : Type} [CommGroup Γ] [Fintype (CommGroup.torsion Γ)] {k : ℕ}
  {val : ScalarLedger Γ k →* Q.L.Kˣ}

/-- **The entry on the labels**: the program of an entry at the typed datum, gated by the domain and the test of the
carried positions. -/
def entryL (G : PlusEntryLedger Q cb wsOf cOf Γ k val) :
    Program (RecordEntryQuery Ctx Q.labels) (Option (ScalarLedger Γ k)) (recordEntryQueryBits cb)
      (optionBitEncoding (scalarLedgerBits Γ k)) :=
  gatedEntryP G.domP G.zstarProgram (tdEntryP G.Tb (EvenProg.scalarLedgerOps Γ k) G.Gl Q.R G.H Q.labels G.T Q.readers
    G.hreaders G.un G.hun G.act G.leafRP G.leafOP G.islandColP G.islandTokProgram G.carriesC G.mvProgram cb
    (plusEnvInP G.Tb (EvenProg.scalarLedgerOps Γ k) G.Gl cb G.exprDecoP G.BaseP) G.domP Q.X G.letterP G.letter_run
    G.code G.code₀ G.Cw G.ew G.c₀)

/-- **The entry on the labels has the marginal of the record of the expansion as its value** at every tuple of the
listed coordinates of the closed expansion of the expression of every input (`TDEntryLedger.value`). -/
theorem value (G : PlusEntryLedger Q cb wsOf cOf Γ k val) (x : Ctx) {E : OExpr Q.R.signature [] []} {ps : List ℕ}
    (hE : CExpr.expandVars Q.X (wsOf x) (cOf x) = some (⟨[], [], E⟩, ps)) (z : Fin ps.length → Fin Q.labels) :
    (G.entryL.run (x, List.ofFn z)).elim 0 (fun g => ((val g : Q.L.Kˣ) : Q.L.K)) =
      marginal (CExpr.selectOf Q.X (wsOf x) hE)
        (SymPlGH.Evaluation.Odd.Record.Expr.tupleRecord Q.code (Q.recOf E)) z := by
  rw [← G.hrec E]
  exact G.ledger.value x hE z

/-- **The entry on the numbers.** -/
def entry (G : PlusEntryLedger Q cb wsOf cOf Γ k val) (default : Fin Q.labels) :
    Program (RecordEntryQuery Ctx Q.numbers) (Option (ScalarLedger Γ k)) (recordEntryQueryBits cb)
      (optionBitEncoding (scalarLedgerBits Γ k)) :=
  plusEntryP Q cb (plusExprP cb G.exprDecoP) G.entryL default

/-- **The entry on the numbers has the table as its value** (Lemma 14.37): at every input whose expression has a
closed expansion, and every tuple of numbers at its positions, the value of the entry is `F`. -/
theorem entry_value (G : PlusEntryLedger Q cb wsOf cOf Γ k val) (default : Fin Q.labels) (x : Ctx)
    {E : OExpr Q.R.signature [] []} {ps : List ℕ}
    (hE : CExpr.expandVars Q.X (wsOf x) (cOf x) = some (⟨[], [], E⟩, ps))
    (z : Fin (∑ j : Fin ps.length, Q.width (cOf x) j) → Fin Q.numbers) :
    Q.ι (probeCoordinateValue val ((G.entry default).run (x, List.ofFn z))) = Q.F (wsOf x) (cOf x) hE z := by
  have hc : (plusExprP cb G.exprDecoP).run x = cOf x := by rw [plusExprP_run, G.hexpr]
  have key : ∀ (c : CExpr Q.R.signature) (hc : (plusExprP cb G.exprDecoP).run x = c)
      (hE : CExpr.expandVars Q.X (wsOf x) c = some (⟨[], [], E⟩, ps))
      (z : Fin (∑ j : Fin ps.length, Q.width c j) → Fin Q.numbers)
      (hv : ∀ z' : Fin ps.length → Fin Q.labels,
        (G.entryL.run (x, List.ofFn z')).elim 0 (fun g => ((val g : Q.L.Kˣ) : Q.L.K)) =
          marginal (CExpr.selectOf Q.X (wsOf x) hE)
            (SymPlGH.Evaluation.Odd.Record.Expr.tupleRecord Q.code (Q.recOf E)) z'),
      Q.ι (probeCoordinateValue val ((G.entry default).run (x, List.ofFn z))) = Q.F (wsOf x) c hE z := by
    intro c hc hE z hv
    subst hc
    exact plusEntryP_value Q cb (plusExprP cb G.exprDecoP) G.entryL default val (wsOf x) x hE hv z
  exact key (cOf x) hc hE z (G.value x hE)

end PlusEntryLedger

/-! ## The expression of an input from the outcome of the run -/

section Outcome

variable {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} (D : FramedProductData P R) (Q : PlusData)

/-- **The expansion of a closed record with its decorated program is computed in polynomial time** from the encoding
of the outcome of the run: a program on the outcomes whose expression at every outcome `(r, root)` of the run is the
expression `(plus Q Cat K r).2` of the expansion. The fact is stated at the outcomes of the run only: on an arbitrary
record a node of the expressions may be used twice below the root, and the expansion may then be exponentially larger
than the record. -/
def PlusDecoProgramWith (plus : ∀ P : PlusData, PlusCatalogue P → RecordKit → Record → WordProgram × CExpr P.R.signature)
    (Cat : PlusCatalogue Q) (K : RecordKit) (run : Input D → RecordRun) (recordBits : BitEncoding Record) : Prop :=
  ∃ plusDecoP : Program (Option (Record × ℕ)) (CExpr Q.R.signature × DecoProgram)
      (optionBitEncoding (prodBitEncoding recordBits natBitEncoding)) (prodBitEncoding compressBits decoProgramBits),
    ∀ x r root, (run x).outcome = some (r, root) → (plusDecoP.run (some (r, root))).1 = (plus Q Cat K r).2

/-- **The expression of an input with its decorated program** as a program: the outcome of the run, expanded. -/
def plusOutcomeP (recordBits : BitEncoding Record)
    (outP : Program (Input D) (Option (Record × ℕ)) (InputBits D)
      (optionBitEncoding (prodBitEncoding recordBits natBitEncoding)))
    (plusDecoP : Program (Option (Record × ℕ)) (CExpr Q.R.signature × DecoProgram)
      (optionBitEncoding (prodBitEncoding recordBits natBitEncoding)) (prodBitEncoding compressBits decoProgramBits)) :
    Program (Input D) (CExpr Q.R.signature × DecoProgram) (InputBits D)
      (prodBitEncoding compressBits decoProgramBits) :=
  plusDecoP.comp outP

theorem plusOutcomeP_run (recordBits : BitEncoding Record)
    (outP : Program (Input D) (Option (Record × ℕ)) (InputBits D)
      (optionBitEncoding (prodBitEncoding recordBits natBitEncoding)))
    (plusDecoP : Program (Option (Record × ℕ)) (CExpr Q.R.signature × DecoProgram)
      (optionBitEncoding (prodBitEncoding recordBits natBitEncoding)) (prodBitEncoding compressBits decoProgramBits))
    (x : Input D) : (plusOutcomeP D Q recordBits outP plusDecoP).run x = plusDecoP.run (outP.run x) := by
  simp only [plusOutcomeP, Program.comp_run]

/-- **The expression of every input is computed in polynomial time** from a program printing the outcome of the run
and a program of the expansion of the outcomes: a program of the expression with its decorated program whose
expression is that of the expansion of the closed record of every outcome. -/
theorem exists_plusOutcomeP (plus : ∀ P : PlusData, PlusCatalogue P → RecordKit → Record → WordProgram × CExpr P.R.signature)
    (Cat : PlusCatalogue Q) (K : RecordKit) (run : Input D → RecordRun) (recordBits : BitEncoding Record)
    (hrun : RunOutcomeProgram D run recordBits) (hplus : PlusDecoProgramWith D Q plus Cat K run recordBits) :
    ∃ exprDecoP : Program (Input D) (CExpr Q.R.signature × DecoProgram) (InputBits D)
        (prodBitEncoding compressBits decoProgramBits),
      ∀ x r root, (run x).outcome = some (r, root) → (exprDecoP.run x).1 = (plus Q Cat K r).2 := by
  obtain ⟨outP, hout⟩ := hrun
  obtain ⟨plusDecoP, hp⟩ := hplus
  refine ⟨plusOutcomeP D Q recordBits outP plusDecoP, fun x r root h => ?_⟩
  rw [plusOutcomeP_run, hout, h, hp x r root h]

end Outcome

/-! ## Lemma 14.37 from the facts of an entry on every covering ledger -/

/-- **The facts of Lemma 14.34 with the programs and facts of an entry on every covering ledger** for an expansion
`plus` of records, in the setting of Lemma 14.37: the statement of `Lemma14_20With` at a kit, a run and the data of the
expansion, with at least one label, and a finite set of nonzero factors such that on every ledger whose values contain
them the programs and facts of an entry hold for the expansions of the outcomes of the run (`PlusEntryLedger` at
programs `wsOf`, expressions `cOf` that are the expansion of the closed record of every outcome). -/
def Lemma14_23LedgerWith (plus : ∀ P : PlusData, PlusCatalogue P → RecordKit → Record → WordProgram × CExpr P.R.signature) : Prop :=
  ∀ {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} {D : FramedProductData P R} {period : ℕ}
    (C : FramedCyclicPresentation D period),
    FramedCyclicPresentation.IsEvenDatum D period → C.HasFiniteRawType → D.ConjugationRoots →
    ∃ (K : RecordKit) (m : ℕ) (run : Input D → RecordRun) (Q : PlusData) (Cat : PlusCatalogue Q) (a b : ℕ),
      (∀ x, (run x).outcome = none → value D x = 0) ∧
      (∀ x r root, (run x).outcome = some (r, root) →
        r.IsClosed root ∧ value D x = (n : ℂ) ^ r.q * r.closedValue K root) ∧
      (∀ x r root, (run x).outcome = some (r, root) →
        ∃ (E : SymPlGH.Evaluation.Odd.Record.Expr Q.R.signature [] []) (ps : List ℕ)
          (h : CExpr.expandVars Q.X (plus Q Cat K r).1 (plus Q Cat K r).2 = some (⟨[], [], E⟩, ps)),
          (∑ j : Fin ps.length, Q.width (plus Q Cat K r).2 j) =
            Q.runs (plus Q Cat K r).2 + Q.leaves (plus Q Cat K r).2 * Q.numbers ∧
          Q.runs (plus Q Cat K r).2 + Q.leaves (plus Q Cat K r).2 * Q.numbers ≤ a * (gsize D x + 1) ^ b ∧
          r.cplus K m ≠ 0 ∧ r.closedValue K root = r.cplus K m * ∑ z, Q.F (plus Q Cat K r).1 (plus Q Cat K r).2 h z) ∧
      0 < Q.labels ∧
      ∃ (wsOf : Input D → WordProgram) (cOf : Input D → CExpr Q.R.signature),
        (∀ x r root, (run x).outcome = some (r, root) → wsOf x = (plus Q Cat K r).1 ∧ cOf x = (plus Q Cat K r).2) ∧
        ∃ (Fs : Set Q.L.K), Fs.Finite ∧ (0 : Q.L.K) ∉ Fs ∧
          ∀ (Γ : Type) [CommGroup Γ] [Fintype (CommGroup.torsion Γ)] (k : ℕ) (val : ScalarLedger Γ k →* Q.L.Kˣ),
            (∀ c ∈ Fs, ∃ g, ((val g : Q.L.Kˣ) : Q.L.K) = c) →
              Nonempty (PlusEntryLedger Q (InputBits D) wsOf cOf Γ k val)

/-- **Lemma 14.37 from the facts of an entry on every covering ledger** (with Lemma 14.34): the finitely many factors
are values of one faithful S-unit ledger (`exists_sUnitLedger_of_finite`); the entry on that ledger read on the
numbers (`PlusEntryLedger.entry`) has the table `F` as its value (`PlusEntryLedger.entry_value`). -/
theorem lemma14_20And23With_of_ledger (plus : ∀ P : PlusData, PlusCatalogue P → RecordKit → Record → WordProgram × CExpr P.R.signature)
    (h : Lemma14_23LedgerWith plus) : Lemma14_20And23With plus := by
  intro n P R D period C even raw roots
  obtain ⟨K, m, run, Q, Cat, a, b, hzero, hval, h20, hpos, wsOf, cOf, hwc, Fs, hFs, h0, hled⟩ := h C even raw roots
  obtain ⟨units, hunits, Γ, _, _, k, emb, hinj, hcover⟩ := exists_sUnitLedger_of_finite Q.L.K Fs hFs h0
  obtain ⟨G⟩ := hled Γ k ((units.unit Q.L.K).subtype.comp emb) fun c hc => hcover c hc
  refine ⟨K, m, run, Q, Cat, a, b, hzero, hval, Γ, inferInstance, inferInstance, k, units, emb, hunits, hinj,
    G.entry ⟨0, hpos⟩, fun x r root hout => ?_⟩
  obtain ⟨E, ps, hE, hw, hb, hc, hsum⟩ := h20 x r root hout
  obtain ⟨hws, hcs⟩ := hwc x r root hout
  refine ⟨E, ps, hE, hw, hb, hc, hsum, fun z => ?_⟩
  have key : ∀ (ws : WordProgram) (c : CExpr Q.R.signature) (hws : wsOf x = ws) (hcs : cOf x = c)
      (hE : CExpr.expandVars Q.X ws c = some (⟨[], [], E⟩, ps))
      (z : Fin (∑ j : Fin ps.length, Q.width c j) → Fin Q.numbers),
      Q.ι (probeCoordinateValue ((units.unit Q.L.K).subtype.comp emb) ((G.entry ⟨0, hpos⟩).run (x, List.ofFn z))) =
        Q.F ws c hE z := by
    intro ws c hws hcs hE z
    subst hws hcs
    exact G.entry_value ⟨0, hpos⟩ x hE z
  exact key _ _ hws hcs hE z

end SymPlGH.Paper.Section14Record
