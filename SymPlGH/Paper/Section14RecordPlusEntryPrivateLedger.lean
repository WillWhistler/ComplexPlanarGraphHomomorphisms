module

public import SymPlGH.Paper.Section14RecordPlusEntryProgramLedger

/-!
# The entry of the table of `D⁺` through a second expression (Lemma 14.37)

The entry of the table at an expression `D⁺` (the public expression, whose positions are those of the table) may be
computed on the labels of a second expression of the same input (the private expression) by a program `φL`
converting a tuple of labels at the positions of the public expression into a tuple of labels at the positions of the
private one, or rejecting it. The entry on the labels of the public expression is then the entry of the private
expression at the converted tuple, and none at a rejected tuple (`privateEntryL`). Where every rejected tuple has the
marginal zero at the public expression, and every converted tuple has at the private expression the marginal of the
public tuple (`PrivateAlternatives`), the entry on the numbers of the public expression has the table as its value
(`privateEntry_value`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen
open SymPlGH.Evaluation.Summation SymPlGH.UnitEquation SymPlGH.Evaluation.Odd.Record SymPlGH.TwoSorted
open SymPlGH.Record.Direct.CompileProg (optCase optCase_run)
open scoped BigOperators

attribute [local instance] SymPlGH.Evaluation.Odd.Record.Expr.labelsFintype

/-- **The data of the expansion with a second expansion of its compressed expressions**: the same datum, readers,
labels, records and numbers, the compressed expressions expanded by `Xe`. -/
abbrev withEvalX (Q : PlusData) (Xe : CompressedExpansion Q.R.signature) : PlusData := { Q with X := Xe }

variable {Q : PlusData} {Xe : CompressedExpansion Q.R.signature} {Ctx : Type} {cb : BitEncoding Ctx} {wsOf : Ctx → WordProgram}
  {cOf : Ctx → CExpr Q.R.signature} {Γ : Type} [CommGroup Γ] [Fintype (CommGroup.torsion Γ)] {k : ℕ}
  {val : ScalarLedger Γ k →* Q.L.Kˣ}

/-- **The entry on the labels of the public expression through the private expression**: the entry on the labels of
the private expression at the tuple converted by `φL`, and none where `φL` rejects the tuple. -/
def privateEntryL (G : PlusEntryLedger (withEvalX Q Xe) cb wsOf cOf Γ k val)
    (φL : Program (RecordEntryQuery Ctx Q.labels) (Option (List (Fin Q.labels))) (recordEntryQueryBits cb)
      (optionBitEncoding (listBitEncoding (finBitEncoding Q.labels)))) :
    Program (RecordEntryQuery Ctx Q.labels) (Option (ScalarLedger Γ k)) (recordEntryQueryBits cb)
      (optionBitEncoding (scalarLedgerBits Γ k)) :=
  optCase φL []
    (G.entryL.comp (((projectFirst cb (listBitEncoding (finBitEncoding Q.labels))).comp
        (projectSecond (listBitEncoding (finBitEncoding Q.labels)) (recordEntryQueryBits cb))).fanout
      (projectFirst (listBitEncoding (finBitEncoding Q.labels)) (recordEntryQueryBits cb))))
    (constant _ _ none)

theorem privateEntryL_run (G : PlusEntryLedger (withEvalX Q Xe) cb wsOf cOf Γ k val)
    (φL : Program (RecordEntryQuery Ctx Q.labels) (Option (List (Fin Q.labels))) (recordEntryQueryBits cb)
      (optionBitEncoding (listBitEncoding (finBitEncoding Q.labels)))) (q : RecordEntryQuery Ctx Q.labels) :
    (privateEntryL G φL).run q = (φL.run q).bind fun t => G.entryL.run (q.1, t) := by
  unfold privateEntryL
  rw [optCase_run]
  cases φL.run q <;> simp [Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run, constant_run]

/-- **The alternatives of the conversion of the tuples** at an input whose public expression has a closed expansion:
a rejected tuple has the marginal zero at the public expression, and a converted tuple is a tuple at the positions of
the closed expansion of the private expression, where its marginal is the marginal of the public tuple. -/
def PrivateAlternatives (Xe : CompressedExpansion Q.R.signature) (wsPub : WordProgram) (cPub : CExpr Q.R.signature) (x : Ctx)
    (φL : Program (RecordEntryQuery Ctx Q.labels) (Option (List (Fin Q.labels))) (recordEntryQueryBits cb)
      (optionBitEncoding (listBitEncoding (finBitEncoding Q.labels))))
    {E : OExpr Q.R.signature [] []} {ps : List ℕ}
    (hE : CExpr.expandVars Q.X wsPub cPub = some (⟨[], [], E⟩, ps)) : Prop :=
  ∀ z : Fin ps.length → Fin Q.labels,
    match φL.run (x, List.ofFn z) with
    | none => marginal (CExpr.selectOf Q.X wsPub hE)
        (SymPlGH.Evaluation.Odd.Record.Expr.tupleRecord Q.code (Q.recOf E)) z = 0
    | some t => ∃ (E' : OExpr Q.R.signature [] []) (ps' : List ℕ)
        (hE' : CExpr.expandVars Xe (wsOf x) (cOf x) = some (⟨[], [], E'⟩, ps')) (ht : t.length = ps'.length),
        marginal (CExpr.selectOf Q.X wsPub hE)
            (SymPlGH.Evaluation.Odd.Record.Expr.tupleRecord Q.code (Q.recOf E)) z =
          marginal (CExpr.selectOf Xe (wsOf x) hE')
            (SymPlGH.Evaluation.Odd.Record.Expr.tupleRecord Q.code (Q.recOf E'))
            (fun j => t[j.val]'(by have := j.isLt; omega))

/-- **The entry on the labels through the private expression has the marginal of the public expression as its
value**, under the alternatives of the conversion. -/
theorem privateEntryL_value (G : PlusEntryLedger (withEvalX Q Xe) cb wsOf cOf Γ k val)
    (φL : Program (RecordEntryQuery Ctx Q.labels) (Option (List (Fin Q.labels))) (recordEntryQueryBits cb)
      (optionBitEncoding (listBitEncoding (finBitEncoding Q.labels))))
    (wsPub : WordProgram) (cPub : CExpr Q.R.signature) (x : Ctx) {E : OExpr Q.R.signature [] []} {ps : List ℕ}
    (hE : CExpr.expandVars Q.X wsPub cPub = some (⟨[], [], E⟩, ps))
    (halt : PrivateAlternatives (wsOf := wsOf) (cOf := cOf) Xe wsPub cPub x φL hE) (z : Fin ps.length → Fin Q.labels) :
    ((privateEntryL G φL).run (x, List.ofFn z)).elim 0 (fun g => ((val g : Q.L.Kˣ) : Q.L.K)) =
      marginal (CExpr.selectOf Q.X wsPub hE)
        (SymPlGH.Evaluation.Odd.Record.Expr.tupleRecord Q.code (Q.recOf E)) z := by
  have h := halt z
  rw [privateEntryL_run]
  revert h
  cases φL.run (x, List.ofFn z) with
  | none => intro h; simpa using h.symm
  | some t =>
      rintro ⟨E', ps', hE', ht, h⟩
      rw [h, Option.bind_some]
      have hv := G.value x hE' (fun j => t[j.val]'(by have := j.isLt; omega))
      have ht' : List.ofFn (fun j : Fin ps'.length => t[j.val]'(by have := j.isLt; omega)) = t := by
        apply List.ext_getElem (by simp [ht])
        intro n h₁ h₂
        simp
      rw [ht'] at hv
      exact hv

/-- **The entry on the numbers of the public expression** through the private expression. -/
def privateEntry (G : PlusEntryLedger (withEvalX Q Xe) cb wsOf cOf Γ k val)
    (φL : Program (RecordEntryQuery Ctx Q.labels) (Option (List (Fin Q.labels))) (recordEntryQueryBits cb)
      (optionBitEncoding (listBitEncoding (finBitEncoding Q.labels))))
    (exprPubP : Program Ctx (CExpr Q.R.signature) cb compressBits) (default : Fin Q.labels) :
    Program (RecordEntryQuery Ctx Q.numbers) (Option (ScalarLedger Γ k)) (recordEntryQueryBits cb)
      (optionBitEncoding (scalarLedgerBits Γ k)) :=
  plusEntryP Q cb exprPubP (privateEntryL G φL) default

/-- **The entry on the numbers of the public expression has the table as its value** (Lemma 14.37), computed through
the private expression, under the alternatives of the conversion. -/
theorem privateEntry_value (G : PlusEntryLedger (withEvalX Q Xe) cb wsOf cOf Γ k val)
    (φL : Program (RecordEntryQuery Ctx Q.labels) (Option (List (Fin Q.labels))) (recordEntryQueryBits cb)
      (optionBitEncoding (listBitEncoding (finBitEncoding Q.labels))))
    (exprPubP : Program Ctx (CExpr Q.R.signature) cb compressBits) (default : Fin Q.labels) (wsPub : WordProgram)
    (x : Ctx) {E : OExpr Q.R.signature [] []} {ps : List ℕ}
    (hE : CExpr.expandVars Q.X wsPub (exprPubP.run x) = some (⟨[], [], E⟩, ps))
    (halt : PrivateAlternatives (wsOf := wsOf) (cOf := cOf) Xe wsPub (exprPubP.run x) x φL hE)
    (z : Fin (∑ j : Fin ps.length, Q.width (exprPubP.run x) j) → Fin Q.numbers) :
    Q.ι (probeCoordinateValue val ((privateEntry G φL exprPubP default).run (x, List.ofFn z))) =
      Q.F wsPub (exprPubP.run x) hE z :=
  plusEntryP_value Q cb exprPubP (privateEntryL G φL) default val wsPub x hE
    (privateEntryL_value G φL wsPub (exprPubP.run x) x hE halt) z

/-! ## Lemma 14.37 through a private expression -/

/-- **The facts of Lemma 14.34 with the programs and facts of an entry through a private expression** for an
expansion `plus` of records: the statement of `Lemma14_23LedgerWith`, the entry on every covering ledger being the
entry of a private expression (`wsEval`, `cEval`) of every input, read on the labels of the expansion `plus` through a
conversion `φL` of the tuples with its alternatives, the private expression expanded by its own expansion `Xe`
(`withEvalX`), the expansion of every outcome being computed by a program `exprPubP`. -/
def Lemma14_23PrivateLedgerWith
    (plus : ∀ P : PlusData, PlusCatalogue P → RecordKit → Record → WordProgram × CExpr P.R.signature) : Prop :=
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
      ∃ (exprPubP : Program (Input D) (CExpr Q.R.signature) (InputBits D) compressBits)
        (Xe : CompressedExpansion Q.R.signature)
        (wsEval : Input D → WordProgram) (cEval : Input D → CExpr Q.R.signature)
        (φL : Program (RecordEntryQuery (Input D) Q.labels) (Option (List (Fin Q.labels)))
          (recordEntryQueryBits (InputBits D)) (optionBitEncoding (listBitEncoding (finBitEncoding Q.labels)))),
        (∀ x r root, (run x).outcome = some (r, root) → exprPubP.run x = (plus Q Cat K r).2) ∧
        (∀ x r root, (run x).outcome = some (r, root) → ∀ {E : OExpr Q.R.signature [] []} {ps : List ℕ}
          (hE : CExpr.expandVars Q.X (plus Q Cat K r).1 (plus Q Cat K r).2 = some (⟨[], [], E⟩, ps)),
          PrivateAlternatives (wsOf := wsEval) (cOf := cEval) Xe (plus Q Cat K r).1 (plus Q Cat K r).2 x φL hE) ∧
        ∃ (Fs : Set Q.L.K), Fs.Finite ∧ (0 : Q.L.K) ∉ Fs ∧
          ∀ (Γ : Type) [CommGroup Γ] [Fintype (CommGroup.torsion Γ)] (k : ℕ) (val : ScalarLedger Γ k →* Q.L.Kˣ),
            (∀ c ∈ Fs, ∃ g, ((val g : Q.L.Kˣ) : Q.L.K) = c) →
              Nonempty (PlusEntryLedger (withEvalX Q Xe) (InputBits D) wsEval cEval Γ k val)

/-- **Lemmas 14.34 and 14.37 from the facts of an entry through a private expression**: as
`lemma14_20And23With_of_ledger`, the entry being the entry of the private expression read on the labels of the
expansion through the conversion of the tuples (`privateEntry_value`). -/
theorem lemma14_20And23With_of_privateLedger
    (plus : ∀ P : PlusData, PlusCatalogue P → RecordKit → Record → WordProgram × CExpr P.R.signature)
    (h : Lemma14_23PrivateLedgerWith plus) : Lemma14_20And23With plus := by
  intro n P R D period C even raw roots
  obtain ⟨K, m, run, Q, Cat, a, b, hzero, hval, h20, hpos, exprPubP, Xe, wsEval, cEval, φL, hpub, halt, Fs, hFs, h0,
    hled⟩ := h C even raw roots
  obtain ⟨units, hunits, Γ, _, _, k, emb, hinj, hcover⟩ := exists_sUnitLedger_of_finite Q.L.K Fs hFs h0
  obtain ⟨G⟩ := hled Γ k ((units.unit Q.L.K).subtype.comp emb) fun c hc => hcover c hc
  refine ⟨K, m, run, Q, Cat, a, b, hzero, hval, Γ, inferInstance, inferInstance, k, units, emb, hunits, hinj,
    privateEntry G φL exprPubP ⟨0, hpos⟩, fun x r root hout => ?_⟩
  obtain ⟨E, ps, hE, hw, hb, hc, hsum⟩ := h20 x r root hout
  refine ⟨E, ps, hE, hw, hb, hc, hsum, fun z => ?_⟩
  have key : ∀ (c : CExpr Q.R.signature) (hcs : exprPubP.run x = c)
      (hE : CExpr.expandVars Q.X (plus Q Cat K r).1 c = some (⟨[], [], E⟩, ps))
      (halt : PrivateAlternatives (wsOf := wsEval) (cOf := cEval) Xe (plus Q Cat K r).1 c x φL hE)
      (z : Fin (∑ j : Fin ps.length, Q.width c j) → Fin Q.numbers),
      Q.ι (probeCoordinateValue ((units.unit Q.L.K).subtype.comp emb)
        ((privateEntry G φL exprPubP ⟨0, hpos⟩).run (x, List.ofFn z))) = Q.F (plus Q Cat K r).1 c hE z := by
    intro c hcs hE halt z
    subst hcs
    exact privateEntry_value G φL exprPubP ⟨0, hpos⟩ (plus Q Cat K r).1 x hE halt z
  exact key _ (hpub x r root hout) hE (halt x r root hout hE) z

end SymPlGH.Paper.Section14Record
