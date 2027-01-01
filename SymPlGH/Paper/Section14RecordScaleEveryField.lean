module

public import SymPlGH.Paper.Section14RecordScaleKit
public import SymPlGH.Paper.Section14RecordAssemblyFinal
public import SymPlGH.Paper.Section14RecordAssemblyPartsEvery
public import SymPlGH.Paper.Section14ClosedDiagramEveryField
public import SymPlGH.Paper.Section14RecordWireKit

/-!
# Lemma 14.38 (Scale) with no condition on the field

`Lemma14_24` reads the scale at a datum whose field has a conjugation compatible with the complex
embedding and the square roots of the copy scales. The statement of Lemma 14.38 asks only for
finite type: the number field is chosen in the proof (Section 14, "The number field"). As for
Lemma 14.23 (`lemma14_17_everyField`), every datum is read at its replica of order one at roots,
with the same graph and the same value, and the programs are composed with the reading of the
instances there (`FramedProductData.replicaOneConnectedProgram`). The kit is that of the wire
system with base vectors of Lemma 14.13 at the replica.

* `Lemma14_24EveryField`: Lemma 14.38 at every even datum of finite raw type, with the kit of the
  wire system of Lemma 14.13 at the replica (`IsWireSystemKit`) and the fixed scalars of the records
  among the first `m` of the kit; `lemma14_24EveryField_of_concreteLedger` and
  `lemma14_24EveryField_of_partsLedger` give it from the construction with the entry of the table
  through a private expression.
* `Lemma14_24ExponentsEveryField`, `lemma14_24Exponents_everyField`: the first half, unconditional.
* `concreteLedgerEvery_of_partsLedger`: the construction with the entry through a private
  expression (`ConcreteLedgerEvery`) from the clauses with that entry (`PartsLedgerEvery`), and
  `lemma14_24_of_partsLedger`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Problem.CaiChen SymPlGH.Evaluation.Odd.Record SymPlGH.Decision.ReplicaDatum

attribute [local instance] SymPlGH.Evaluation.Odd.Record.Expr.labelsFintype

/-- **The construction with the entry through a private expression from its clauses.** -/
theorem concreteLedgerEvery_of_partsLedger (h : PartsLedgerEvery) : ConcreteLedgerEvery := by
  intro q P₀ R₀ D period Cy hev hraw hroots E W
  let _ := E.nonempty
  obtain ⟨H, hL⟩ := h Cy hev hraw hroots E W
  exact ⟨H.concrete, hL⟩

/-- **Lemma 14.38 from the clauses at the matrix of the datum** with the entry of the table through
a private expression at their pieces. -/
theorem lemma14_24_of_partsLedger (h : PartsLedgerEvery) : Lemma14_24 :=
  lemma14_24_of_concreteLedger (concreteLedgerEvery_of_partsLedger h)

/-- **Lemma 14.38 (Scale), first half**, at every even datum of finite raw type, with no condition
on the field: the scalar `n^q c₊` of the closed record is computed in polynomial time as exponents
over the fixed finite list of scalars `n, a₁, …, a_m` of the kit. -/
def Lemma14_24ExponentsEveryField : Prop :=
  ∀ {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} {D : FramedProductData P R} {period : ℕ}
    (C : FramedCyclicPresentation D period),
    FramedCyclicPresentation.IsEvenDatum D period → C.HasFiniteRawType →
    ∃ (K : RecordKit) (m : ℕ) (run : Input D → RecordRun),
      IsWireSystemKit (C.replicaAtRoots 1) K ∧
      (∀ x, ∀ r ∈ (run x).records, ∀ e ∈ r.exprs, ∀ c a, e = .scalar c a → c < m) ∧
      (∀ x, (run x).outcome = none → value D x = 0) ∧
      (∀ x r root, (run x).outcome = some (r, root) →
        r.IsClosed root ∧ value D x = (n : ℂ) ^ r.q * r.closedValue K root) ∧
      ∃ program : Program (Input D) (Option (ℕ × List ℕ)) (InputBits D)
          (optionBitEncoding (prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding))),
        ∀ x, program.run x = (run x).outcome.map fun o => (o.1.q, (List.range m).map o.1.scalarExponents)

/-- **Lemma 14.38 (Scale) at the table of the data of an expansion** (`PlusData.F`) at every even datum of finite
raw type, with no condition on the field:
the exponents `q` and those of `c₊` over the first `m` fixed scalars of the kit are computed in
polynomial time; and there is a polynomial-time program that, for every instance with a closed
record, every tuple `z₀` with `F(z₀) ≠ 0` and every nonzero `S` of the field of the table with
`S · F(z₀) = ∑_z F(z)`, returns `n^q c₊ F(z₀) S`, written out in that field. -/
def Lemma14_24EveryField : Prop :=
  ∀ {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} {D : FramedProductData P R} {period : ℕ}
    (C : FramedCyclicPresentation D period),
    FramedCyclicPresentation.IsEvenDatum D period → C.HasFiniteRawType →
    ∃ (K : RecordKit) (m : ℕ) (run : Input D → RecordRun) (Q : PlusData) (Cat : PlusCatalogue Q) (a b : ℕ),
      IsWireSystemKit (C.replicaAtRoots 1) K ∧
      (∀ x, ∀ r ∈ (run x).records, ∀ e ∈ r.exprs, ∀ c a, e = .scalar c a → c < m) ∧
      (∀ x, (run x).outcome = none → value D x = 0) ∧
      (∀ x r root, (run x).outcome = some (r, root) →
        r.IsClosed root ∧ value D x = (n : ℂ) ^ r.q * r.closedValue K root) ∧
      (∃ program : Program (Input D) (Option (ℕ × List ℕ)) (InputBits D)
          (optionBitEncoding (prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding))),
        ∀ x, program.run x = (run x).outcome.map fun o => (o.1.q, (List.range m).map o.1.scalarExponents)) ∧
      ∃ program : Program (RecordEntryQuery (Input D) Q.numbers × Q.L.K) Q.L.K
          (prodBitEncoding (recordEntryQueryBits (InputBits D)) (SymPlGH.Evaluation.Odd.fieldBits Q.L))
          (SymPlGH.Evaluation.Odd.fieldBits Q.L),
        ∀ x r root, (run x).outcome = some (r, root) →
          ∃ (E : SymPlGH.Evaluation.Odd.Record.Expr Q.R.signature [] []) (ps : List ℕ)
            (h : CExpr.expandVars Q.X (Record.plus Q Cat K r).1 (Record.plus Q Cat K r).2 = some (⟨[], [], E⟩, ps)),
            (∑ j : Fin ps.length, Q.width (Record.plus Q Cat K r).2 j) =
              Q.runs (Record.plus Q Cat K r).2 + Q.leaves (Record.plus Q Cat K r).2 * Q.numbers ∧
            Q.runs (Record.plus Q Cat K r).2 + Q.leaves (Record.plus Q Cat K r).2 * Q.numbers ≤
              a * (gsize D x + 1) ^ b ∧
            r.cplus K m ≠ 0 ∧
            r.closedValue K root = r.cplus K m * ∑ z, Q.F (Record.plus Q Cat K r).1 (Record.plus Q Cat K r).2 h z ∧
            ∀ (z₀ : Fin (∑ j : Fin ps.length, Q.width (Record.plus Q Cat K r).2 j) → Fin Q.numbers) (s : Q.L.K),
              Q.F (Record.plus Q Cat K r).1 (Record.plus Q Cat K r).2 h z₀ ≠ 0 →
              Q.ι s * Q.F (Record.plus Q Cat K r).1 (Record.plus Q Cat K r).2 h z₀ =
                ∑ z, Q.F (Record.plus Q Cat K r).1 (Record.plus Q Cat K r).2 h z →
              s ≠ 0 →
              Q.ι (program.run ((x, List.ofFn z₀), s)) =
                (n : ℂ) ^ r.q * r.cplus K m * Q.F (Record.plus Q Cat K r).1 (Record.plus Q Cat K r).2 h z₀ * Q.ι s

/-- **The first half of Lemma 14.38 at every even datum of finite raw type**: the run of the
construction at the replica of order one at roots, with the kit of its wire system (Lemma 14.13),
read on the instances of the datum. -/
theorem lemma14_24Exponents_everyField : Lemma14_24ExponentsEveryField := by
  intro n P R D period C hev hraw
  have hev' : FramedCyclicPresentation.IsEvenDatum (D.replica 1 (C.rootCoefficients 1)) period :=
    FramedCyclicPresentation.isEvenDatum_replica one_pos _ hev
  have hraw' := C.hasFiniteRawType_of_replica one_pos (C.replicaAtRoots 1) hraw
  have hroots' := C.replicaAtRoots_conjugationRoots 1
  obtain ⟨E, ⟨W⟩⟩ := WireSystemRoute.exists_routeWireSystem (C.replicaAtRoots 1) hev' hraw' hroots'
  let _ := E.nonempty
  let S := (partsEvery (C.replicaAtRoots 1) hev' hraw' hroots' E W).concrete.pieces
  obtain ⟨-, hzero, hclosed, -, -, pe, hpe⟩ := S.run_spec
  let lift := D.replicaOneConnected (C.rootCoefficients 1)
  refine ⟨S.K, S.scalars, fun x => S.run (lift x), ⟨E, ⟨W⟩, rfl⟩, fun x => S.scalarsBound (lift x),
    fun x h => ?_, fun x r root h => ?_,
    pe.comp (D.replicaOneConnectedProgram (C.rootCoefficients 1)), fun x => hpe (lift x)⟩
  · rw [← value_replicaOneConnected C x]
    exact hzero (lift x) h
  · obtain ⟨-, h2, -, h4, -⟩ := hclosed (lift x) r root h
    refine ⟨h2, ?_⟩
    have hn : (((n ^ 1 : ℕ)) : ℂ) = (n : ℂ) := by rw [pow_one]
    rw [← value_replicaOneConnected C x, h4, hn]

/-- **Lemma 14.38 at every even datum of finite raw type** from the construction with the entry of
the table through a private expression: the run, the table and the programs of the construction at
the replica of order one at roots, with the kit of its wire system (Lemma 14.13), read on the
instances of the datum. -/
theorem lemma14_24EveryField_of_concreteLedger (h : ConcreteLedgerEvery) : Lemma14_24EveryField := by
  intro n P R D period C hev hraw
  have hev' : FramedCyclicPresentation.IsEvenDatum (D.replica 1 (C.rootCoefficients 1)) period :=
    FramedCyclicPresentation.isEvenDatum_replica one_pos _ hev
  have hraw' := C.hasFiniteRawType_of_replica one_pos (C.replicaAtRoots 1) hraw
  have hroots' := C.replicaAtRoots_conjugationRoots 1
  obtain ⟨E, ⟨W⟩⟩ := WireSystemRoute.exists_routeWireSystem (C.replicaAtRoots 1) hev' hraw' hroots'
  let _ := E.nonempty
  obtain ⟨S, hS⟩ := h (C.replicaAtRoots 1) hev' hraw' hroots' E W
  have hF := S.scaleFacts E.X hS
  obtain ⟨-, hzero, hclosed, -, -, pe, hpe⟩ := S.pieces.run_spec
  obtain ⟨Wb, hW1, hW⟩ := hF.table.wlBound
  obtain ⟨prog, hprog⟩ := S.pieces.scaleProgram hF
  let lift := D.replicaOneConnected (C.rootCoefficients 1)
  let liftP := D.replicaOneConnectedProgram (C.rootCoefficients 1)
  let Q := S.pieces.plusData
  let qP := (liftP.mapFirst (listBitEncoding (finBitEncoding Q.numbers))).mapFirst
    (SymPlGH.Evaluation.Odd.fieldBits Q.L)
  refine ⟨S.pieces.K, S.pieces.scalars, fun x => S.pieces.run (lift x), Q, S.pieces.cat,
    2880 * (Q.arity + Q.numbers + 1) + 51200 * Wb * (S.pieces.K.arity + 20), 5, ⟨E, ⟨W⟩, rfl⟩,
    fun x => S.pieces.scalarsBound (lift x), fun x h => ?_, fun x r root h => ?_,
    ⟨pe.comp liftP, fun x => hpe (lift x)⟩, prog.comp qP, fun x r root hout => ?_⟩
  · rw [← value_replicaOneConnected C x]
    exact hzero (lift x) h
  · obtain ⟨-, h2, -, h4, -⟩ := hclosed (lift x) r root h
    refine ⟨h2, ?_⟩
    have hn : (((n ^ 1 : ℕ)) : ℂ) = (n : ℂ) := by rw [pow_one]
    rw [← value_replicaOneConnected C x, h4, hn]
  · obtain ⟨E', ps, hE, t1, t2, t3, t4⟩ :=
      S.pieces.table_clause hF.table.value hF.table.oldWords hW1 hW hF.table.decoders hout
    refine ⟨E', ps, hE, t1, t2, t3, t4, fun z₀ s hF0 hsum hs => ?_⟩
    have hrun : (prog.comp qP).run ((x, List.ofFn z₀), s) = prog.run ((lift x, List.ofFn z₀), s) := rfl
    have hn : (((n ^ 1 : ℕ)) : ℂ) = (n : ℂ) := by rw [pow_one]
    rw [hrun, hprog (lift x) r root hout hE z₀ s hF0 t4 hsum hs, hn]

/-- **Lemma 14.38 at every even datum of finite raw type** from the clauses with the entry of the
table through a private expression. -/
theorem lemma14_24EveryField_of_partsLedger (h : PartsLedgerEvery) : Lemma14_24EveryField :=
  lemma14_24EveryField_of_concreteLedger (concreteLedgerEvery_of_partsLedger h)

end SymPlGH.Paper.Section14Record
