module

public import SymPlGH.Paper.Section14RecordTable
public import SymPlGH.Paper.Section14RecordTableLedgerRun
public import SymPlGH.Paper.Section14RecordTableLedgerSum
public import SymPlGH.Paper.Section14RecordPlusValue
public import SymPlGH.Paper.Section14RecordPlusValueScalars
public import SymPlGH.Paper.Section14RecordPlusPositionsBound
public import SymPlGH.Paper.Section14RecordRotSidesPieces
public import SymPlGH.Paper.Section14RecordPlusCloseFold
public import SymPlGH.Paper.Section14RecordPlusValueLegsS

/-!
# Lemmas 14.34 (Table) and 14.37 (Entries) from the pieces of Lemma 14.23

At the closed record `r` of an outcome of the run of Lemma 14.23 the expansion `D⁺ = Record.plus` closes
(`Record.plusWith_closes`): the record is well typed, covered by the catalogue, and its content is a box on the empty
string (`Section14Pieces.outcome_spec`). Its positions are one for each run and one for each leaf and each number of the
family, at most `(2880 (arity + numbers + 1) + 51200 W (k + 20)) (|G| + 1)⁵` of them for wires spelled in at most `W`
letters and the arity `k` of the kit (`PlusData.width_sum`, `Record.plusWith_positions_le`), the detached trees being
small along the run. With the fixed scalars taken out once, `Z(D) = c₊ · ι(value of D⁺)`
(`closedValue_eq_cplus_mul'`), `c₊ ≠ 0` since the fixed scalars are, and `ι(value of D⁺) = ∑_z F(z)`
(`PlusData.sum_F`). This is the table clause of Lemma 14.34 (`Section14Pieces.table_clause`).

`TableFacts S` collects what the table and its entries ask of the pieces beyond Lemma 14.23: the laws of the kit at the
expansion with the letters of the programs of the outcomes and the spelling of their detached trees, the old words of
those programs, decoders that cover the labels, a label, and the programs and facts of an entry on every ledger
covering a finite set of nonzero factors. From them `lemma14_23Ledger_of_tableFacts` gives `Lemma14_23LedgerWith` at
`Record.plus`, hence Lemmas 14.34 and 14.37 (`lemma14_20And23_of_tableFacts`, `lemma14_20_of_tableFacts`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen
open SymPlGH.Evaluation.Summation SymPlGH.UnitEquation SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record
open SymPlGH.Record SymPlGH.Core SymPlGH.Bridge SymPlGH.NativeOwner
open scoped BigOperators

/-- **The expansion of the content is defined** at a well-typed covered record whose content is a box on the empty
string. -/
theorem Record.plusAt_rootNode {P : PlusData} (Cat : PlusCatalogue P) (starts : ℕ → ℕ → ℕ → Bool) (K : RecordKit)
    (r : Record) (hl : Cat.WordsListed r.program) (hold : Cat.OldWords r.program) (hwt : r.WellTyped K)
    (hcov : r.Covered Cat K) (hroot : r.rootNode < r.exprs.length) :
    ∃ c, r.plusAt Cat (Cat.stdLegS r.program (Record.fwdOut Cat K r) starts) K r.rootNode = some c := by
  obtain ⟨src, tgt, hlg, -, -, -⟩ := hwt r.rootNode hroot
  obtain ⟨c, hc, -⟩ := PlusCatalogue.typed_fold r K (Cat.stdLegS r.program (Record.fwdOut Cat K r) starts)
    (fun i j o a ha => PlusCatalogue.typed_stdLegS _ starts i j o a ha) hl hold hwt r.exprs [] [] 0 rfl rfl rfl hcov
    (fun j la h => by simp at h) r.rootNode (src, tgt) hlg
  exact ⟨c, hc⟩

/-- **The scalar `c₊` is not zero** when the first `m` fixed scalars of the kit are not. -/
theorem Record.cplus_ne_zero {K : RecordKit} {m : ℕ} (hK : KitAtConst K m) (r : Record) : r.cplus K m ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun c hc => pow_ne_zero _ (hK c (Finset.mem_range.mp hc))

section Pieces

variable {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} {D : FramedProductData P R}

/-- **What the table and its entries ask of the pieces of Lemma 14.23**:
- the laws of the kit at the expansion (`KitAtLaws`, at the first `S.scalars` fixed scalars), with, at every outcome,
  the facts of the catalogue on the letters of the program (`PieceHyps`) and the detached trees of the expressions
  spelled in the catalogue;
- the strings of the programs of the outcomes spelled in old letters;
- a bound `W ≥ 1` on the numbers of letters of the datum that spell a letter of the kit;
- decoders that cover the labels of their kinds, and a label;
- programs `wsOf`, `cOf` of the expansions of the outcomes, and a finite set of nonzero factors such that on every
  ledger whose values contain them the programs and facts of an entry hold (`PlusEntryLedger`). -/
structure TableFacts (S : Section14Pieces D) : Prop where
  value : ∃ (dimE : ℕ → ℕ) (wk : ℕ → Word), KitAtLaws S.cat dimE S.K wk S.scalars ∧
    ∀ x r root, (S.run x).outcome = some (r, root) → PieceHyps S.cat r.program dimE ∧
      ∀ e ∈ r.exprs, ∀ t w, e = .detached t w → t.SpellsV S.cat r.program (S.cat.side (S.K.wire w))
  oldWords : ∀ x r root, (S.run x).outcome = some (r, root) → S.cat.OldWords r.program
  wlBound : ∃ W, 1 ≤ W ∧ ∀ a, (S.cat.wl a).length ≤ W
  decoders : S.plusData.DecodersCover
  labels_pos : 0 < S.plusData.labels
  ledger : ∃ (wsOf : Input D → WordProgram) (cOf : Input D → CExpr S.plusData.R.signature),
    (∀ x r root, (S.run x).outcome = some (r, root) →
      wsOf x = (Record.plus S.plusData S.cat S.K r).1 ∧ cOf x = (Record.plus S.plusData S.cat S.K r).2) ∧
    ∃ (Fs : Set S.plusData.L.K), Fs.Finite ∧ (0 : S.plusData.L.K) ∉ Fs ∧
      ∀ (Γ : Type) [CommGroup Γ] [Fintype (CommGroup.torsion Γ)] (k : ℕ)
        (val : ScalarLedger Γ k →* S.plusData.L.Kˣ),
        (∀ c ∈ Fs, ∃ g, ((val g : S.plusData.L.Kˣ) : S.plusData.L.K) = c) →
          Nonempty (PlusEntryLedger S.plusData (InputBits D) wsOf cOf Γ k val)

namespace Section14Pieces

variable (S : Section14Pieces D)

/-- **The table of the closed record of an outcome** (Lemma 14.34): the expansion `D⁺` closes; its positions are one
for each run and one for each leaf and each number of the family, at most
`(2880 (arity + numbers + 1) + 51200 W (k + 20)) (|G| + 1)⁵` when every wire is spelled in at most `W` letters, `k` the
arity of the kit; and `c₊ ≠ 0`, `Z(D) = c₊ ∑_z F(z)`. -/
theorem table_clause
    (hv : ∃ (dimE : ℕ → ℕ) (wk : ℕ → Word), KitAtLaws S.cat dimE S.K wk S.scalars ∧
      ∀ x r root, (S.run x).outcome = some (r, root) → PieceHyps S.cat r.program dimE ∧
        ∀ e ∈ r.exprs, ∀ t w, e = .detached t w → t.SpellsV S.cat r.program (S.cat.side (S.K.wire w)))
    (hold : ∀ x r root, (S.run x).outcome = some (r, root) → S.cat.OldWords r.program)
    {W : ℕ} (hW1 : 1 ≤ W) (hW : ∀ a, (S.cat.wl a).length ≤ W)
    (hdec : S.plusData.DecodersCover) {x : Input D} {r : Record} {root : ℕ} (h : (S.run x).outcome = some (r, root)) :
    ∃ (E : SymPlGH.Evaluation.Odd.Record.Expr S.plusData.R.signature [] []) (ps : List ℕ)
      (hE : CExpr.expandVars S.plusData.X (Record.plus S.plusData S.cat S.K r).1
        (Record.plus S.plusData S.cat S.K r).2 = some (⟨[], [], E⟩, ps)),
      (∑ j : Fin ps.length, S.plusData.width (Record.plus S.plusData S.cat S.K r).2 j) =
        S.plusData.runs (Record.plus S.plusData S.cat S.K r).2 +
          S.plusData.leaves (Record.plus S.plusData S.cat S.K r).2 * S.plusData.numbers ∧
      S.plusData.runs (Record.plus S.plusData S.cat S.K r).2 +
          S.plusData.leaves (Record.plus S.plusData S.cat S.K r).2 * S.plusData.numbers ≤
        (2880 * (S.plusData.arity + S.plusData.numbers + 1) + 51200 * W * (S.K.arity + 20)) * (gsize D x + 1) ^ 5 ∧
      r.cplus S.K S.scalars ≠ 0 ∧
      r.closedValue S.K root = r.cplus S.K S.scalars *
        ∑ z, S.plusData.F (Record.plus S.plusData S.cat S.K r).1 (Record.plus S.plusData S.cat S.K r).2 hE z := by
  obtain ⟨hcl, -, hb, hds, hinv, hplus, hsc, hroot, hlt, hs, ht⟩ := S.outcome_spec h
  obtain ⟨dimE, wk, hlaws, hpc⟩ := hv
  obtain ⟨hpieces, hspells⟩ := hpc x r root h
  have hold' := hold x r root h
  subst hroot
  obtain ⟨E, ps, hE⟩ := Record.plusWith_closes S.cat (Record.runStarts S.cat S.K r) S.K r hpieces.listed hold'
    hinv.typed hplus.covered hlt ⟨hs, ht⟩
  obtain ⟨c, hc⟩ := Record.plusAt_rootNode S.cat (Record.runStarts S.cat S.K r) S.K r hpieces.listed hold'
    hinv.typed hplus.covered hlt
  have H : ValueHyps S.cat dimE S.K wk S.scalars
      (S.cat.stdLegS r.program (Record.fwdOut S.cat S.K r) (Record.runStarts S.cat S.K r)) r :=
    ⟨hlaws, hpieces, legsRead_stdLegS _ _, hinv.backward, hinv.exprsBelow, hinv.typed, hinv.exprTyped, hspells,
      S.outcome_rotSides h⟩
  have hsO := scalarsOnce_of hinv.exprBackward hcl hlt hsc
  have hval := closedValue_eq_cplus_mul' H hcl hlt hs ht hsO hc hE
  refine ⟨E, ps, hE, S.plusData.width_sum _ _ hE,
    Record.plusWith_positions_le S.cat S.K r _ (gsize D x) W hb hds (by
      have h := hinv.belowSep.1
      rw [hcl.2.2.2] at h
      simpa only [List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil] using h)
      hinv hplus.covered hW1 hW,
    Record.cplus_ne_zero hlaws.const r, ?_⟩
  rw [hval]
  exact congrArg _ (S.plusData.sum_F hdec _ _ hE).symm

/-- **The expansion of every input with its decorated program, as a program**, from a program of the expansion of
the outcomes (`PlusDecoProgramWith`) and the program printing the outcome of the run. -/
theorem exists_exprDecoP
    (hplus : PlusDecoProgramWith D S.plusData Record.plus S.cat S.K S.run recordData) :
    ∃ exprDecoP : Program (Input D) (CExpr S.plusData.R.signature × DecoProgram) (InputBits D)
        (prodBitEncoding compressBits decoProgramBits),
      ∀ x r root, (S.run x).outcome = some (r, root) →
        (exprDecoP.run x).1 = (Record.plus S.plusData S.cat S.K r).2 :=
  exists_plusOutcomeP D S.plusData Record.plus S.cat S.K S.run recordData S.runOutcomeProgram hplus

end Section14Pieces

end Pieces

/-- **The entry ledger of the table from the pieces of Lemma 14.23 and the facts of the table**: for every even datum
of finite raw type with a conjugation with roots, pieces of Lemma 14.23 with the facts of the table give
`Lemma14_23LedgerWith` at the expansion `D⁺`, with the bound `(2880 (arity + numbers + 1) + 51200 W (k + 20)) (|G| + 1)⁵`
on the positions. -/
theorem lemma14_23Ledger_of_tableFacts
    (pieces : ∀ {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} {D : FramedProductData P R} {period : ℕ}
      (C : FramedCyclicPresentation D period),
      FramedCyclicPresentation.IsEvenDatum D period → C.HasFiniteRawType → D.ConjugationRoots →
        ∃ S : Section14Pieces D, TableFacts S) :
    Lemma14_23LedgerWith Record.plus := by
  intro n P R D period C even raw roots
  obtain ⟨S, hT⟩ := pieces C even raw roots
  obtain ⟨-, h2, h3, -⟩ := S.run_spec
  obtain ⟨W, hW1, hW⟩ := hT.wlBound
  refine ⟨S.K, S.scalars, S.run, S.plusData, S.cat,
    2880 * (S.plusData.arity + S.plusData.numbers + 1) + 51200 * W * (S.K.arity + 20), 5, h2,
    fun x r root h => ?_, fun x r root h => S.table_clause hT.value hT.oldWords hW1 hW hT.decoders h, hT.labels_pos,
    hT.ledger⟩
  obtain ⟨-, hcl, -, hv, -⟩ := h3 x r root h
  exact ⟨hcl, hv⟩

/-- **Lemmas 14.34 and 14.37** from the pieces of Lemma 14.23 and the facts of the table. -/
theorem lemma14_20And23_of_tableFacts
    (pieces : ∀ {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} {D : FramedProductData P R} {period : ℕ}
      (C : FramedCyclicPresentation D period),
      FramedCyclicPresentation.IsEvenDatum D period → C.HasFiniteRawType → D.ConjugationRoots →
        ∃ S : Section14Pieces D, TableFacts S) :
    Lemma14_20And23 :=
  lemma14_20And23_of_ledger (lemma14_23Ledger_of_tableFacts pieces)

/-- **Lemma 14.34** from the pieces of Lemma 14.23 and the facts of the table. -/
theorem lemma14_20_of_tableFacts
    (pieces : ∀ {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} {D : FramedProductData P R} {period : ℕ}
      (C : FramedCyclicPresentation D period),
      FramedCyclicPresentation.IsEvenDatum D period → C.HasFiniteRawType → D.ConjugationRoots →
        ∃ S : Section14Pieces D, TableFacts S) :
    Lemma14_20 :=
  lemma14_20_of_lemma14_20And23 (lemma14_20And23_of_tableFacts pieces)

end SymPlGH.Paper.Section14Record
