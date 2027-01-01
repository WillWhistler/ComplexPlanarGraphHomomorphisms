module

public import SymPlGH.Evaluation.Odd.Record.Compiler
public import SymPlGH.Evaluation.Odd.Record.Flatten
public import SymPlGH.Evaluation.Summation.Direct
public import SymPlGH.Evaluation.Summation.BlockPrograms

/-!
# The common evaluation of the odd record

Theorem 15.1, Lemmas 15.18, 15.19, 15.23, 15.24 and 15.25, and Theorem 12.10, which they feed, with direct entries
(for the entries and the scale it suffices to compute complete entries of `F` and the factor `c` directly:
`F(z₀)` is evaluated once, with exact division and multiplication).

`commonEvaluation_of_record` assembles `Summation.CommonEvaluation` for the value of the
connected inputs of the local palette from:

* the datum and its laws (`RecordDatum`, `RecordDatum.Laws`) and the record compilation of the
  inputs (`RecordCompilation`), which give (i): `Z(G) = q^{n_E/2} ∑_z F(z)` for the record on
  tuples of codes (`Expr.tupleRecord`, `tupleRecord_sum`);
* the kinds of the variables of the record with their blocks of labels (`width`, `decode`, a
  program for the kinds of every input); the record is evaluated as its block record
  (`Summation.blockRecord`), which has the same sum (`Summation.sum_blockRecord`);
* (ii) one closed family on the labels with finitely many rays at the square arity containing
  every block record up to scalar (Lemma 15.19);
* (iii) a support witness program on codes (Lemma 15.23), expanded to blocks
  (`Summation.blockWitnessProgram`);
* (iv) a program for complete entries of the record on codes (Section 15), read on blocks
  (`Summation.blockEntryProgram`);
* (v) a program for the factor `q^{n_E/2}` (Section 15).

The context of the record is the input itself; ratios and the scale are formed from complete
entries by `Summation.directRatio` and `Summation.directScale`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.TwoSorted
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen
open SymPlGH.Evaluation.Summation
open scoped BigOperators

variable {p : ℕ} {P : Presentation p p} {Rp : ResiduePalette P}
  {D : FramedProductData P Rp} {period : ℕ} {L : ExactFieldPresentation}

/-- The record on tuples of a compiled input. -/
def compiledRecord {ι : D.presentation.field.K →ₐ[ℚ] L.K} {R : RecordDatum L} {root : L.K}
    (C : RecordCompilation (period := period) ι R root) (laws : R.Laws) {d : ℕ}
    (code : R.Perms ↪ Fin d) (x : OddContext D period ι) :
    (Fin (Expr.arity (C.expr x)) → Fin d) → L.K :=
  Expr.tupleRecord code (R.recordOf laws (C.expr x))

/-- The arity of the record on tuples. -/
def compiledArity {ι : D.presentation.field.K →ₐ[ℚ] L.K} {R : RecordDatum L} {root : L.K}
    (C : RecordCompilation (period := period) ι R root) (x : OddContext D period ι) : ℕ :=
  Expr.arity (C.expr x)

/-- **(Lemma 15.18)** on tuples: `Z(G) = q^{n_E/2} ∑_t F(t)`. -/
theorem compiledRecord_sum {ι : D.presentation.field.K →ₐ[ℚ] L.K} {R : RecordDatum L}
    {root : L.K} (C : RecordCompilation (period := period) ι R root) (laws : R.Laws) {d : ℕ}
    (code : R.Perms ↪ Fin d) (hr : ∀ a, R.readerCount a ≤ d) (x : OddContext D period ι) :
    oddValue ι x = root ^ edgeCount x * ∑ t, compiledRecord C laws code x t := by
  rw [C.value_eq_sum laws x]
  congr 1
  exact (Expr.tupleRecord_sum code hr (C.expr x) _).symm

/-- **(for Theorem 15.1) into Theorem 12.10**, for the record read on blocks of labels. -/
theorem commonEvaluation_of_record (ι : D.presentation.field.K →ₐ[ℚ] L.K) (R : RecordDatum L)
    (laws : R.Laws) (root : L.K) (C : RecordCompilation (period := period) ι R root) {d : ℕ}
    (hd : 0 < d) (code : R.Perms ↪ Fin d) (hr : ∀ a, R.readerCount a ≤ d) {q : ℕ} (hq : 0 < q)
    {kinds : ℕ} (width : Fin kinds → ℕ) (decode : (κ : Fin kinds) → Fin d → Option (Fin (width κ) → Fin q))
    (decode_injective : ∀ κ a a' x, decode κ a = some x → decode κ a' = some x → a = a')
    (kindOf : (x : OddContext D period ι) → Fin (compiledArity C x) → Fin kinds)
    (kindProgram : Program (OddContext D period ι) (List (Fin kinds)) (oddContextBits D period ι)
      (listBitEncoding (finBitEncoding kinds)))
    (kindProgram_eq : ∀ x, kindProgram.run x = List.ofFn (kindOf x))
    (support : ∀ x z, compiledRecord C laws code x z ≠ 0 → ∀ j, ∃ b, decode (kindOf x j) (z j) = some b)
    (family : ClosedRecordFamily (L.toMatrixValuePresentation q))
    (finite : (projectiveRay (L.toMatrixValuePresentation q).K '' family.functions (q * q)).Finite)
    (member : ∀ x, blockRecord (fun j => width (kindOf x j)) (fun j => decode (kindOf x j))
        (compiledRecord C laws code x) = 0 ∨
      blockRecord (fun j => width (kindOf x j)) (fun j => decode (kindOf x j))
        (compiledRecord C laws code x) ∈ family.scaled.functions (∑ j, width (kindOf x j)))
    (witness : Program (OddContext D period ι) (List Unit × List (List (Fin q)))
      (oddContextBits D period ι) (physicalTypeSearchSourceEncoding q))
    (witness_sound : ∀ x, IsSupportWitness L (blockRecord (fun j => width (kindOf x j))
      (fun j => decode (kindOf x j)) (compiledRecord C laws code x)) (witness.run x))
    (entry : Program (RecordEntryQuery (OddContext D period ι) d) L.K
      (recordEntryQueryBits (oddContextBits D period ι)) (fieldBits L))
    (entry_eq : ∀ x (z : Fin (compiledArity C x) → Fin d),
      entry.run (x, List.ofFn z) = compiledRecord C laws code x z)
    (factor : Program (OddContext D period ι) L.K (oddContextBits D period ι) (fieldBits L))
    (factor_eq : ∀ x, factor.run x = root ^ edgeCount x) :
    Nonempty (CommonEvaluation L (oddContextBits D period ι) (oddContextBits D period ι) q
      (oddValue ι)) := by
  let default : Fin d := ⟨0, hd⟩
  let arity : OddContext D period ι → ℕ := fun x => ∑ j, width (kindOf x j)
  let record : (x : OddContext D period ι) → (Fin (arity x) → Fin q) → L.K := fun x =>
    blockRecord (fun j => width (kindOf x j)) (fun j => decode (kindOf x j)) (compiledRecord C laws code x)
  let blockEntry := blockEntryProgram L (oddContextBits D period ι) width decode kindProgram entry default
  have blockEntry_eq : ∀ x (t : Fin (arity x) → Fin q), blockEntry.run (x, List.ofFn t) = record x t :=
    fun x t => blockEntryProgram_eq L (oddContextBits D period ι) width decode decode_injective (kindOf x)
      kindProgram x (kindProgram_eq x) entry (compiledRecord C laws code x) (entry_eq x) default t
  exact ⟨{
    alphabet_pos := hq
    arity := arity
    record := record
    scalar := fun x => root ^ edgeCount x
    compile := Program.identity (oddContextBits D period ι)
    value_eq := fun x => by
      refine (compiledRecord_sum C laws code hr x).trans ?_
      change _ = _ * ∑ t, blockRecord (fun j => width (kindOf x j)) (fun j => decode (kindOf x j))
        (compiledRecord C laws code x) t
      rw [sum_blockRecord (fun j => decode_injective (kindOf x j)) _ (support x)]
      rfl
    family := family
    finite := finite
    member := member
    witness := witness
    witness_sound := witness_sound
    ratio := directRatio L arity record blockEntry
    ratio_eq := by
      intro reference z₀ hz₀ z
      refine (directRatio_run L arity record blockEntry _).trans ?_
      change blockEntry.run (reference.val.1, List.ofFn z) *
        (blockEntry.run (reference.val.1, reference.val.2))⁻¹ = _
      rw [← hz₀, blockEntry_eq, blockEntry_eq]
      exact (div_eq_mul_inv _ _).symm
    scale := directScale L arity record blockEntry factor
    scale_eq := by
      intro reference z₀ hz₀ _
      refine (directScale_run L arity record blockEntry factor _).trans ?_
      change factor.run reference.val.1 * blockEntry.run (reference.val.1, reference.val.2) * _ = _
      rw [← hz₀, blockEntry_eq, factor_eq] }⟩

/-- **The odd record evaluation at a cyclic presentation** (for Theorem 15.1): a record field
with its embedding, a record datum with its laws, the record compilation of the inputs, an
alphabet coding the slot permutations and the readers, the kinds of the variables of the record
with their blocks of labels of the alphabet `Fin q` and a program for them, and the four further inputs
of Theorem 12.10: the family on the block records, the support witness of the block records,
and on codes the entries and the factor. -/
structure OddRecordEvaluation (D : FramedProductData P Rp) (period : ℕ) where
  L : ExactFieldPresentation
  ι : D.presentation.field.K →ₐ[ℚ] L.K
  datum : RecordDatum L
  laws : datum.Laws
  root : L.K
  compilation : RecordCompilation (period := period) ι datum root
  d : ℕ
  hd : 0 < d
  code : datum.Perms ↪ Fin d
  hr : ∀ a, datum.readerCount a ≤ d
  /-- The alphabet of the labels. -/
  q : ℕ
  hq : 0 < q
  /-- The kinds of the variables, the size of the block of a kind and the block of a code. -/
  kinds : ℕ
  width : Fin kinds → ℕ
  decode : (κ : Fin kinds) → Fin d → Option (Fin (width κ) → Fin q)
  decode_injective : ∀ κ a a' x, decode κ a = some x → decode κ a' = some x → a = a'
  kindOf : (x : OddContext D period ι) → Fin (compiledArity compilation x) → Fin kinds
  kindProgram : Program (OddContext D period ι) (List (Fin kinds)) (oddContextBits D period ι)
    (listBitEncoding (finBitEncoding kinds))
  kindProgram_eq : ∀ x, kindProgram.run x = List.ofFn (kindOf x)
  /-- At a code tuple where the record is nonzero every code is a block of its kind. -/
  support : ∀ x z, compiledRecord compilation laws code x z ≠ 0 →
    ∀ j, ∃ b, decode (kindOf x j) (z j) = some b
  family : ClosedRecordFamily (L.toMatrixValuePresentation q)
  finite : (projectiveRay (L.toMatrixValuePresentation q).K '' family.functions (q * q)).Finite
  member : ∀ x, blockRecord (fun j => width (kindOf x j)) (fun j => decode (kindOf x j))
      (compiledRecord compilation laws code x) = 0 ∨
    blockRecord (fun j => width (kindOf x j)) (fun j => decode (kindOf x j))
      (compiledRecord compilation laws code x) ∈ family.scaled.functions (∑ j, width (kindOf x j))
  witness : Program (OddContext D period ι) (List Unit × List (List (Fin q)))
    (oddContextBits D period ι) (physicalTypeSearchSourceEncoding q)
  witness_sound : ∀ x, IsSupportWitness L (blockRecord (fun j => width (kindOf x j)) (fun j => decode (kindOf x j))
    (compiledRecord compilation laws code x)) (witness.run x)
  entry : Program (RecordEntryQuery (OddContext D period ι) d) L.K
    (recordEntryQueryBits (oddContextBits D period ι)) (fieldBits L)
  entry_eq : ∀ x (z : Fin (compiledArity compilation x) → Fin d),
    entry.run (x, List.ofFn z) = compiledRecord compilation laws code x z
  factor : Program (OddContext D period ι) L.K (oddContextBits D period ι) (fieldBits L)
  factor_eq : ∀ x, factor.run x = root ^ edgeCount x

end SymPlGH.Evaluation.Odd.Record
