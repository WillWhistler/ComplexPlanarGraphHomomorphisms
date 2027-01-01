module

public import SymPlGH.Evaluation.Summation.Common
public import SymPlGH.Statement.FieldArithmeticProgram
public import SymPlGH.Statement.FieldInverseProgram

/-!
# Direct entries and the public conclusion

Theorem 12.10: the hypotheses Entries and Scale
follow from a program for complete entries of the record and a program
for the factor `c`. The reference entry is read once and divided out.

The public corollary turns the five hypotheses on a public plane graph
input into `HasPolynomialTimeAlgorithm`.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Evaluation.Summation

open SymPlGH SymPlGH.Core SymPlGH.Statement SymPlGH.Complexity SymPlGH.Complexity.Structured
open PlanarCounting.Statement SymPlGH.Problem.CaiChen
open scoped BigOperators

variable (F : ExactFieldPresentation) {Input Context : Type} {d : ℕ}
variable {inputBits : BitEncoding Input} {contextBits : BitEncoding Context}

local notation "E" => F.toValueCodecPresentation.bitEncoding

section Direct

variable (arity : Context → ℕ) (record : (x : Context) → (Fin (arity x) → Fin d) → F.K)

local notation "Ref" => Reference F arity record
local notation "RefBits" => referenceBits F contextBits arity record
local notation "Tuple" => listBitEncoding (finBitEncoding d)

/-- The context of a reference query, with the queried tuple. -/
def queryAtContext :
    Program (RecordEntryQuery Ref d) (RecordEntryQuery Context d)
      (recordEntryQueryBits RefBits) (recordEntryQueryBits contextBits) :=
  (((projectFirst contextBits Tuple).restrictInput).comp (projectFirst RefBits Tuple)).fanout
    (projectSecond RefBits Tuple)

/-- The context of a reference query, with the reference tuple. -/
def queryAtReference :
    Program (RecordEntryQuery Ref d) (RecordEntryQuery Context d)
      (recordEntryQueryBits RefBits) (recordEntryQueryBits contextBits) :=
  (((projectFirst contextBits Tuple).restrictInput).comp (projectFirst RefBits Tuple)).fanout
    (((projectSecond contextBits Tuple).restrictInput).comp (projectFirst RefBits Tuple))

/-- The ratio `F(z)/F(z₀)` from a complete entry program. -/
def directRatio (entry : Program (RecordEntryQuery Context d) F.K (recordEntryQueryBits contextBits) E) :
    Program (RecordEntryQuery Ref d) F.K (recordEntryQueryBits RefBits) E :=
  (Presentation.multiplicationProgram F.toValueCodecPresentation).comp
    ((entry.comp (queryAtContext F arity record)).fanout
      ((Presentation.inverseProgram F.toValueCodecPresentation).comp (entry.comp (queryAtReference F arity record))))

/-- The direct ratio program computes the ratio of two entries. -/
theorem directRatio_run (entry : Program (RecordEntryQuery Context d) F.K (recordEntryQueryBits contextBits) E)
    (query : RecordEntryQuery Ref d) :
    (directRatio F arity record entry).run query =
      entry.run (query.1.val.1, query.2) * (entry.run (query.1.val.1, query.1.val.2))⁻¹ := rfl

/-- The product `c F(z₀) S` from programs for `c` and complete entries. -/
def directScale (entry : Program (RecordEntryQuery Context d) F.K (recordEntryQueryBits contextBits) E)
    (factor : Program Context F.K contextBits E) :
    Program (Ref × F.K) F.K (prodBitEncoding RefBits E) E :=
  let reference := (projectFirst RefBits E)
  let context := ((projectFirst contextBits Tuple).restrictInput).comp reference
  let pinned := entry.comp (((projectFirst contextBits Tuple).restrictInput.comp reference).fanout
    (((projectSecond contextBits Tuple).restrictInput).comp reference))
  (Presentation.multiplicationProgram F.toValueCodecPresentation).comp
    (((Presentation.multiplicationProgram F.toValueCodecPresentation).comp ((factor.comp context).fanout pinned)).fanout (projectSecond RefBits E))

/-- The direct scale program computes the scale of an entry. -/
theorem directScale_run (entry : Program (RecordEntryQuery Context d) F.K (recordEntryQueryBits contextBits) E)
    (factor : Program Context F.K contextBits E) (input : Ref × F.K) :
    (directScale F arity record entry factor).run input =
      factor.run input.1.val.1 * entry.run (input.1.val.1, input.1.val.2) * input.2 := rfl

end Direct

/-- **Theorem 12.10, direct entries.** The hypotheses Table, Family and Support together with
programs for complete entries of the record and for the factor `c`. -/
theorem exists_program_of_directEntries {value : Input → F.K}
    (alphabet_pos : 0 < d)
    (arity : Context → ℕ) (record : (x : Context) → (Fin (arity x) → Fin d) → F.K)
    (scalar : Context → F.K)
    (compile : Program Input Context inputBits contextBits)
    (value_eq : ∀ input, value input =
      scalar (compile.run input) * ∑ z, record (compile.run input) z)
    (family : ClosedRecordFamily (F.toMatrixValuePresentation d))
    (finite : (projectiveRay (F.toMatrixValuePresentation d).K '' family.functions (d * d)).Finite)
    (member : ∀ x, record x = 0 ∨ record x ∈ family.scaled.functions (arity x))
    (witness : Program Context (List Unit × List (List (Fin d))) contextBits
      (physicalTypeSearchSourceEncoding d))
    (witness_sound : ∀ x, IsSupportWitness F (record x) (witness.run x))
    (entry : Program (RecordEntryQuery Context d) F.K (recordEntryQueryBits contextBits) E)
    (entry_eq : ∀ x (z : Fin (arity x) → Fin d), entry.run (x, List.ofFn z) = record x z)
    (factor : Program Context F.K contextBits E)
    (factor_eq : ∀ x, factor.run x = scalar x) :
    ∃ program : Program Input F.K inputBits E, ∀ input, program.run input = value input := by
  let data : CommonEvaluation F inputBits contextBits d value :=
    { alphabet_pos := alphabet_pos
      arity := arity
      record := record
      scalar := scalar
      compile := compile
      value_eq := value_eq
      family := family
      finite := finite
      member := member
      witness := witness
      witness_sound := witness_sound
      ratio := directRatio F arity record entry
      ratio_eq := by
        intro reference z₀ hz₀ z
        refine (directRatio_run F arity record entry _).trans ?_
        change entry.run (reference.val.1, List.ofFn z) * (entry.run (reference.val.1, reference.val.2))⁻¹ = _
        rw [← hz₀, entry_eq, entry_eq]
        exact (div_eq_mul_inv _ _).symm
      scale := directScale F arity record entry factor
      scale_eq := by
        intro reference z₀ hz₀ _
        refine (directScale_run F arity record entry factor _).trans ?_
        change factor.run reference.val.1 * entry.run (reference.val.1, reference.val.2) * _ = _
        rw [← hz₀, entry_eq, factor_eq] }
  exact data.exists_program

end SymPlGH.Evaluation.Summation
