module

public import SymPlGH.Evaluation.Summation.Ratios
public import SymPlGH.Problem.Record.RecordWitnessFP
public import SymPlGH.Statement.FieldFirstNonzeroIndexProgram
public import SymPlGH.Complexity.Structured.FramedListSelect
public import SymPlGH.Complexity.Structured.FramedListLength
public import SymPlGH.Complexity.Structured.Conditional

/-!
# The common evaluation theorem

See Theorem 12.10. A value `Z = c ∑_z F(z)` is computed in
polynomial time from five hypotheses on one record and one numerical
reading:

* (i) a compiler to a record context, with `Z = c ∑_z F(z)` over the whole
  product of the label sets;
* (ii) up to a nonzero factor, every record lies in one closed family with
  finitely many rays at the square arity `d * d` Lemma 12.1;
* (iii) a support witness program in the convention of Section 12;
* (iv) a program for the ratio `F(z)/F(z₀)` at a supported reference `z₀`;
* (v) a program which, given the reference and the nonzero normalized sum
  `S`, returns `c F(z₀) S`.

The proof instantiates the record descent
(`recordEntryWitnessEvaluatorProgram_exact`) on the normalized record.
Its height bound comes from `exists_finite_scaled_ratios`: normalized
entries lie in one fixed finite set of field elements.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Evaluation.Summation

open SymPlGH SymPlGH.Core SymPlGH.Statement SymPlGH.Complexity SymPlGH.Complexity.Structured
open PlanarCounting.Statement SymPlGH.Problem.CaiChen
open scoped BigOperators

variable (F : ExactFieldPresentation) {Input Context : Type}

local notation "E" => F.toValueCodecPresentation.bitEncoding

section Preliminaries

variable {d : ℕ}

/-- A support witness in the convention of Section 12: unary arity
markers and a list of supported rows with the common-prefix property. -/
structure IsSupportWitness {n : ℕ} (record : (Fin n → Fin d) → F.K)
    (witness : List Unit × List (List (Fin d))) : Prop where
  arity : witness.1.length = n
  rowLengths : ∀ row ∈ witness.2, row.length = n
  frame : MalTsevFrame (fun z => record z ≠ 0) (fun z => List.ofFn z ∈ witness.2)

/-- A context together with a supported reference tuple `z₀`. -/
def IsReference (arity : Context → ℕ) (record : (x : Context) → (Fin (arity x) → Fin d) → F.K)
    (reference : Context × List (Fin d)) : Prop :=
  ∃ z : Fin (arity reference.1) → Fin d, List.ofFn z = reference.2 ∧ record reference.1 z ≠ 0

/-- Contexts with a supported reference. -/
abbrev Reference (arity : Context → ℕ) (record : (x : Context) → (Fin (arity x) → Fin d) → F.K) :=
  {reference : Context × List (Fin d) // IsReference F arity record reference}

/-- The encoding of a reference: the context and the reference tuple. -/
abbrev referenceBits (contextBits : BitEncoding Context) (arity : Context → ℕ)
    (record : (x : Context) → (Fin (arity x) → Fin d) → F.K) :
    BitEncoding (Reference F arity record) :=
  (prodBitEncoding contextBits (listBitEncoding (finBitEncoding d))).restrict (IsReference F arity record)

end Preliminaries

/-- The five hypotheses of Theorem 12.10 for a value `value : Input → K`. -/
structure CommonEvaluation (inputBits : BitEncoding Input) (contextBits : BitEncoding Context)
    (d : ℕ) (value : Input → F.K) where
  /-- The alphabet of the record labels is nonempty. -/
  alphabet_pos : 0 < d
  /-- (i) Number of variables of the record. -/
  arity : Context → ℕ
  /-- (i) The record, on the whole product of label sets. -/
  record : (x : Context) → (Fin (arity x) → Fin d) → F.K
  /-- (i) The factor `c`; it is never computed on its own. -/
  scalar : Context → F.K
  /-- (i) The record compiler. -/
  compile : Program Input Context inputBits contextBits
  /-- (i) The value identity of Theorem 12.10: the value is the scalar times the sum of the record. -/
  value_eq : ∀ input, value input =
    scalar (compile.run input) * ∑ z, record (compile.run input) z
  /-- (ii) The numerical family. -/
  family : ClosedRecordFamily (F.toMatrixValuePresentation d)
  /-- (ii) Finitely many rays at the square arity. -/
  finite : (projectiveRay (F.toMatrixValuePresentation d).K '' family.functions (d * d)).Finite
  /-- (ii) Every nonzero record is a nonzero multiple of a member. -/
  member : ∀ x, record x = 0 ∨ record x ∈ family.scaled.functions (arity x)
  /-- (iii) The support witness program. -/
  witness : Program Context (List Unit × List (List (Fin d))) contextBits (physicalTypeSearchSourceEncoding d)
  /-- (iii) Its correctness. -/
  witness_sound : ∀ x, IsSupportWitness F (record x) (witness.run x)
  /-- (iv) The normalized entry program. -/
  ratio : Program (RecordEntryQuery (Reference F arity record) d) F.K
    (recordEntryQueryBits (referenceBits F contextBits arity record)) E
  /-- (iv) Its correctness on complete tuples. -/
  ratio_eq : ∀ (reference : Reference F arity record) (z₀ : Fin (arity reference.val.1) → Fin d),
    List.ofFn z₀ = reference.val.2 → ∀ z : Fin (arity reference.val.1) → Fin d,
      ratio.run (reference, List.ofFn z) = record reference.val.1 z / record reference.val.1 z₀
  /-- (v) The scale program. -/
  scale : Program (Reference F arity record × F.K) F.K
    (prodBitEncoding (referenceBits F contextBits arity record) E) E
  /-- (v) Its correctness at the nonzero normalized sum. -/
  scale_eq : ∀ (reference : Reference F arity record) (z₀ : Fin (arity reference.val.1) → Fin d),
    List.ofFn z₀ = reference.val.2 →
      (∑ z, record reference.val.1 z) / record reference.val.1 z₀ ≠ 0 →
      scale.run (reference, (∑ z, record reference.val.1 z) / record reference.val.1 z₀) =
        scalar reference.val.1 * record reference.val.1 z₀ *
          ((∑ z, record reference.val.1 z) / record reference.val.1 z₀)

section Lists

/-- Every list of length `n` is `List.ofFn` of a tuple. -/
theorem exists_ofFn_eq {α : Type} {n : ℕ} (list : List α) (length : list.length = n) :
    ∃ z : Fin n → α, List.ofFn z = list := by
  subst length
  exact ⟨list.get, List.ofFn_get list⟩

/-- Mal'tsev frames are invariant under equality of arities. -/
theorem malTsevFrame_ofFn_cast {α : Type} {m n : ℕ} (h : m = n) {relation frame : List α → Prop}
    (hframe : MalTsevFrame (fun z : Fin m → α => relation (List.ofFn z))
      (fun z => frame (List.ofFn z))) :
    MalTsevFrame (fun z : Fin n → α => relation (List.ofFn z)) (fun z => frame (List.ofFn z)) := by
  subst h
  exact hframe

end Lists

namespace CommonEvaluation

variable {F} {d : ℕ} {inputBits : BitEncoding Input} {contextBits : BitEncoding Context} {value : Input → F.K}
variable (data : CommonEvaluation F inputBits contextBits d value)

local notation "Ref" => Reference F data.arity data.record
local notation "RefBits" => referenceBits F contextBits data.arity data.record

/-- The arity of the normalized record at a reference. -/
def refArity (reference : Ref) : ℕ := data.arity reference.val.1

/-- Without references, every record is zero. -/
theorem record_eq_zero_of_noReference (none : ¬ Nonempty Ref) (x : Context) :
    data.record x = 0 := by
  funext z
  by_contra live
  exact none ⟨⟨(x, List.ofFn z), z, rfl, live⟩⟩

/-- The normalized record at a reference is a nonzero multiple of a
member of the family. -/
theorem ratio_mem (reference : Ref) :
    (fun z : Fin (data.refArity reference) → Fin d => data.ratio.run (reference, List.ofFn z)) ∈
      data.family.scaled.functions (data.refArity reference) := by
  obtain ⟨z₀, hz₀, live⟩ := reference.property
  have nonzero : data.record reference.val.1 ≠ 0 := fun zero => live (by rw [zero]; rfl)
  rcases data.member reference.val.1 with zero | ⟨c, hc, f, hf, eq⟩
  · exact absurd zero nonzero
  refine ⟨((data.record reference.val.1 z₀)⁻¹ : (F.toMatrixValuePresentation d).K) * c, mul_ne_zero (inv_ne_zero live) hc, f, hf, ?_⟩
  funext z
  change data.ratio.run (reference, List.ofFn z) =
    ((data.record reference.val.1 z₀)⁻¹ : (F.toMatrixValuePresentation d).K) * c * f z
  have entry : data.record reference.val.1 z = c * f z := by rw [eq]; rfl
  refine (data.ratio_eq reference z₀ hz₀ z).trans ?_
  rw [entry]
  exact (div_eq_inv_mul _ _).trans (mul_assoc _ _ _).symm

/-- The support witness at a reference is the witness of its context. -/
def refWitness : Program Ref (List Unit × List (List (Fin d))) RefBits (physicalTypeSearchSourceEncoding d) :=
  data.witness.comp (projectFirst contextBits (listBitEncoding (finBitEncoding d))).restrictInput

/-- The reference witness is a sound support source. -/
theorem refWitness_sound (reference : Ref) :
    IsRecordSupportSource F RefBits data.ratio data.refArity
      (reference, data.refWitness.run reference) := by
  obtain ⟨z₀, hz₀, live⟩ := reference.property
  have sound := data.witness_sound reference.val.1
  refine ⟨sound.arity, fun row mem => (sound.rowLengths row mem).trans sound.arity.symm, ?_⟩
  have same : (fun z : Fin (data.arity reference.val.1) → Fin d => data.record reference.val.1 z ≠ 0) =
      (fun z => data.ratio.run (reference, List.ofFn z) ≠ 0) := by
    funext z
    rw [data.ratio_eq reference z₀ hz₀ z]
    apply propext
    constructor
    · intro h
      exact div_ne_zero h live
    · intro h zero
      apply h
      rw [zero, zero_div]
  have frame := sound.frame
  rw [same] at frame
  exact malTsevFrame_ofFn_cast (relation := fun list => data.ratio.run (reference, list) ≠ 0)
    (frame := fun list => list ∈ (data.witness.run reference.val.1).2) sound.arity.symm frame

/-- The ratio values lie in the ratio set. -/
theorem ratio_value_mem {ratios : Finset F.K}
    (mem : ∀ n (f : (Fin n → Fin d) → F.K), f ∈ data.family.scaled.functions n →
      ∀ a b, f a ≠ 0 → f b / f a ∈ ratios)
    (reference : Ref) (pre : List (Fin d)) (length : pre.length = data.refArity reference) :
    data.ratio.run (reference, pre) ∈ ratios := by
  obtain ⟨z₀, hz₀, live⟩ := reference.property
  obtain ⟨z, rfl⟩ := exists_ofFn_eq pre length
  have nonzero : data.record reference.val.1 ≠ 0 := fun zero => live (by rw [zero]; rfl)
  rcases data.member reference.val.1 with zero | scaled
  · exact absurd zero nonzero
  have read := mem _ _ scaled z₀ z live
  rwa [← data.ratio_eq reference z₀ hz₀ z] at read

/-- The uniform marginal height bound of the normalized record. -/
theorem exists_height :
    ∃ constant exponent : ℕ,
      RecordMarginalBitHeight F RefBits data.ratio data.refArity constant exponent := by
  classical
  obtain ⟨ratios, mem⟩ := exists_finite_scaled_ratios data.family data.finite
  have arityPoly := recordArity_poly_of_supportProgram F RefBits data.ratio data.refArity
    data.refWitness data.refWitness_sound
  apply recordMarginalBitHeight_of_sharedPowers F RefBits data.ratio data.refArity
    (commonDenominator (ratios.biUnion (F.toMatrixValuePresentation d).coordinateValues)) 1
    (commonNumeratorBound (ratios.biUnion (F.toMatrixValuePresentation d).coordinateValues)) 1
    (commonDenominator_pos _) Nat.one_pos (fun _ => 0) arityPoly (PolynomiallyBoundedBy.const 0)
  intro reference pre length
  simp only [pow_zero, one_mul]
  exact coordinateBound_of_mem_finset ratios (data.ratio_value_mem mem reference pre length)

/-- Theorem 12.10 with a fixed reference context for the descent. -/
theorem exists_sumProgram (default : Ref) :
    ∃ sum : Program Ref F.K RefBits E, ∀ reference,
      sum.run reference = ∑ z : Fin (data.refArity reference) → Fin d,
        data.ratio.run (reference, List.ofFn z) := by
  classical
  obtain ⟨op, malTsev, support, pairs⟩ :=
    ClosedRecordFamily.exists_commonMalTsev (F.toMatrixValuePresentation d) data.family data.finite
  have structureData : RecordMarginalStructure F RefBits op data.ratio data.refArity :=
    RecordMarginalStructure.of_scaledClosedFamily F RefBits data.ratio data.refArity data.family
      data.finite data.ratio_mem op support pairs
  obtain ⟨heightC, heightE, height⟩ := data.exists_height
  exact ⟨recordEntryWitnessEvaluatorProgram F RefBits ⟨0, data.alphabet_pos⟩ op data.ratio
      data.refArity malTsev structureData default height data.refWitness data.refWitness_sound,
    recordEntryWitnessEvaluatorProgram_exact F RefBits ⟨0, data.alphabet_pos⟩ op data.ratio
      data.refArity malTsev structureData default height data.refWitness data.refWitness_sound⟩

/-- The rows of the support witness. -/
def rowsProgram : Program Context (List (List (Fin d))) contextBits (listBitEncoding (listBitEncoding (finBitEncoding d))) :=
  (projectSecond (listBitEncoding unitBitEncoding) (listBitEncoding (listBitEncoding (finBitEncoding d)))).comp data.witness

/-- `true` exactly when the support witness stores no row. -/
def emptyProgram : Program Context Bool contextBits boolBitEncoding :=
  lessThan.comp (((lengthFramedList (listBitEncoding (finBitEncoding d))).comp data.rowsProgram).fanout
    (constant contextBits natBitEncoding 1))

/-- The context with the first stored row. -/
def rawReferenceProgram :
    Program Context (Context × List (Fin d)) contextBits (prodBitEncoding contextBits (listBitEncoding (finBitEncoding d))) :=
  (Program.identity contextBits).fanout
    ((selectFramedListGetD (listBitEncoding (finBitEncoding d)) []).comp
      ((constant contextBits natBitEncoding 0).fanout data.rowsProgram))

/-- The first stored row, or a fixed reference when no row is stored. -/
def chosenReferenceProgram (default : Ref) :
    Program Context (Context × List (Fin d)) contextBits (prodBitEncoding contextBits (listBitEncoding (finBitEncoding d))) :=
  (selectByBool (prodBitEncoding contextBits (listBitEncoding (finBitEncoding d)))).comp
    (data.emptyProgram.fanout
      ((constant contextBits (prodBitEncoding contextBits (listBitEncoding (finBitEncoding d))) default.val).fanout
        data.rawReferenceProgram))

/-- The chosen reference program picks a reference or the default. -/
theorem chosenReferenceProgram_run (default : Ref) (x : Context) :
    (data.chosenReferenceProgram default).run x =
      if (data.witness.run x).2.length < 1 then default.val
      else (x, (data.witness.run x).2[0]?.getD []) := by
  change (if decide ((data.witness.run x).2.length < 1) then default.val
    else (x, (data.witness.run x).2[0]?.getD [])) = _
  simp only [decide_eq_true_eq]

/-- The chosen reference is a valid reference. -/
theorem chosenReference_valid (default : Ref) (x : Context) :
    IsReference F data.arity data.record ((data.chosenReferenceProgram default).run x) := by
  rw [data.chosenReferenceProgram_run]
  split_ifs with empty
  · exact default.property
  · obtain ⟨row, rest, rows⟩ : ∃ row rest, (data.witness.run x).2 = row :: rest := by
      cases h : (data.witness.run x).2 with
      | nil => rw [h] at empty; simp at empty
      | cons row rest => exact ⟨row, rest, rfl⟩
    rw [rows]
    have sound := data.witness_sound x
    have mem : row ∈ (data.witness.run x).2 := by rw [rows]; exact List.mem_cons_self
    obtain ⟨z, hz⟩ := exists_ofFn_eq row (sound.rowLengths row mem)
    exact ⟨z, hz, sound.frame.subset z (hz ▸ mem)⟩

/-- The certified reference of a context. -/
def referenceProgram (default : Ref) : Program Context Ref contextBits RefBits :=
  (data.chosenReferenceProgram default).certifyOutput (data.chosenReference_valid default)

/-- The zero test on field values. -/
def nonzeroFlag (F : ExactFieldPresentation) :
    Program F.toValueCodecPresentation.K ℕ F.toValueCodecPresentation.bitEncoding natBitEncoding := by
  classical
  exact F.toValueCodecPresentation.fieldNonzeroFlagProgram

/-- The nonzero flag is positive iff the value is nonzero. -/
theorem nonzeroFlag_pos (F : ExactFieldPresentation) (v : F.toValueCodecPresentation.K) :
    0 < (nonzeroFlag F).run v ↔ v ≠ 0 := by
  classical
  unfold nonzeroFlag
  rw [Presentation.fieldNonzeroFlagProgram_run]
  split_ifs with h <;> simp [h]

/-- The guarded final answer from the normalized sum. -/
def answerProgram (default : Ref) (sum : Program Ref F.K RefBits E) :
    Program Context F.K contextBits E := by
  classical
  let reference := data.referenceProgram default
  let normalized := sum.comp reference
  let scaled := data.scale.comp (reference.fanout normalized)
  let live : Program Context Bool contextBits boolBitEncoding :=
    lessThan.comp ((constant contextBits natBitEncoding 0).fanout
      ((nonzeroFlag F).comp normalized))
  let zero := constant contextBits E 0
  let nonempty := (selectByBool E).comp (live.fanout (scaled.fanout zero))
  exact (selectByBool E).comp (data.emptyProgram.fanout (zero.fanout nonempty))

/-- The answer program computes the sum at the chosen reference. -/
theorem answerProgram_run (default : Ref) (sum : Program Ref F.K RefBits E)
    (exact : ∀ reference, sum.run reference = ∑ z : Fin (data.refArity reference) → Fin d,
      data.ratio.run (reference, List.ofFn z)) (x : Context) :
    (data.answerProgram default sum).run x = data.scalar x * ∑ z, data.record x z := by
  classical
  have sound := data.witness_sound x
  by_cases empty : (data.witness.run x).2.length < 1
  · have zero : data.record x = 0 := by
      funext z
      by_contra live
      obtain ⟨w, hw⟩ := sound.frame.nonempty_of_nonempty z live
      have : (data.witness.run x).2 = [] := List.eq_nil_of_length_eq_zero (by omega)
      rw [this] at hw
      exact List.not_mem_nil hw
    have run : (data.answerProgram default sum).run x = 0 := by
      change (if decide ((data.witness.run x).2.length < 1) then (0 : F.K) else _) = 0
      simp only [decide_eq_true_eq, empty, ↓reduceIte]
    rw [run, zero]
    simp
  · let reference := (data.referenceProgram default).run x
    have refVal : reference.val = (x, (data.witness.run x).2[0]?.getD []) := by
      change (data.chosenReferenceProgram default).run x = _
      rw [data.chosenReferenceProgram_run]
      simp only [empty, ↓reduceIte]
    obtain ⟨z₀, hz₀, live⟩ := reference.property
    have context : reference.val.1 = x := by rw [refVal]
    have normalized : sum.run reference =
        (∑ z, data.record reference.val.1 z) / data.record reference.val.1 z₀ := by
      rw [exact, Finset.sum_div]
      exact Finset.sum_congr rfl fun z _ => data.ratio_eq reference z₀ hz₀ z
    have run : (data.answerProgram default sum).run x =
        if 0 < (nonzeroFlag F).run (sum.run reference) then
          data.scale.run (reference, sum.run reference) else 0 := by
      change (if decide ((data.witness.run x).2.length < 1) then (0 : F.K) else
        (if decide (0 < (nonzeroFlag F).run (sum.run reference))
          then data.scale.run (reference, sum.run reference) else 0)) = _
      simp only [decide_eq_true_eq, empty, ↓reduceIte]
    rw [run]
    by_cases vanish : sum.run reference = 0
    · have flag : ¬ 0 < (nonzeroFlag F).run (sum.run reference) :=
        fun pos => (nonzeroFlag_pos F _).mp pos vanish
      simp only [flag, ↓reduceIte]
      rw [normalized, div_eq_zero_iff] at vanish
      rcases vanish with total | bad
      · rw [← context, total, mul_zero]
      · exact absurd bad live
    · have flag : 0 < (nonzeroFlag F).run (sum.run reference) := (nonzeroFlag_pos F _).mpr vanish
      simp only [flag, ↓reduceIte]
      rw [normalized] at vanish ⊢
      rw [data.scale_eq reference z₀ hz₀ vanish, ← context]
      field_simp

include data in
/-- **(Theorem 12.10).** The five hypotheses give one polynomial-time
program computing the exact value. -/
theorem exists_program : ∃ program : Program Input F.K inputBits E,
    ∀ input, program.run input = value input := by
  classical
  by_cases some : Nonempty Ref
  · obtain ⟨sum, exact⟩ := data.exists_sumProgram some.some
    refine ⟨(data.answerProgram some.some sum).comp data.compile, fun input => ?_⟩
    rw [data.value_eq input]
    exact data.answerProgram_run some.some sum exact (data.compile.run input)
  · refine ⟨constant inputBits E 0, fun input => ?_⟩
    rw [data.value_eq input, data.record_eq_zero_of_noReference some]
    simp only [Pi.zero_apply, Finset.sum_const_zero, mul_zero]
    rfl

end CommonEvaluation

end SymPlGH.Evaluation.Summation
