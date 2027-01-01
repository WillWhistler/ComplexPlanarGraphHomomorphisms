module

public import SymPlGH.Paper.Witnesses.PinnedPrimaryPalette

/-!
# The query from pinned inputs to the pinned completed palette

Lemma 11.4 with terminals. A pinned input of the phased block is
sent to its pinned completed input (`pinnedResidueInput`): the same graph, and
at every vertex the field of its pin code and degree residue. The answer is
multiplied by the reference divisors of the free vertices
(`pinnedValue_eq_factor_mul`).

* `pinnedInputBits D`: the fielded input bits of `pointedPinPresentation D`,
  restricted to at most one pin per vertex.
* `pinnedResidueInputProgram D`: the polynomial-time compiler.
* `pinnedToResidueFiniteQuery D`: the structured query with one oracle call.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.Witnesses

open PlanarCounting.Statement SymPlGH.TwoSorted
open SymPlGH SymPlGH.Bridge SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Reduction.Exact
open scoped BigOperators

variable {F : ExactFieldPresentation} {l r q : ℕ} (D : TwinPhaseCompletionData F l r q q)

abbrev NatBits_pinnedPrimaryQuery := natBitEncoding
abbrev RowBits_pinnedPrimaryQuery := listBitEncoding NatBits_pinnedPrimaryQuery
abbrev RowsBits_pinnedPrimaryQuery := listBitEncoding RowBits_pinnedPrimaryQuery
abbrev PlaneBits_pinnedPrimaryQuery := bitizedEncoding encodePlaneInput encodePlaneInput_injective

/-- The bits of a pinned input: the fielded input word of `pointedPinPresentation D`;
the bound of one pin per vertex carries no bits. -/
def pinnedInputBits : BitEncoding (PinnedInput D) :=
  BitEncoding.restrict (fieldedInputBits (pointedPinPresentation D)) (IsPinnedInput D)

/-! ### One row -/

/-- The mark of one vertex from its incidence row and its pin row: the residue
of the degree plus `h` times the pin code, the code being `0` for no pin and
`1 + x` for a pin to `x`. -/
def pinRowProgram (h : ℕ) :
    Program (List ℕ × List ℕ) (List ℕ) (prodBitEncoding RowBits_pinnedPrimaryQuery RowBits_pinnedPrimaryQuery) RowBits_pinnedPrimaryQuery :=
  let I := prodBitEncoding RowBits_pinnedPrimaryQuery RowBits_pinnedPrimaryQuery
  let incLen := unaryToBinary.comp ((framedListLengthUnary NatBits_pinnedPrimaryQuery).comp
      (projectFirst RowBits_pinnedPrimaryQuery RowBits_pinnedPrimaryQuery))
  let res := (projectSecond NatBits_pinnedPrimaryQuery NatBits_pinnedPrimaryQuery).comp
      (naturalDivMod.comp (incLen.fanout (constant I NatBits_pinnedPrimaryQuery h)))
  let markLen := unaryToBinary.comp ((framedListLengthUnary NatBits_pinnedPrimaryQuery).comp
      (projectSecond RowBits_pinnedPrimaryQuery RowBits_pinnedPrimaryQuery))
  let markSum := naturalListSum.comp (projectSecond RowBits_pinnedPrimaryQuery RowBits_pinnedPrimaryQuery)
  let code := naturalListSum.comp
    ((consFramedList NatBits_pinnedPrimaryQuery).comp (markLen.fanout ((singletonFramedList NatBits_pinnedPrimaryQuery).comp markSum)))
  let scaled := naturalListProduct.comp
    ((consFramedList NatBits_pinnedPrimaryQuery).comp ((constant I NatBits_pinnedPrimaryQuery h).fanout
        ((singletonFramedList NatBits_pinnedPrimaryQuery).comp code)))
  let index := naturalListSum.comp
    ((consFramedList NatBits_pinnedPrimaryQuery).comp (res.fanout ((singletonFramedList NatBits_pinnedPrimaryQuery).comp scaled)))
  (singletonFramedList NatBits_pinnedPrimaryQuery).comp index

@[simp] theorem pinRowProgram_run (h : ℕ) (inc marks : List ℕ) :
    (pinRowProgram h).run (inc, marks) = [inc.length % h + h * (marks.length + marks.sum)] := by
  simp [pinRowProgram]

/-- The rows of one shore. -/
def pinRowsProgram (h : ℕ) :
    Program (MarkRows × MarkRows) MarkRows (prodBitEncoding RowsBits_pinnedPrimaryQuery RowsBits_pinnedPrimaryQuery) RowsBits_pinnedPrimaryQuery :=
  (mapFramedList (pinRowProgram h)).comp (zipFramedListsWithDefault RowBits_pinnedPrimaryQuery RowBits_pinnedPrimaryQuery [])

theorem pinRowsProgram_run (h : ℕ) (inc marks : MarkRows) :
    (pinRowsProgram h).run (inc, marks) =
      inc.mapIdx fun index row => [row.length % h + h * ((marks[index]?.getD []).length +
        (marks[index]?.getD []).sum)] := by
  simp only [pinRowsProgram, Program.comp_run, zipFramedListsWithDefault_run]
  erw [mapFramedList_run]
  apply List.ext_getElem (by simp)
  intro i _ _
  simp

/-! ### The record of the pinned completed input -/

/-- The numeric record of the pinned completed input, computed from the record
of the pinned input and the incidence rows of its graph. -/
def pinRecordProgram :
    Program (FieldedInput (pointedPinPresentation D)) (PlaneInput × (MarkRows × MarkRows))
      (fieldedInputBits (pointedPinPresentation D)) canonicalRecordBits :=
  let src := fieldedCanonicalRecordProgram (pointedPinPresentation D)
  let inc := incidenceGaugeRecordProgram.comp (fieldedGraphProgram (pointedPinPresentation D))
  let incRows := (projectSecond PlaneBits_pinnedPrimaryQuery (prodBitEncoding RowsBits_pinnedPrimaryQuery RowsBits_pinnedPrimaryQuery)).comp inc
  let markRows := (projectSecond PlaneBits_pinnedPrimaryQuery (prodBitEncoding RowsBits_pinnedPrimaryQuery RowsBits_pinnedPrimaryQuery)).comp src
  let left := (pinRowsProgram D.period).comp
    (((projectFirst RowsBits_pinnedPrimaryQuery RowsBits_pinnedPrimaryQuery).comp incRows).fanout
        ((projectFirst RowsBits_pinnedPrimaryQuery RowsBits_pinnedPrimaryQuery).comp markRows))
  let right := (pinRowsProgram D.period).comp
    (((projectSecond RowsBits_pinnedPrimaryQuery RowsBits_pinnedPrimaryQuery).comp incRows).fanout
        ((projectSecond RowsBits_pinnedPrimaryQuery RowsBits_pinnedPrimaryQuery).comp markRows))
  ((projectFirst PlaneBits_pinnedPrimaryQuery (prodBitEncoding RowsBits_pinnedPrimaryQuery RowsBits_pinnedPrimaryQuery)).comp src).fanout (left.fanout right)

theorem leftMark_val (c : Fin (l + 1)) (j : Fin D.period) :
    (leftMark D c j).val = j.val + D.period * c.val := by
  simp [leftMark, finProdFinEquiv]

theorem rightMark_val (c : Fin (r + 1)) (j : Fin D.period) :
    (rightMark D c j).val = j.val + D.period * c.val := by
  simp [rightMark, finProdFinEquiv]

theorem pinMarkCode_val_of_row {n m : ℕ} (e : m = n) (marks : List (Fin m)) (h : marks.length ≤ 1) :
    (pinMarkCode ((marks.head?).map (Fin.cast e))).val = (marks.map Fin.val).length +
        (marks.map Fin.val).sum := by
  rcases eq_nil_or_singleton_of_length_le_one marks h with rfl | ⟨a, rfl⟩
  · rfl
  · simp [pinMarkCode, add_comm]

theorem pinRecordProgram_run (input : PinnedInput D) :
    (pinRecordProgram D).run input.val = (pinnedResidueInput D input).val.publicRecord := by
  obtain ⟨input, hleft, hright⟩ := input
  have hinc : ((projectSecond PlaneBits_pinnedPrimaryQuery (prodBitEncoding RowsBits_pinnedPrimaryQuery RowsBits_pinnedPrimaryQuery)).comp
      (incidenceGaugeRecordProgram.comp (fieldedGraphProgram (pointedPinPresentation D)))).run input
          =
      (input.graph.val.leftIncidenceRows, input.graph.val.rightIncidenceRows) := by
    change (incidenceGaugeRecord ((fieldedGraphProgram (pointedPinPresentation D)).run input)).2 = _
    rw [fieldedGraphProgram_run]
    rfl
  simp only [pinRecordProgram, Program.comp_run, Program.fanout_run,
      fieldedCanonicalRecordProgram_run,
    projectFirst_run, projectSecond_run, pinRowsProgram_run]
  rw [hinc]
  unfold FieldedInput.publicRecord pinnedResidueInput
  rw [GraphCode.leftIncidenceRows_eq_ofFn, GraphCode.rightIncidenceRows_eq_ofFn]
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · apply List.ext_getElem (by simp)
    intro i h1 h2
    simp only [List.getElem_mapIdx, List.getElem_ofFn, List.length_replicate, List.map_cons,
        List.map_nil,
      List.getElem?_ofFn]
    have hi : i < input.graph.val.leftVertices := by simpa using h2
    simp only [hi, dite_true, Option.getD_some, leftMark_val, degreeResidue']
    rw [show (pinMarkCode (leftPin D input ⟨i, hi⟩)).val = _ from
      pinMarkCode_val_of_row (pointedPin_leftFields_length D) _ (hleft ⟨i, hi⟩)]
  · apply List.ext_getElem (by simp)
    intro i h1 h2
    simp only [List.getElem_mapIdx, List.getElem_ofFn, List.length_replicate, List.map_cons,
        List.map_nil,
      List.getElem?_ofFn]
    have hi : i < input.graph.val.rightVertices := by simpa using h2
    simp only [hi, dite_true, Option.getD_some, rightMark_val, degreeResidue']
    rw [show (pinMarkCode (rightPin D input ⟨i, hi⟩)).val = _ from
      pinMarkCode_val_of_row (pointedPin_rightFields_length D) _ (hright ⟨i, hi⟩)]

/-- The compiler from pinned inputs to pinned completed inputs. -/
def pinnedResidueInputProgram :
    Program (PinnedInput D) (ResidueInput (pinnedPalette D)) (pinnedInputBits D)
      (residueInputBits (pinnedPalette D)) := by
  let record := (pinRecordProgram D).restrictInput (predicate := IsPinnedInput D)
  let certified := record.certifyOutput (predicate := FieldedRecordValid (pinnedPresentation D)) (by
    intro input
    change FieldedRecordValid _ ((pinRecordProgram D).run input.val)
    rw [pinRecordProgram_run]
    exact (pinnedResidueInput D input).val.publicRecord_valid)
  have same (input : PinnedInput D) :
      ((certifiedRecordToFieldedProgram (pinnedPresentation D)).comp certified).run input =
        (pinnedResidueInput D input).val := by
    apply FieldedInput.publicRecord_injective (pinnedPresentation D)
    change (CertifiedFieldedRecord.toFieldedInput (certified.run input)).publicRecord = _
    rw [CertifiedFieldedRecord.toFieldedInput_publicRecord]
    exact pinRecordProgram_run D input
  exact ((certifiedRecordToFieldedProgram (pinnedPresentation D)).comp certified).certifyOutput
    (predicate := (pinnedPalette D).Law) (fun input => by
      rw [same]
      exact (pinnedResidueInput D input).property)

@[simp] theorem pinnedResidueInputProgram_run (input : PinnedInput D) :
    (pinnedResidueInputProgram D).run input = pinnedResidueInput D input := by
  apply Subtype.ext
  apply FieldedInput.publicRecord_injective (pinnedPresentation D)
  change (CertifiedFieldedRecord.toFieldedInput _).publicRecord = _
  rw [CertifiedFieldedRecord.toFieldedInput_publicRecord]
  exact pinRecordProgram_run D input

/-! ### The scalar of a pinned completed input -/

abbrev ValueBits_pinnedPrimaryQuery (F : ExactFieldPresentation) := valueBitEncoding F.toValueCodecPresentation

/-- The scalar of the first mark of a row, read from a fixed table; `1` past
its end. -/
def rowScalarProgram (table : List F.K) : Program (List ℕ) F.K RowBits_pinnedPrimaryQuery (ValueBits_pinnedPrimaryQuery F) := by
  let first := (selectFramedListGetD natBitEncoding 0).comp
    ((constant RowBits_pinnedPrimaryQuery natBitEncoding 0).fanout (Program.identity RowBits_pinnedPrimaryQuery))
  let values := constant RowBits_pinnedPrimaryQuery (listBitEncoding (ValueBits_pinnedPrimaryQuery F)) table
  exact (selectFramedListGetD (ValueBits_pinnedPrimaryQuery F) 1).comp (first.fanout values)

theorem rowScalarProgram_run (table : List F.K) (k : ℕ) :
    (rowScalarProgram table).run [k] = table[k]?.getD 1 := by
  simp only [rowScalarProgram, Program.comp_run, Program.fanout_run, selectFramedListGetD_run,
    constant_run, Program.identity_run]
  rfl

/-- The product of the scalars of the first marks of all rows. -/
def rowsScalarProgram (table : List F.K) : Program MarkRows F.K RowsBits_pinnedPrimaryQuery (ValueBits_pinnedPrimaryQuery F) :=
  (bitizedFieldListProductProgram F.toValueCodecPresentation).comp
      (mapFramedList (rowScalarProgram table))

/-- The table of divisors of the left fields. -/
def leftDivisorTable : List F.K :=
  List.ofFn fun k : Fin ((l + 1) * D.period) =>
    shoreDivisor D.leftResidueDivisor (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2

/-- The table of divisors of the right fields. -/
def rightDivisorTable : List F.K :=
  List.ofFn fun k : Fin ((r + 1) * D.period) =>
    shoreDivisor D.rightResidueDivisor (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2

theorem leftDivisorTable_get (c : Fin (l + 1)) (j : Fin D.period) :
    (leftDivisorTable D)[(leftMark D c j).val]?.getD 1 = shoreDivisor D.leftResidueDivisor c j := by
  have hk : (leftMark D c j).val < (l + 1) * D.period :=
    lt_of_lt_of_eq (leftMark D c j).isLt (pinned_leftFields_length D)
  simp only [leftDivisorTable, List.getElem?_ofFn, hk, dite_true, Option.getD_some]
  have : (⟨(leftMark D c j).val, hk⟩ : Fin ((l + 1) * D.period)) = finProdFinEquiv (c, j) := by
    ext
    simp [leftMark]
  rw [this, Equiv.symm_apply_apply]

theorem rightDivisorTable_get (c : Fin (r + 1)) (j : Fin D.period) :
    (rightDivisorTable D)[(rightMark D c j).val]?.getD 1 =
        shoreDivisor D.rightResidueDivisor c j := by
  have hk : (rightMark D c j).val < (r + 1) * D.period :=
    lt_of_lt_of_eq (rightMark D c j).isLt (pinned_rightFields_length D)
  simp only [rightDivisorTable, List.getElem?_ofFn, hk, dite_true, Option.getD_some]
  have : (⟨(rightMark D c j).val, hk⟩ : Fin ((r + 1) * D.period)) = finProdFinEquiv (c, j) := by
    ext
    simp [rightMark]
  rw [this, Equiv.symm_apply_apply]

/-- The scalar of a pinned completed input, read from its mark rows. -/
def pinnedFactorProgram :
    Program (ResidueInput (pinnedPalette D)) F.K (residueInputBits (pinnedPalette D))
        (ValueBits_pinnedPrimaryQuery F) := by
  let record := (fieldedCanonicalRecordProgram (pinnedPresentation D)).restrictInput
    (predicate := (pinnedPalette D).Law)
  let rows := (projectSecond PlaneBits_pinnedPrimaryQuery (prodBitEncoding RowsBits_pinnedPrimaryQuery RowsBits_pinnedPrimaryQuery)).comp record
  let left := (rowsScalarProgram (leftDivisorTable D)).comp
      ((projectFirst RowsBits_pinnedPrimaryQuery RowsBits_pinnedPrimaryQuery).comp rows)
  let right := (rowsScalarProgram (rightDivisorTable D)).comp
      ((projectSecond RowsBits_pinnedPrimaryQuery RowsBits_pinnedPrimaryQuery).comp rows)
  exact (bitizedFieldMultiplicationProgram F.toValueCodecPresentation).comp (left.fanout right)

theorem pinnedFactorProgram_run (input : PinnedInput D) :
    (pinnedFactorProgram D).run (pinnedResidueInput D input) = pinnedFactor D input := by
  change (rowsScalarProgram (leftDivisorTable D)).run
      ((fieldedCanonicalRecordProgram (pinnedPresentation D)).run
          (pinnedResidueInput D input).val).2.1 *
    (rowsScalarProgram (rightDivisorTable D)).run
      ((fieldedCanonicalRecordProgram (pinnedPresentation D)).run
          (pinnedResidueInput D input).val).2.2 = _
  rw [fieldedCanonicalRecordProgram_run]
  simp only [rowsScalarProgram, Program.comp_run, bitizedFieldListProductProgram_run]
  erw [mapFramedList_run, mapFramedList_run]
  simp only [FieldedInput.publicRecord, pinnedResidueInput, List.map_ofFn, Function.comp_def,
      List.map_cons,
    List.map_nil, rowScalarProgram_run, leftDivisorTable_get, rightDivisorTable_get]
  exact congrArg₂ (fun a b : F.K => a * b) List.prod_ofFn List.prod_ofFn

/-! ### The query -/

/-- **The query from pinned inputs to the pinned completed palette** (Section 11 with terminals): one query, the
pinned completed input, whose answer is multiplied by the reference divisors of the free vertices. -/
def pinnedToResidueFiniteQuery :
    StructuredFiniteQuery (pinnedInputBits D) (residueInputBits (pinnedPalette D)) (ValueBits_pinnedPrimaryQuery F)
        (ValueBits_pinnedPrimaryQuery F)
      (pinnedPhysicalValue D) (residueValue (pinnedPalette D)) := by
  let I := pinnedInputBits D
  let V := ValueBits_pinnedPrimaryQuery F
  let factor := (pinnedFactorProgram D).comp ((pinnedResidueInputProgram D).comp (projectFirst I V))
  let reduction : ProgramRecovery I (residueInputBits (pinnedPalette D)) V V
      (pinnedPhysicalValue D) (residueValue (pinnedPalette D)) :=
    { transformProgram := pinnedResidueInputProgram D
      recoverProgram := (bitizedFieldMultiplicationProgram F.toValueCodecPresentation).comp
        (factor.fanout (projectSecond I V))
      correct := by
        intro input
        change (pinnedFactorProgram D).run ((pinnedResidueInputProgram D).run input) *
          pinnedCompletedValue D ((pinnedResidueInputProgram D).run input) = _
        rw [pinnedResidueInputProgram_run, pinnedFactorProgram_run, pinnedValue_eq_factor_mul] }
  exact reduction.toStructuredFiniteQuery 0

theorem pinnedToResidueFiniteQuery_queries (input : PinnedInput D) :
    ((pinnedToResidueFiniteQuery D).queries input).length = 1 := rfl

end SymPlGH.Paper.Witnesses
