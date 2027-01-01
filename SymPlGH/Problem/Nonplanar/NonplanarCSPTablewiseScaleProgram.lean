module

public import SymPlGH.Problem.Nonplanar.NonplanarCSPTablewiseScale
public import SymPlGH.Problem.CSPMalTsevPaletteAdapterProgram
public import SymPlGH.Problem.CSPWholeFreeVariableScalar
public import SymPlGH.Statement.FieldListProductProgram
public import SymPlGH.Reduction.ProgramRecoveryFiniteQuery
public import SymPlGH.Complexity.Structured.Conditional
public import SymPlGH.Complexity.Structured.Natural

/-!
# Costed per-label scaling of a finite CSP language

The public constraint list supplies an ordered numeric label row.
A fixed finite branch program maps each legal label to its exact field
scalar, and the field-list product machine computes their correction.
Multiplication and division yield structured one-query reductions in
both directions when the scalars are nonzero.
-/

@[expose] public section

namespace SymPlGH.Problem
open SymPlGH.Statement
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Reduction.Exact
variable {d : ℕ}

/-- First-match lookup in a fixed numeric table. -/
def lookupPairs {F : Type*} (pairs : List (ℕ × F))
    (default : F) (index : ℕ) : F :=
  match pairs with
  | [] => default
  | (key, value) :: tail =>
      if index = key then value else lookupPairs tail default index

/-- A finite chain of numeric equality branches implements lookup
on arbitrary input labels. -/
noncomputable def lookupPairsProgram
    (P : Presentation d) (pairs : List (ℕ × P.K))
    (default : P.K) :
    Program ℕ P.K natBitEncoding P.bitEncoding :=
  match pairs with
  | [] => constant natBitEncoding P.bitEncoding default
  | (key, value) :: tail =>
      (selectByBool P.bitEncoding).comp
        ((equal.comp
          ((Program.identity natBitEncoding).fanout
            (constant natBitEncoding natBitEncoding key))).fanout
          ((constant natBitEncoding P.bitEncoding value).fanout
            (lookupPairsProgram P tail default)))

/-- The lookup program looks up the pairs. -/
@[simp] theorem lookupPairsProgram_run
    (P : Presentation d) (pairs : List (ℕ × P.K))
    (default : P.K) (index : ℕ) :
    (lookupPairsProgram P pairs default).run index =
      lookupPairs pairs default index := by
  induction pairs with
  | nil => simp [lookupPairsProgram, lookupPairs]
  | cons pair tail ih =>
      rcases pair with ⟨key, value⟩
      simp [lookupPairsProgram, lookupPairs, ih]



/-- Looking up a shifted index in a shifted list of index-value pairs returns the stored value. -/
theorem lookupPairs_ofFn_shift
    {F : Type*} (offset n : ℕ) (scale : Fin n → F)
    (default : F) (index : Fin n) :
    lookupPairs
      (List.ofFn fun i : Fin n => (offset + i.val, scale i))
      default (offset + index.val) = scale index := by
  induction n generalizing offset with
  | zero => exact index.elim0
  | succ n ih =>
      cases index using Fin.cases with
      | zero => simp [List.ofFn_succ, lookupPairs]
      | succ index =>
          simpa [List.ofFn_succ, lookupPairs,
            Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
            (ih (offset + 1) (fun i => scale i.succ) index)

/-- Looking up an index in the list of index-value pairs returns the stored value. -/
theorem lookupPairs_ofFn
    {F : Type*} (n : ℕ) (scale : Fin n → F)
    (default : F) (index : Fin n) :
    lookupPairs
      (List.ofFn fun i : Fin n => (i.val, scale i))
      default index.val = scale index := by
  simpa only [Nat.zero_add] using
    (lookupPairs_ofFn_shift 0 n scale default index)


/-- Read every numeric constraint label in public occurrence order. -/
noncomputable def CSP.RawInstance.constraintLabelRowProgram :
    Program CSP.RawInstance (List ℕ)
      CSP.RawInstance.complexityBitEncoding
      (listBitEncoding natBitEncoding) :=
  (mapFramedList CSP.RawConstraint.labelProgram).comp
    CSP.RawInstance.constraintsFrameProgram

/-- Running `CSP.RawInstance.constraintLabelRowProgram` on `code` returns `code.constraints.map
    CSP.RawConstraint.label`. -/
@[simp] theorem CSP.RawInstance.constraintLabelRowProgram_run
    (code : CSP.RawInstance) :
    CSP.RawInstance.constraintLabelRowProgram.run code =
      code.constraints.map CSP.RawConstraint.label := by
  simp [CSP.RawInstance.constraintLabelRowProgram]

/-- Fixed finite lookup of the scalar belonging to one legal language
label. Out-of-range labels receive the default one. -/
noncomputable def fixedLabelScaleProgram
    (P : Presentation d) (L : WeightedLanguage P.K d)
    (scale : Fin L.signatureCount → P.K) :
    Program ℕ P.K natBitEncoding P.bitEncoding :=
  lookupPairsProgram P
    (List.ofFn fun i : Fin L.signatureCount => (i.val, scale i)) 1

/-- Running `fixedLabelScaleProgram` on `label.val` returns `scale label`. -/
@[simp] theorem fixedLabelScaleProgram_run
    (P : Presentation d) (L : WeightedLanguage P.K d)
    (scale : Fin L.signatureCount → P.K)
    (label : Fin L.signatureCount) :
    (fixedLabelScaleProgram P L scale).run label.val =
      scale label := by
  simpa [fixedLabelScaleProgram] using
    (lookupPairs_ofFn L.signatureCount scale (1 : P.K) label)

/-- Multiply the scalars named by the public constraint label row. -/
noncomputable def CSP.RawInstance.tablewiseScalarProductProgram
    (P : Presentation d) (L : WeightedLanguage P.K d)
    (scale : Fin L.signatureCount → P.K) :
    Program CSP.RawInstance P.K
      CSP.RawInstance.complexityBitEncoding P.bitEncoding :=
  P.fieldListProduct.comp
    ((mapFramedList (fixedLabelScaleProgram P L scale)).comp
      CSP.RawInstance.constraintLabelRowProgram)

/-- The scaling program computes the product of the label scales over the constraints. -/
@[simp] theorem CSP.RawInstance.tablewiseScalarProductProgram_run
    (P : Presentation d) (L : WeightedLanguage P.K d)
    (scale : Fin L.signatureCount → P.K)
    (code : CSP.RawInstance)
    (hwell : code.WellFormed L.toIndexedArityFamily) :
    (CSP.RawInstance.tablewiseScalarProductProgram P L scale).run code =
      ∏ c : Fin code.constraints.length,
        scale (code.labelAt hwell c) := by
  simp only [CSP.RawInstance.tablewiseScalarProductProgram,
    Program.comp_run, P.fieldListProduct_run,
    mapFramedList_run,
    CSP.RawInstance.constraintLabelRowProgram_run,
    List.map_map, Function.comp_def]
  conv_lhs => rw [code.constraints_eq_ofFn_constraintAt]
  simp only [List.map_ofFn, List.prod_ofFn]
  apply Finset.prod_congr rfl
  intro c _
  exact fixedLabelScaleProgram_run P L scale
    (code.labelAt hwell c)


/-- Transport the raw scalar-product machine to a proof-erased checked
CSP input encoding on the same domain. -/
noncomputable def checkedRawCSPTablewiseScalarProductProgram
    (P : Presentation d) (L S : WeightedLanguage P.K d)
    (scale : Fin L.signatureCount → P.K) :
    Program (CheckedRawCSP S) P.K
      (checkedRawCSPBitEncoding S) P.bitEncoding := by
  let raw := CSP.RawInstance.tablewiseScalarProductProgram P L scale
  have hpoly : PolytimeComputable
      (checkedRawCSPBitEncoding S) P.bitEncoding
      (fun input : CheckedRawCSP S => raw.run input.val) := by
    apply PolytimeComputable.transport_encoding
      (inputMap := fun input : CheckedRawCSP S => input.val)
      (function := fun input : CheckedRawCSP S => raw.run input.val)
      (raw := raw.polytime)
    · intro input
      rfl
    · intro input
      rfl
  exact Program.ofPolytime (checkedRawCSPBitEncoding S)
    P.bitEncoding (fun input : CheckedRawCSP S => raw.run input.val) hpoly

/-- Running `checkedRawCSPTablewiseScalarProductProgram` on `input` returns `∏ c : Fin
    input.val.constraints.length, scale (input.val.labelAt hwell c)`. -/
@[simp] theorem checkedRawCSPTablewiseScalarProductProgram_run
    (P : Presentation d) (L S : WeightedLanguage P.K d)
    (scale : Fin L.signatureCount → P.K)
    (input : CheckedRawCSP S)
    (hwell : input.val.WellFormed L.toIndexedArityFamily) :
    (checkedRawCSPTablewiseScalarProductProgram
      P L S scale).run input =
      ∏ c : Fin input.val.constraints.length,
        scale (input.val.labelAt hwell c) := by
  change (CSP.RawInstance.tablewiseScalarProductProgram
    P L scale).run input.val = _
  exact CSP.RawInstance.tablewiseScalarProductProgram_run
    P L scale input.val hwell

/-- Multiply an oracle answer by the source-paid label product. -/
noncomputable def scaleCheckedCSPTablewiseAnswerProgram
    (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (scale : Fin L.signatureCount → P.K) :
    Program (CheckedRawCSP (L.scaleByLabel scale) × P.K) P.K
      (prodBitEncoding
        (checkedRawCSPBitEncoding (L.scaleByLabel scale))
        P.bitEncoding) P.bitEncoding := by
  let I := checkedRawCSPBitEncoding (L.scaleByLabel scale)
  let input := prodBitEncoding I P.bitEncoding
  let query : Program (CheckedRawCSP (L.scaleByLabel scale) × P.K)
      (CheckedRawCSP (L.scaleByLabel scale)) input I :=
    projectFirst I P.bitEncoding
  let answer : Program (CheckedRawCSP (L.scaleByLabel scale) × P.K)
      P.K input P.bitEncoding :=
    projectSecond I P.bitEncoding
  let scalarProduct :=
    (checkedRawCSPTablewiseScalarProductProgram P L
      (L.scaleByLabel scale) scale).comp query
  exact P.multiplicationProgram.comp (scalarProduct.fanout answer)

/-- Running `scaleCheckedCSPTablewiseAnswerProgram` on `(input, answer)` returns `(∏ c : Fin
    input.val.constraints.length, scale (input.val.labelAt input.property c)) * answer`. -/
@[simp] theorem scaleCheckedCSPTablewiseAnswerProgram_run
    (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (scale : Fin L.signatureCount → P.K)
    (input : CheckedRawCSP (L.scaleByLabel scale))
    (answer : P.K) :
    (scaleCheckedCSPTablewiseAnswerProgram P L scale).run
        (input, answer) =
      (∏ c : Fin input.val.constraints.length,
        scale (input.val.labelAt input.property c)) * answer := by
  simp only [scaleCheckedCSPTablewiseAnswerProgram,
    Program.comp_run, Program.fanout_run,
    projectFirst_run, projectSecond_run,
    P.multiplicationProgram_run]
  rw [checkedRawCSPTablewiseScalarProductProgram_run
    P L (L.scaleByLabel scale) scale input input.property]


/-- Divide a scaled oracle answer by the source-paid label product. -/
noncomputable def unscaleCheckedCSPTablewiseAnswerProgram
    (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (scale : Fin L.signatureCount → P.K) :
    Program (CheckedRawCSP L × P.K) P.K
      (prodBitEncoding (checkedRawCSPBitEncoding L)
        P.bitEncoding) P.bitEncoding := by
  let I := checkedRawCSPBitEncoding L
  let input := prodBitEncoding I P.bitEncoding
  let query : Program (CheckedRawCSP L × P.K)
      (CheckedRawCSP L) input I :=
    projectFirst I P.bitEncoding
  let answer : Program (CheckedRawCSP L × P.K)
      P.K input P.bitEncoding :=
    projectSecond I P.bitEncoding
  let scalarProduct : Program (CheckedRawCSP L) P.K
      I P.bitEncoding :=
    checkedRawCSPTablewiseScalarProductProgram P L L scale
  exact P.divisionProgram.comp
    (answer.fanout (scalarProduct.comp query))

/-- Running `unscaleCheckedCSPTablewiseAnswerProgram` on `(input, answer)` returns `answer / (∏ c :
    Fin input.val.constraints.length, scale (input.val.labelAt input.property c))`. -/
@[simp] theorem unscaleCheckedCSPTablewiseAnswerProgram_run
    (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (scale : Fin L.signatureCount → P.K)
    (input : CheckedRawCSP L)
    (answer : P.K) :
    (unscaleCheckedCSPTablewiseAnswerProgram P L scale).run
        (input, answer) =
      answer / (∏ c : Fin input.val.constraints.length,
        scale (input.val.labelAt input.property c)) := by
  simp only [unscaleCheckedCSPTablewiseAnswerProgram,
    Program.comp_run, Program.fanout_run,
    projectSecond_run, P.divisionProgram_run]
  rw [projectFirst_run,
    checkedRawCSPTablewiseScalarProductProgram_run
      P L L scale input input.property]

/-- With nonzero scales, the original language reduces to the scaled
language by one checked query and costed division recovery. -/
noncomputable def checkedRawCSPTablewiseUnscaleStructuredFiniteQuery
    (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (scale : Fin L.signatureCount → P.K)
    (hscale : ∀ label, scale label ≠ 0) :
    StructuredFiniteQuery
      (checkedRawCSPBitEncoding L)
      (checkedRawCSPBitEncoding (L.scaleByLabel scale))
      P.bitEncoding P.bitEncoding
      (checkedRawCSPPartition L)
      (checkedRawCSPPartition (L.scaleByLabel scale)) :=
  ({ transformProgram :=
       Program.identity (checkedRawCSPBitEncoding L)
     recoverProgram :=
       unscaleCheckedCSPTablewiseAnswerProgram P L scale
     correct := fun source => by
       rw [unscaleCheckedCSPTablewiseAnswerProgram_run]
       change
         (source.val.denoteWeighted
           (L.scaleByLabel scale) source.property).partitionFunction /
           (∏ c : Fin source.val.constraints.length,
             scale (source.val.labelAt source.property c)) =
         (source.val.denoteWeighted L source.property).partitionFunction
       rw [CSP.RawInstance.partitionFunction_scaleByLabel]
       have hprod :
           (∏ c : Fin source.val.constraints.length,
             scale (source.val.labelAt source.property c)) ≠ 0 := by
         apply Finset.prod_ne_zero_iff.mpr
         intro c _
         exact hscale _
       exact mul_div_cancel_left₀ _ hprod } :
    ProgramRecovery
      (checkedRawCSPBitEncoding L)
      (checkedRawCSPBitEncoding (L.scaleByLabel scale))
      P.bitEncoding P.bitEncoding
      (checkedRawCSPPartition L)
      (checkedRawCSPPartition (L.scaleByLabel scale))).toStructuredFiniteQuery 0


/-- With nonzero scales, hardness of the original language transfers
to the scaled language. -/
theorem checkedRawCSPStructuredTuringHard_tablewiseScaled_of_source
    (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (scale : Fin L.signatureCount → P.K)
    (hscale : ∀ label, scale label ≠ 0)
    (hsource : CheckedRawCSPStructuredTuringHard P L) :
    CheckedRawCSPStructuredTuringHard
      P (L.scaleByLabel scale) := by
  intro problem
  obtain ⟨outer⟩ := hsource problem
  have hquery : StructuredFiniteQuery
      (CSP.RawInstance.checkedComplexityBitEncoding
        L.toIndexedArityFamily)
      (CSP.RawInstance.checkedComplexityBitEncoding
        (L.scaleByLabel scale).toIndexedArityFamily)
      P.bitEncoding P.bitEncoding
      (checkedRawCSPPartition L)
      (checkedRawCSPPartition (L.scaleByLabel scale)) := by
    simpa only [checkedRawCSPBitEncoding_eq_checkedComplexity]
      using checkedRawCSPTablewiseUnscaleStructuredFiniteQuery
        P L scale hscale
  exact ⟨outer.compOfOracleOutputSize hquery []
    (checkedRawCSP_coordinatePolynomialOutputSize
      P (L.scaleByLabel scale))⟩

end SymPlGH.Problem
