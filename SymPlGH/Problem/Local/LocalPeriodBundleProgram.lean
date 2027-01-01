module

public import SymPlGH.Problem.Local.LocalPeriodBalanced
public import SymPlGH.Problem.TwoSorted.TwoSortedFieldedPublicWriter
public import SymPlGH.Complexity.Structured.NaturalMultiplication
public import SymPlGH.Complexity.Structured.UnaryBoundedConversion

/-!
# Standard-TM2 periodic bundle completion

The bounded solver counts are converted to unary copy counts using the
fixed period and a fixed cap. The plane writer expands the original
edge list and keeps both mark tables in their original vertex order.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH SymPlGH.Bridge SymPlGH.Complexity.Structured
open SymPlGH.Reduction.Exact

variable {l r : ℕ} {P : Presentation l r} (R : ResiduePalette P) (period : ℕ)

abbrev countBound :=
  Nat.lcm (reducedShoreOrder R.leftOrder period) (reducedShoreOrder R.rightOrder period)

def bundleMultiplicityProgram (period cap : ℕ) :
    Program ℕ ℕ natBitEncoding unaryNatBitEncoding := by
  let product := multiplication.comp
    ((constant natBitEncoding natBitEncoding period).fanout (Program.identity natBitEncoding))
  let copies := add.comp ((constant natBitEncoding natBitEncoding 1).fanout product)
  exact boundedBinaryToUnary.comp
    (copies.fanout (constant natBitEncoding unaryNatBitEncoding (1 + period * cap)))

private theorem bundleMultiplicityProgram_run (period cap count : ℕ) (bounded : count ≤ cap) :
    (bundleMultiplicityProgram period cap).run count = 1 + period * count := by
  have bound := Nat.add_le_add_left (Nat.mul_le_mul_left period bounded) 1
  simp [bundleMultiplicityProgram, min_eq_left bound]

def localPeriodMultiplicities (input : BalancedPeriodInput R period) : EdgeMultiplicityInput :=
  ⟨(input.val.graph, ((localPeriodBundleCountsProgram R period).run input).map
      (bundleMultiplicityProgram period (countBound R period)).run),
    by
      rw [List.length_map]
      exact (localPeriodBundleCountsProgram_exact R period input).1⟩

private theorem localPeriodMultiplicities_countAt (input : BalancedPeriodInput R period)
    (e : Fin input.val.graph.val.edges.length) :
    (localPeriodMultiplicities R period input).countAt e = 1 + period * localPeriodBundleCount R period input e := by
  let word := (localPeriodBundleCountsProgram R period).run input
  have index : e.val < word.length :=
    (localPeriodBundleCountsProgram_exact R period input).1.symm ▸ e.isLt
  have bounded := (localPeriodBundleCountsProgram_exact R period input).2.1
    word[e.val] (List.getElem_mem index)
  have mappedIndex : e.val < (word.map (bundleMultiplicityProgram period (countBound R period)).run).length := by
    simpa only [List.length_map] using index
  change (word.map (bundleMultiplicityProgram period (countBound R period)).run)[e.val]'mappedIndex =
    1 + period * word[e.val]?.getD 0
  rw [List.getElem_map, List.getElem?_eq_getElem index, Option.getD_some]
  exact bundleMultiplicityProgram_run period (countBound R period) _ bounded.le

def localPeriodMultiplicitiesProgram :
    Program (BalancedPeriodInput R period) EdgeMultiplicityInput
      (balancedPeriodInputBits R period) edgeMultiplicityBits := by
  let graph := (fieldedGraphProgram P).restrictInput (predicate := HasBalancedPeriodDemands R period)
  let copies := (mapFramedList (bundleMultiplicityProgram period (countBound R period))).comp
    (localPeriodBundleCountsProgram R period)
  let raw := graph.fanout copies
  have hvalue (input : BalancedPeriodInput R period) :
      raw.run input = (localPeriodMultiplicities R period input).val := by
    change ((fieldedGraphProgram P).run input.val,
      (mapFramedList (bundleMultiplicityProgram period (countBound R period))).run
        ((localPeriodBundleCountsProgram R period).run input)) = _
    rw [fieldedGraphProgram_run, mapFramedList_run]
    rfl
  exact (raw.certifyOutput (fun input => hvalue input ▸ (localPeriodMultiplicities R period input).property))
    |>.transport (localPeriodMultiplicities R period) (fun input => Subtype.ext (hvalue input))

def localPeriodGraphProgram :
    Program (BalancedPeriodInput R period) PlaneInput
      (balancedPeriodInputBits R period) publicInputBits :=
  countedReplicationProgram.comp (localPeriodMultiplicitiesProgram R period)

theorem localPeriodGraphProgram_run (input : BalancedPeriodInput R period) :
    (localPeriodGraphProgram R period).run input = (localPeriodBundleResult R period input).val.graph := by
  change input.val.graph.replicateEdgeOccurrences (localPeriodMultiplicities R period input).countAt =
    input.val.graph.replicateEdgeOccurrences (fun e => 1 + period * localPeriodBundleCount R period input e)
  rw [funext (localPeriodMultiplicities_countAt R period input)]

set_option backward.proofsInPublic true in
def localPeriodFieldedProgram :
    Program (BalancedPeriodInput R period) (FieldedInput P)
      (balancedPeriodInputBits R period) (fieldedInputBits P) := by
  let read := (fieldedCanonicalRecordProgram P).restrictInput (predicate := HasBalancedPeriodDemands R period)
  let rows := listBitEncoding (listBitEncoding natBitEncoding)
  let marks := (projectSecond publicInputBits (prodBitEncoding rows rows)).comp read
  let raw := (localPeriodGraphProgram R period).fanout marks
  have hrecord (input : BalancedPeriodInput R period) :
      raw.run input = (localPeriodBundleResult R period input).val.publicRecord := by
    change ((localPeriodGraphProgram R period).run input, ((fieldedCanonicalRecordProgram P).run input.val).2) = _
    rw [localPeriodGraphProgram_run, fieldedCanonicalRecordProgram_run]
    rfl
  let checked := raw.certifyOutput (fun input => by
    rw [hrecord input]
    exact (localPeriodBundleResult R period input).val.publicRecord_valid)
  let writer := (certifiedRecordToFieldedProgram P).comp checked
  refine writer.transport (fun input => (localPeriodBundleResult R period input).val) ?_
  intro input
  apply FieldedInput.publicRecord_injective P
  change (CertifiedFieldedRecord.toFieldedInput (checked.run input)).publicRecord = _
  rw [CertifiedFieldedRecord.toFieldedInput_publicRecord]
  exact hrecord input

theorem localPeriodFieldedProgram_run (input : BalancedPeriodInput R period) :
    (localPeriodFieldedProgram R period).run input = (localPeriodBundleResult R period input).val := by
  rfl

/-- The balanced local word is converted to a legal stronger-residue
word with all counts and mark positions physically written. -/
def localPeriodBundleProgram :
    Program (BalancedPeriodInput R period) (ResidueInput R)
      (balancedPeriodInputBits R period) (residueInputBits R) :=
  (localPeriodFieldedProgram R period).certifyOutput (fun input => by
    rw [localPeriodFieldedProgram_run]
    exact (localPeriodBundleResult R period input).property)

/-- Running `localPeriodBundleProgram` on `input` returns `localPeriodBundleResult R period input`. -/
@[simp] theorem localPeriodBundleProgram_run (input : BalancedPeriodInput R period) :
    (localPeriodBundleProgram R period).run input = localPeriodBundleResult R period input :=
  Subtype.ext (localPeriodFieldedProgram_run R period input)

/-- Balanced local completion makes a single value-preserving query
to the stronger-residue language over the same field. -/
def balancedLocalToResidueFiniteQuery (periodic : ∀ x y, P.block x y ^ period = 1) :
    StructuredFiniteQuery (balancedPeriodInputBits R period) (residueInputBits R)
      (valueBitEncoding P.field.toValueCodecPresentation) (valueBitEncoding P.field.toValueCodecPresentation)
      (fun input => fieldedValue P input.val) (residueValue R) :=
  (ProgramRecovery.ofParsimonious (valueBitEncoding P.field.toValueCodecPresentation)
    { transformProgram := localPeriodBundleProgram R period
      correct := by
        intro input
        rw [localPeriodBundleProgram_run, localPeriodBundleResult_value R period periodic] }).toStructuredFiniteQuery 0

end SymPlGH.TwoSorted
