module

public import SymPlGH.Problem.TwoSorted.TwoSortedCompletedUnionWriter
public import SymPlGH.Complexity.Structured.FixedFiniteValueTable
public import SymPlGH.Reduction.StructuredFiniteQuery

/-!
# Exact charge balancing for completed two-sorted inputs

For each charge represented by a nonzero completed value, fix one
completed input of the opposite charge. The runtime charge program
selects a union with that fixed input and the reciprocal of its exact
value. An unrepresented charge has value zero and emits no query.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.TwinPhaseCompletionData

open PlanarCounting.Statement
open SymPlGH SymPlGH.Bridge SymPlGH.Complexity
open SymPlGH.Complexity.Structured SymPlGH.Reduction.Exact

variable {field : ExactFieldPresentation} {l r c d : ℕ}
    (D : TwinPhaseCompletionData field l r c d)

/-- A completed input with charge zero. Its physical word carries no
additional certificate bits. -/
abbrev ChargeZeroInput := { input : D.CompletedInput // D.charge input = 0 }

/-- The bit encoding of `D.ChargeZeroInput`. -/
def chargeZeroBits : BitEncoding D.ChargeZeroInput :=
  (singleResidueBits D.completedPalette).restrict (fun input => D.charge input = 0)

def oppositeChargeAt (key : ℕ) : Option { witness : D.CompletedInput //
    D.charge witness = -(key : ZMod D.period) ∧
      singleResidueValue D.completedPalette witness ≠ 0 } := by
  classical
  exact if h : (key : ZMod D.period) ∈ D.nonzeroChargeSubgroup then
    some ⟨Classical.choose (D.exists_oppositeChargeWitness h),
      Classical.choose_spec (D.exists_oppositeChargeWitness h)⟩ else none

/-- A charge in the subgroup generates one neutral union, retaining the
input and witness as separate plane components. -/
def chargeBalanceQueries (input : D.CompletedInput) : List D.ChargeZeroInput :=
  match D.oppositeChargeAt (D.chargeNat input) with
  | none => []
  | some witness =>
    [⟨D.disjointUnion input witness.val, by
      rw [D.charge_disjointUnion, witness.property.1, D.chargeNat_cast, add_neg_cancel]⟩]

def inverseFactorAt (key : ℕ) : field.K :=
  match D.oppositeChargeAt key with
  | none => 0
  | some witness => (singleResidueValue D.completedPalette witness.val)⁻¹

/-- The value of a completed input recovered from the answer to its charge-balanced query. -/
def chargeBalanceRecover (input : D.CompletedInput) (answers : List field.K) : field.K :=
  D.inverseFactorAt (D.chargeNat input) * answers.headD 0

def rawBalanceQueryAt (key : ℕ) (input : D.CompletedInput) : List D.CompletedInput :=
  match D.oppositeChargeAt key with
  | none => []
  | some witness => [D.disjointUnion input witness.val]

def rawBalanceQueryAtProgram (key : ℕ) :
    Program D.CompletedInput (List D.CompletedInput)
      (singleResidueBits D.completedPalette) (listBitEncoding (singleResidueBits D.completedPalette)) :=
  let bits := singleResidueBits D.completedPalette
  match D.oppositeChargeAt key with
  | none => constant bits (listBitEncoding bits) []
  | some witness => (singletonFramedList bits).comp (D.disjointUnionFixedRightProgram witness.val)

@[simp] theorem rawBalanceQueryAtProgram_run (key : ℕ) (input : D.CompletedInput) :
    (D.rawBalanceQueryAtProgram key).run input = D.rawBalanceQueryAt key input := by
  cases h : D.oppositeChargeAt key <;> simp [rawBalanceQueryAtProgram, rawBalanceQueryAt, h]

def rawBalanceQueryProgram :
    Program D.CompletedInput (List D.CompletedInput) (singleResidueBits D.completedPalette)
      (listBitEncoding (singleResidueBits D.completedPalette)) := by
  let I := singleResidueBits D.completedPalette
  let L := listBitEncoding I
  let branches := listFixedPrograms I L ((List.range D.period).map D.rawBalanceQueryAtProgram)
  let dispatch := (selectFramedListGetD L []).comp (D.chargeProgram.fanout branches)
  exact dispatch.transport (fun input => D.rawBalanceQueryAt (D.chargeNat input) input)
    (fun input => by
      change (selectFramedListGetD L []).run (D.chargeProgram.run input, branches.run input) = _
      rw [selectFramedListGetD_run, chargeProgram_run]
      dsimp only [branches]
      rw [listFixedPrograms_run, List.map_map]
      have hlt : D.chargeNat input < (List.range D.period).length := by
        simpa only [List.length_range] using D.chargeNat_lt input
      have hkey : (List.range D.period)[D.chargeNat input]? = some (D.chargeNat input) := by
        rw [List.getElem?_eq_getElem hlt, List.getElem_range]
      simp [hkey, Function.comp_def])

/-- The actual charge machine selects from the fixed family of union
printers. Only the selected list becomes an oracle transcript. -/
def chargeBalanceQueryProgram :
    Program D.CompletedInput (List D.ChargeZeroInput) (singleResidueBits D.completedPalette)
      (listBitEncoding D.chargeZeroBits) :=
  Program.ofPolytime _ _ D.chargeBalanceQueries (by
    apply PolytimeComputable.transport_encoding (inputMap := id) (raw := D.rawBalanceQueryProgram.polytime)
    · intro input
      rfl
    · intro input
      change (listBitEncoding (singleResidueBits D.completedPalette)).encode
        (D.rawBalanceQueryAt (D.chargeNat input) input) = _
      cases h : D.oppositeChargeAt (D.chargeNat input) <;>
        simp only [rawBalanceQueryAt, chargeBalanceQueries, h] <;> rfl)

/-- Running `D.chargeBalanceQueryProgram` on `input` returns `D.chargeBalanceQueries input`. -/
@[simp] theorem chargeBalanceQueryProgram_run (input : D.CompletedInput) :
    D.chargeBalanceQueryProgram.run input = D.chargeBalanceQueries input := rfl

abbrev answerBits_twoSortedCompletedChargeBalance (field : ExactFieldPresentation) : BitEncoding field.K :=
  valueBitEncoding field.toValueCodecPresentation

/-- Read the charge, select its fixed reciprocal, and multiply the first
answer. The lookup table assigns a zero multiplier to every omitted charge. -/
def chargeBalanceRecoveryProgram :
    Program (D.CompletedInput × List field.K) field.K
      (prodBitEncoding (singleResidueBits D.completedPalette) (listBitEncoding (answerBits_twoSortedCompletedChargeBalance field)))
      (answerBits_twoSortedCompletedChargeBalance field) := by
  let I := singleResidueBits D.completedPalette
  let V := answerBits_twoSortedCompletedChargeBalance field
  let A := listBitEncoding V
  let source := projectFirst I A
  let charge := D.chargeProgram.comp source
  let factor := (fixedFiniteValueTableProgram natBitEncoding V (List.range D.period)
    D.inverseFactorAt 0).comp charge
  let head := (selectFramedListGetD V 0).comp
    ((constant (prodBitEncoding I A) natBitEncoding 0).fanout (projectSecond I A))
  exact (bitizedFieldMultiplicationProgram field.toValueCodecPresentation).comp (factor.fanout head)

/-- Running `D.chargeBalanceRecoveryProgram` on `(input, answers)` returns `D.chargeBalanceRecover
    input answers`. -/
@[simp] theorem chargeBalanceRecoveryProgram_run (input : D.CompletedInput) (answers : List field.K) :
    D.chargeBalanceRecoveryProgram.run (input, answers) = D.chargeBalanceRecover input answers := by
  let table := fixedFiniteValueTableProgram natBitEncoding (answerBits_twoSortedCompletedChargeBalance field) (List.range D.period)
    D.inverseFactorAt (0 : field.K)
  let head := selectFramedListGetD (answerBits_twoSortedCompletedChargeBalance field) (0 : field.K)
  change table.run (D.chargeProgram.run input) * head.run (0, answers) = _
  rw [D.chargeProgram_run]
  have hfactor : table.run (D.chargeNat input) = D.inverseFactorAt (D.chargeNat input) :=
    fixedFiniteValueTableProgram_mem _ _ _ _ _ _ (List.mem_range.mpr (D.chargeNat_lt input))
  rw [hfactor]
  cases answers <;> rfl

end SymPlGH.TwoSorted.TwinPhaseCompletionData
