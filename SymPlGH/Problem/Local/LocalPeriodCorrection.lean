module

public import SymPlGH.Problem.Local.LocalPeriodJoinProgram
public import SymPlGH.Problem.Local.LocalPeriodBundleProgram
public import SymPlGH.Complexity.Structured.FixedProgramList

/-!
# Opposite balance representatives for local residue queries

A nonzero local value supplies a nonzero value at the opposite balance
class by taking disjoint copies. Fix one such representative for each
available class. Its union with the source is joined by neutral bundles
and sent to the stronger residue oracle.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH SymPlGH.Bridge SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Reduction.Exact

variable {l r : ℕ} {P : Presentation l r} (R : ResiduePalette P) (period : ℕ)

local notation "Local" => LocalPeriodInput R period
local notation "Modulus" => R.periodBalanceModulus period

local instance : NeZero Modulus := ⟨(R.periodBalanceModulus_pos period).ne'⟩

abbrev LocalPeriodCorrection.Bits := residueInputBits (R.phaseLoosened period)
open LocalPeriodCorrection
abbrev LocalPeriodCorrection.ValueBits := valueBitEncoding P.field.toValueCodecPresentation
abbrev BalancedBits := balancedPeriodInputBits R period

def localPeriodUnion (input witness : Local) : Local :=
  ⟨input.val.disjointUnion witness.val,
    (R.phaseLoosened period).law_disjointUnion input.val witness.val input.property witness.property⟩

/-- An input and a prescribed number of extra disjoint copies. -/
private def localPeriodPower (input : Local) : ℕ → Local
  | 0 => input
  | n + 1 => localPeriodUnion R period (localPeriodPower input n) input

private theorem localPeriodPower_class (input : Local) (n : ℕ) :
    (localPeriodPower R period input n).val.periodBalanceClass R period =
      (n + 1 : ℕ) • input.val.periodBalanceClass R period := by
  induction n with
  | zero => simp [localPeriodPower]
  | succ n ih =>
    change ((localPeriodPower R period input n).val.disjointUnion input.val).periodBalanceClass R period =
      (n + 1 + 1 : ℕ) • input.val.periodBalanceClass R period
    rw [FieldedInput.periodBalanceClass_disjointUnion _ _ R period
      (localPeriodPower R period input n).property input.property, ih]
    simp only [add_nsmul, one_nsmul]

private theorem localPeriodPower_value (input : Local) (n : ℕ) :
    fieldedValue P (localPeriodPower R period input n).val = fieldedValue P input.val ^ (n + 1) := by
  induction n with
  | zero => simp [localPeriodPower]
  | succ n ih =>
    change fieldedValue P ((localPeriodPower R period input n).val.disjointUnion input.val) =
      fieldedValue P input.val ^ (n + 1 + 1)
    rw [fieldedValue_disjointUnion, ih, pow_succ (fieldedValue P input.val) (n + 1)]

abbrev OppositeAt (key : ℕ) :=
  {witness : Local // witness.val.periodBalanceClass R period = -(key : ZMod Modulus) ∧
    fieldedValue P witness.val ≠ 0}

private theorem exists_oppositePeriodWitness (input : Local) (nonzero : fieldedValue P input.val ≠ 0) :
    Nonempty (OppositeAt R period (input.val.periodBalanceClass R period).val) := by
  let count := 2 * (Modulus - 1)
  have countLaw : count + 1 + 1 = Modulus + Modulus := by
    have positive := R.periodBalanceModulus_pos period
    dsimp [count]
    omega
  have castLaw := congrArg (fun n : ℕ => (n : ZMod Modulus)) countLaw
  simp only [Nat.cast_add, Nat.cast_one, ZMod.natCast_self, add_zero] at castLaw
  have copies : ((count + 1 : ℕ) : ZMod Modulus) = -1 := by
    push_cast
    linear_combination castLaw
  refine ⟨⟨localPeriodPower R period input count, ?_, ?_⟩⟩
  · first | rw [localPeriodPower_class, ZMod.natCast_zmod_val, nsmul_eq_mul, copies, neg_one_mul] | (rw [localPeriodPower_class, ZMod.natCast_zmod_val, nsmul_eq_mul, copies]; dsimp only; rw [neg_one_mul])
  · rw [localPeriodPower_value]
    exact pow_ne_zero _ nonzero

def oppositePeriodAt (key : ℕ) : Option (OppositeAt R period key) := by
  classical
  exact if h : Nonempty (OppositeAt R period key) then some (Classical.choice h) else none

private theorem fieldedValue_eq_zero_of_oppositePeriodAt_none (input : Local)
    (absent : oppositePeriodAt R period (input.val.periodBalanceClass R period).val = none) :
    fieldedValue P input.val = 0 := by
  by_contra nonzero
  have found := exists_oppositePeriodWitness R period input nonzero
  simp [oppositePeriodAt, found] at absent

def correctedPeriodInput (positive : 0 < period) (input : Local)
    (witness : OppositeAt R period (input.val.periodBalanceClass R period).val) :
    BalancedPeriodInput R period := by
  let union := localPeriodUnion R period input witness.val
  let joined := union.val.neutralJoin period
  have left : 0 < joined.graph.val.leftVertices := Nat.succ_pos _
  have right : 0 < joined.graph.val.rightVertices := Nat.succ_pos _
  have legal := R.phaseLoosened_law_neutralJoin period union.val union.property
  refine ⟨joined, legal, left, right, ?_, ?_⟩
  · intro v
    exact .trans _ _ _ (union.val.graph.neutralJoin_connectedToLeftCenter period positive v)
      (.symm _ _ (union.val.graph.neutralJoin_connectedToLeftCenter period positive (.inl ⟨0, left⟩)))
  · apply (joined.periodBalanceClass_eq_zero_iff R period).mp
    rw [FieldedInput.periodBalanceClass_neutralJoin _ R period union.property]
    change (input.val.disjointUnion witness.val.val).periodBalanceClass R period = 0
    rw [FieldedInput.periodBalanceClass_disjointUnion _ _ R period input.property witness.val.property,
      witness.property.1, ZMod.natCast_zmod_val, add_neg_cancel]

def correctedPeriodQueries (positive : 0 < period) (input : Local) :
    List (BalancedPeriodInput R period) :=
  match oppositePeriodAt R period (input.val.periodBalanceClass R period).val with
  | none => []
  | some witness => [correctedPeriodInput R period positive input witness]

def rawCorrectionAt (key : ℕ) (input : FieldedInput P) : List (FieldedInput P) :=
  match oppositePeriodAt R period key with
  | none => []
  | some witness => [(input.disjointUnion witness.val.val).neutralJoin period]

def rawCorrectionAtProgram (key : ℕ) :
    Program (FieldedInput P) (List (FieldedInput P))
      (fieldedInputBits P) (listBitEncoding (fieldedInputBits P)) :=
  let I := fieldedInputBits P
  match oppositePeriodAt R period key with
  | none => constant I (listBitEncoding I) []
  | some witness => (singletonFramedList I).comp
    ((neutralJoinFieldedProgram P period).comp witness.val.val.disjointUnionFixedRightProgram)

theorem rawCorrectionAtProgram_run (key : ℕ) (input : FieldedInput P) :
    (rawCorrectionAtProgram R period key).run input = rawCorrectionAt R period key input := by
  cases h : oppositePeriodAt R period key <;> simp [rawCorrectionAtProgram, rawCorrectionAt, h]

def rawCorrectionProgram :
    Program (FieldedInput P) (List (FieldedInput P))
      (fieldedInputBits P) (listBitEncoding (fieldedInputBits P)) := by
  let I := fieldedInputBits P
  let L := listBitEncoding I
  let branches := listFixedPrograms I L ((List.range Modulus).map (rawCorrectionAtProgram R period))
  let dispatch := (selectFramedListGetD L []).comp ((periodBalanceClassProgram R period).fanout branches)
  exact dispatch.transport (fun input => rawCorrectionAt R period (input.periodBalanceClass R period).val input)
    (fun input => by
      change (selectFramedListGetD L []).run
        ((periodBalanceClassProgram R period).run input, branches.run input) = _
      rw [selectFramedListGetD_run, periodBalanceClassProgram_run]
      dsimp only [branches]
      rw [listFixedPrograms_run, List.map_map]
      have hlt : (input.periodBalanceClass R period).val < (List.range Modulus).length := by
        simpa only [List.length_range] using ZMod.val_lt (input.periodBalanceClass R period)
      have hkey : (List.range Modulus)[(input.periodBalanceClass R period).val]? =
          some (input.periodBalanceClass R period).val := by
        rw [List.getElem?_eq_getElem hlt, List.getElem_range]
      simp [hkey, Function.comp_def, rawCorrectionAtProgram_run])

def correctedPeriodQueryProgram (positive : 0 < period) :
    Program Local (List (BalancedPeriodInput R period))
      (Bits R period) (listBitEncoding (BalancedBits R period)) :=
  Program.ofPolytime _ _ (correctedPeriodQueries R period positive) (by
    apply PolytimeComputable.transport_encoding (inputMap := Subtype.val) (raw := (rawCorrectionProgram R period).polytime)
    · intro input
      rfl
    · intro input
      let key := (input.val.periodBalanceClass R period).val
      change (listBitEncoding (fieldedInputBits P)).encode (rawCorrectionAt R period key input.val) = _
      cases h : oppositePeriodAt R period key <;>
        simp only [rawCorrectionAt, correctedPeriodQueries, key] at h ⊢ <;>
        rw [h] <;> rfl)

def periodInverseAt (key : ℕ) : P.field.K :=
  match oppositePeriodAt R period key with
  | none => 0
  | some witness => ((l : P.field.K) * (r : P.field.K) * fieldedValue P witness.val.val)⁻¹

def correctedPeriodRecover (input : Local) (answers : List P.field.K) : P.field.K :=
  periodInverseAt R period (input.val.periodBalanceClass R period).val * answers.headD 0

def correctedPeriodRecoveryProgram :
    Program (Local × List P.field.K) P.field.K
      (prodBitEncoding (Bits R period) (listBitEncoding ValueBits)) ValueBits := by
  let I := Bits R period
  let V := ValueBits (P := P)
  let A := listBitEncoding V
  let source := projectFirst I A
  let key := (periodBalanceClassProgram R period).restrictInput.comp source
  let factor := (fixedFiniteValueTableProgram natBitEncoding V (List.range Modulus)
    (periodInverseAt R period) 0).comp key
  let head := (selectFramedListGetD V 0).comp
    ((constant (prodBitEncoding I A) natBitEncoding 0).fanout (projectSecond I A))
  exact (bitizedFieldMultiplicationProgram P.field.toValueCodecPresentation).comp (factor.fanout head)

theorem correctedPeriodRecoveryProgram_run (input : Local) (answers : List P.field.K) :
    (correctedPeriodRecoveryProgram R period).run (input, answers) =
      correctedPeriodRecover R period input answers := by
  let table := fixedFiniteValueTableProgram natBitEncoding (ValueBits (P := P)) (List.range Modulus)
    (periodInverseAt R period) 0
  let head := selectFramedListGetD (ValueBits (P := P)) (0 : P.field.K)
  change table.run ((periodBalanceClassProgram R period).run input.val) * head.run (0, answers) = _
  rw [periodBalanceClassProgram_run]
  have factor := fixedFiniteValueTableProgram_mem natBitEncoding (ValueBits (P := P))
    (List.range Modulus) (periodInverseAt R period) (0 : P.field.K)
    (input.val.periodBalanceClass R period).val (List.mem_range.mpr (ZMod.val_lt _))
  change table.run (input.val.periodBalanceClass R period).val = _ at factor
  rw [factor]
  cases answers <;> rfl

theorem correctedPeriod_correct (positive : 0 < period) (hl : 0 < l) (hr : 0 < r)
    (periodic : ∀ x y, P.block x y ^ period = 1) (input : Local) :
    correctedPeriodRecover R period input
      ((correctedPeriodQueries R period positive input).map
        (fun w : BalancedPeriodInput R period => fieldedValue P w.val)) =
      fieldedValue P input.val := by
  cases h : oppositePeriodAt R period (input.val.periodBalanceClass R period).val with
  | none =>
    simpa [correctedPeriodQueries, correctedPeriodRecover, periodInverseAt, h] using
      (fieldedValue_eq_zero_of_oppositePeriodAt_none R period input h).symm
  | some witness =>
    simp only [correctedPeriodQueries, correctedPeriodRecover, periodInverseAt, h,
      List.map_cons, List.map_nil, List.headD_cons]
    change _ * fieldedValue P ((input.val.disjointUnion witness.val.val).neutralJoin period) =
      fieldedValue P input.val
    rw [fieldedValue_neutralJoin _ _ periodic, fieldedValue_disjointUnion]
    let : CharZero P.field.K := P.field.intoQbar.charZero
    have factor : (l : P.field.K) * (r : P.field.K) * fieldedValue P witness.val.val ≠ 0 :=
      mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr hl.ne') (Nat.cast_ne_zero.mpr hr.ne')) witness.property.2
    rw [show (l : P.field.K) * (r : P.field.K) *
          (fieldedValue P input.val * fieldedValue P witness.val.val) =
        ((l : P.field.K) * (r : P.field.K) * fieldedValue P witness.val.val) * fieldedValue P input.val by ring,
      ← mul_assoc, inv_mul_cancel₀ factor, one_mul]

/-- All local residue inputs reduce to connected, balanced inputs at
the same field and period. The finite lookup uses at most one query. -/
def localPeriodCorrectionFiniteQuery (positive : 0 < period) (hl : 0 < l) (hr : 0 < r)
    (periodic : ∀ x y, P.block x y ^ period = 1) :
    StructuredFiniteQuery (Bits R period) (BalancedBits R period) ValueBits ValueBits
      (residueValue (R.phaseLoosened period)) (fun input => fieldedValue P input.val) where
  queries := correctedPeriodQueries R period positive
  recover := correctedPeriodRecover R period
  correct := correctedPeriod_correct R period positive hl hr periodic
  queryProgram := correctedPeriodQueryProgram R period positive
  recoveryProgram := correctedPeriodRecoveryProgram R period
  queryProgram_run _ := rfl
  recoveryProgram_run input := correctedPeriodRecoveryProgram_run R period input.1 input.2

/-- Arbitrary locally legal marked graphs reduce to the stronger
residue language over the same fixed field. -/
def localPeriodToResidueFiniteQuery (positive : 0 < period) (hl : 0 < l) (hr : 0 < r)
    (periodic : ∀ x y, P.block x y ^ period = 1) :
    StructuredFiniteQuery (Bits R period) (residueInputBits R) ValueBits ValueBits
      (residueValue (R.phaseLoosened period)) (residueValue R) :=
  (balancedLocalToResidueFiniteQuery R period periodic).comp
    (localPeriodCorrectionFiniteQuery R period positive hl hr periodic)

/-- The reverse direction reuses the original word and relaxes its
degree certificate. -/
def residueToLocalPeriodFiniteQuery :
    StructuredFiniteQuery (residueInputBits R) (Bits R period) ValueBits ValueBits
      (residueValue R) (residueValue (R.phaseLoosened period)) := by
  let promote : Program (ResidueInput R) Local (residueInputBits R) (Bits R period) :=
    Program.ofPolytime _ _ (fun input =>
      ⟨input.val, R.phaseLoosened_law period input.val input.property⟩) (by
        apply PolytimeComputable.transport_encoding (inputMap := Subtype.val)
          (raw := (Program.identity (fieldedInputBits P)).polytime) <;> intro input <;> rfl)
  exact (ProgramRecovery.ofParsimonious (ValueBits (P := P))
    (source := residueValue R) (target := residueValue (R.phaseLoosened period))
    { transformProgram := promote, correct := fun _ => rfl }).toStructuredFiniteQuery 0

end SymPlGH.TwoSorted
