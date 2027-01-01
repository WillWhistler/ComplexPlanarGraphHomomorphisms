module

public import SymPlGH.Bridge.Presented.PresentedQuadraticPrimePowerReCappedSchedule
public import SymPlGH.Complexity.Structured.FixedProgramList
public import SymPlGH.Complexity.Structured.Conditional
public import SymPlGH.Statement.FieldNaturalCastProgram
public import SymPlGH.Statement.FieldListProductProgram

/-!
# Fixed-group quadratic packet compositor

A consumer prints a scalar, radical cardinality, radical-character
flag, and one numeric Gram/field-phase state for each prime factor of
a fixed exponent. This module evaluates every primary state with the
checked mixed-order block program, multiplies their field values, and
returns zero when the radical character test is false. The source
compiler remains responsible for the Smith, radical, and state
semantics; this machine charges every composition after those prints.

The five packet fields are actual source-paid programs: scalar,
radical cardinality, radical-character flag, and the numeric and
field rows for each fixed prime. The compositor checks the Boolean
branch and performs the field arithmetic. The source must certify
that its printed cardinality and flag describe its radical, that each
printed primary packet admits a `PrimePowerSourceState`, and that its
target value satisfies the global scalar/radical/primary factorization.
`fixedGroupQuadraticPrimaryPacket_exact_of_sourceState` and
`fixedGroupQuadraticValueProgram_exact` make those obligations explicit.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open FiniteNetworkCyclicSmith
open scoped Classical BigOperators

noncomputable abbrev PresentedQuadraticFixedGroupPacketCompositor.StateEncoding {d : ℕ} (P : Presentation d) :=
  prodBitEncoding
    (listBitEncoding (listBitEncoding natBitEncoding))
    (listBitEncoding P.bitEncoding)
open PresentedQuadraticFixedGroupPacketCompositor

/-- Source-paid physical packet for one fixed finite-group exponent.
The source compiler supplies the semantic certificates separately. -/
structure FixedGroupQuadraticPacket
    {d : ℕ} (P : Presentation d)
    (Source : Type) (inputEncoding : BitEncoding Source)
    (e : ℕ) where
  scalar : Program Source P.K inputEncoding P.bitEncoding
  radicalCard : Program Source ℕ inputEncoding natBitEncoding
  radicalTrivial : Program Source Bool inputEncoding boolBitEncoding
  primaryState : (p : e.primeFactors) →
    Program Source (List (List ℕ) × List P.K)
      inputEncoding (StateEncoding P)

variable {d : ℕ} (P : Presentation d)
  {Source : Type} (inputEncoding : BitEncoding Source)
  (e : ℕ)
  (packet : FixedGroupQuadraticPacket P Source inputEncoding e)
  (root : (p : e.primeFactors) → P.K)
  (bounds : (p : e.primeFactors) → List (ℕ × ℕ))

/-- Every cap is chosen before reading the source input. Its exactness
holds for any finite quadratic carrier represented by a certified
physical prime-power state. -/
def FixedGroupQuadraticCapsExact
    (embedding : P.K →+* ℂ) : Prop :=
  ∀ p : e.primeFactors,
    (bounds p).length = e.factorization p.val ∧
    ∀ {A : Type} [AddCommGroup A] [Fintype A]
      {phase : A → ℂ} {width : ℕ},
    ∀ (state : PrimePowerSourceState P embedding
      p.val (e.factorization p.val) width phase),
      state.root = root p →
        (∑ x : A, phase x) =
          embedding
            ((P.quadraticReCappedSumProgram p.val
              (Nat.prime_of_mem_primeFactors p.property)
              (e.factorization p.val) (root p)
              (bounds p)).run
                (state.rows, state.phases))

/-- Fixed roots of the requisite prime-power orders give one input-
independent cap list per prime. -/
theorem exists_fixedGroupQuadraticCapsExact
    (embedding : P.K →+* ℂ)
    (hroot : ∀ p : e.primeFactors,
      root p ^ (p.val ^ e.factorization p.val) = 1) :
    ∃ chosenBounds : (p : e.primeFactors) → List (ℕ × ℕ),
      FixedGroupQuadraticCapsExact P e root
        chosenBounds embedding := by
  classical
  let choice (p : e.primeFactors) :=
    P.exists_reCappedSumProgram_exact embedding
      p.val (Nat.prime_of_mem_primeFactors p.property)
      (e.factorization p.val) (root p) (hroot p)
  let chosenBounds (p : e.primeFactors) := Classical.choose (choice p)
  refine ⟨chosenBounds, ?_⟩
  intro p
  exact Classical.choose_spec (choice p)

/-- One construction-time standard-TM2 program per prime factor. -/
noncomputable def fixedGroupQuadraticPrimaryProgramList :
    List (Program Source P.K inputEncoding P.bitEncoding) :=
  e.primeFactors.attach.toList.map fun p =>
    (P.quadraticReCappedSumProgram p.val
      (Nat.prime_of_mem_primeFactors p.property)
      (e.factorization p.val) (root p) (bounds p)).comp
        (packet.primaryState p)

/-- Costed fixed-field product of the computed primary block sums. -/
noncomputable def fixedGroupQuadraticPrimaryProductProgram :
    Program Source P.K inputEncoding P.bitEncoding :=
  P.fieldListProduct.comp
    (listFixedPrograms inputEncoding P.bitEncoding
      (fixedGroupQuadraticPrimaryProgramList P inputEncoding e
        packet root bounds))

/-- The primary product program multiplies the primary values. -/
@[simp] theorem fixedGroupQuadraticPrimaryProductProgram_run
    (input : Source) :
    (fixedGroupQuadraticPrimaryProductProgram P inputEncoding e
      packet root bounds).run input =
      (e.primeFactors.attach.toList.map fun p =>
        (P.quadraticReCappedSumProgram p.val
          (Nat.prime_of_mem_primeFactors p.property)
          (e.factorization p.val) (root p) (bounds p)).run
          ((packet.primaryState p).run input)).prod := by
  simp only [fixedGroupQuadraticPrimaryProductProgram,
    Program.comp_run, P.fieldListProduct_run,
    listFixedPrograms_run,
    fixedGroupQuadraticPrimaryProgramList,
    List.map_map]
  rfl

/-- The scalar and radical cardinality are multiplied in the original
fixed field. A false radical-character flag returns exact zero. -/
noncomputable def fixedGroupQuadraticValueProgram :
    Program Source P.K inputEncoding P.bitEncoding := by
  let primary := fixedGroupQuadraticPrimaryProductProgram P
    inputEncoding e packet root bounds
  let count := P.naturalCastProgram.comp packet.radicalCard
  let scaled := P.multiplicationProgram.comp
    (packet.scalar.fanout count)
  let answer := P.multiplicationProgram.comp
    (scaled.fanout primary)
  let zero : Program Source P.K inputEncoding P.bitEncoding :=
    constant inputEncoding P.bitEncoding 0
  exact (selectByBool P.bitEncoding).comp
    (packet.radicalTrivial.fanout (answer.fanout zero))

/-- The quadratic value program computes the value of the quadratic network. -/
@[simp] theorem fixedGroupQuadraticValueProgram_run
    (input : Source) :
    (fixedGroupQuadraticValueProgram P inputEncoding e
      packet root bounds).run input =
      if (packet.radicalTrivial.run input) then
        (packet.scalar.run input) *
          ((packet.radicalCard.run input : ℕ) : P.K) *
            (fixedGroupQuadraticPrimaryProductProgram P
              inputEncoding e packet root bounds).run input
      else 0 := by
  simp [fixedGroupQuadraticValueProgram,
    Program.comp_run, Program.fanout_run,
    P.multiplicationProgram_run,
    selectByBool_run, constant_run]

/-- The zero result requires no semantic claim about a primary factor. -/
theorem fixedGroupQuadraticValueProgram_zero_of_nontrivial
    (input : Source)
    (hflag : packet.radicalTrivial.run input = false) :
    (fixedGroupQuadraticValueProgram P inputEncoding e
      packet root bounds).run input = 0 := by
  simp [fixedGroupQuadraticValueProgram_run, hflag]

end SymPlGH.Bridge
