module

public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicCRTAllModuli
public import SymPlGH.Bridge.Presented.PresentedQuadraticFixedGroupPacketCompositor
public import SymPlGH.Statement.FieldQuadraticCoefficientWordProgram
public import SymPlGH.Bridge.Presented.PresentedQuadraticCoefficientWordSemantic
public import SymPlGH.Complexity.Structured.OptionMapWithRetained

/-!
# Generic fixed-cyclic affine quadratic source

The fixed modulus is a construction-time parameter. An instance
contains a unary-paid variable count, sparse affine equations, a
fixed-field scalar, and a normalized quadratic coordinate table on
the ambient cyclic module. This is a source format independent of a
group-copy palette or a planar graph.

The first paid compiler solves the affine support using the
fixed-modulus Smith/CRT solver. On success it also evaluates the
quadratic table at the printed affine offset. A later source compiler
must shift the phase table to the printed generators, compute the
radical data, and certify that the source table represents the
intended network weight.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Core
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open FiniteNetworkCyclicSmith
open scoped Classical BigOperators

abbrev N_presentedQuadraticFixedCyclicNetworkSmithPacket := natBitEncoding
abbrev NL_presentedQuadraticFixedCyclicNetworkSmithPacket := listBitEncoding N_presentedQuadraticFixedCyclicNetworkSmithPacket
abbrev NLL_presentedQuadraticFixedCyclicNetworkSmithPacket := listBitEncoding NL_presentedQuadraticFixedCyclicNetworkSmithPacket

/-- A global quadratic coordinate table over a fixed cyclic ambient
group, with a separately printed scalar. The affine support is the
solution set of the sparse system. -/
abbrev FixedCyclicQuadraticNetworkWord
    {d : ℕ} (P : Presentation d) :=
  SystemWord × (P.K × (List P.K × List (List P.K)))

noncomputable abbrev QuadraticTableEncoding
    {d : ℕ} (P : Presentation d) :=
  prodBitEncoding
    (listBitEncoding P.bitEncoding)
    (listBitEncoding (listBitEncoding P.bitEncoding))

noncomputable abbrev QuadraticMetaEncoding
    {d : ℕ} (P : Presentation d) :=
  prodBitEncoding P.bitEncoding (QuadraticTableEncoding P)

/-- The variable count is unary-paid. Residue indices and field
entries keep their usual binary and presented-field encodings. -/
noncomputable abbrev fixedCyclicQuadraticNetworkEncoding
    {d : ℕ} (P : Presentation d) :
    BitEncoding (FixedCyclicQuadraticNetworkWord P) :=
  prodBitEncoding sizedSystemEncoding
    (QuadraticMetaEncoding P)

variable {d : ℕ} (P : Presentation d)
  (modulus : ℕ) (hpositive : 0 < modulus)

/-- Exact mathematical value of the encoded affine-quadratic network.
The finite sum uses canonical coefficients of the fixed cyclic
ambient group. Evaluation is specified in the presented field. -/
noncomputable def fixedCyclicQuadraticNetworkValue
    (input : FixedCyclicQuadraticNetworkWord P) : P.K := by
  letI : NeZero modulus := ⟨Nat.ne_of_gt hpositive⟩
  exact ∑ coefficients : Fin input.1.1 → ZMod modulus,
    if SystemSolution modulus input.1
        (List.ofFn fun i => (coefficients i).val) then
      input.2.1 *
        (P.fieldQuadraticCoefficientWordProgram modulus).run
          ((List.ofFn fun i => (coefficients i).val),
            input.2.2)
    else 0

/-- Costed Smith/CRT solution coset of the source affine support. -/
noncomputable def fixedCyclicQuadraticSupportProgram :
    Program (FixedCyclicQuadraticNetworkWord P)
      (Option CosetWord)
      (fixedCyclicQuadraticNetworkEncoding P)
      (optionBitEncoding cosetEncoding) :=
  (cyclicSizedAllPositiveSolver modulus hpositive).solve.comp
    (projectFirst sizedSystemEncoding
      (QuadraticMetaEncoding P))

/-- The support program solves the support system of a fixed-cyclic quadratic source. -/
@[simp] theorem fixedCyclicQuadraticSupportProgram_run
    (input : FixedCyclicQuadraticNetworkWord P) :
    (fixedCyclicQuadraticSupportProgram P modulus
      hpositive).run input =
      (cyclicSizedAllPositiveSolver modulus hpositive).solve.run
        input.1 := by
  rfl

/-- The paid support printer rejects exactly the infeasible affine
systems, including malformed variable and residue references. -/
theorem fixedCyclicQuadraticSupportProgram_none_iff
    (input : FixedCyclicQuadraticNetworkWord P) :
    (fixedCyclicQuadraticSupportProgram P modulus
      hpositive).run input = none ↔
      ¬ ∃ labels : List ℕ,
        SystemSolution modulus input.1 labels := by
  rw [fixedCyclicQuadraticSupportProgram_run]
  exact (cyclicSizedAllPositiveSolver modulus
    hpositive).noneIff input.1

/-- A successful support print gives a valid, exact coset of all
canonical satisfying assignments. -/
theorem fixedCyclicQuadraticSupportProgram_some_exact
    (input : FixedCyclicQuadraticNetworkWord P)
    (coset : CosetWord)
    (hrun : (fixedCyclicQuadraticSupportProgram P modulus
      hpositive).run input = some coset) :
    coset.1 = input.1.1 ∧
      CosetValid modulus coset ∧
      ∀ labels : List ℕ,
        CosetContains modulus coset labels ↔
          SystemSolution modulus input.1 labels := by
  rw [fixedCyclicQuadraticSupportProgram_run] at hrun
  let solver := cyclicSizedAllPositiveSolver modulus hpositive
  have hvalid := solver.someValid input.1 coset hrun
  exact ⟨hvalid.1, hvalid.2,
    solver.someExact input.1 coset hrun⟩

/-- An infeasible printed support makes the actual finite network
value zero, regardless of its field phase table. -/
theorem fixedCyclicQuadraticNetworkValue_zero_of_no_support
    (input : FixedCyclicQuadraticNetworkWord P)
    (hnone : (fixedCyclicQuadraticSupportProgram P modulus
      hpositive).run input = none) :
    fixedCyclicQuadraticNetworkValue P modulus
      hpositive input = 0 := by
  have hno := (fixedCyclicQuadraticSupportProgram_none_iff
    P modulus hpositive input).mp hnone
  unfold fixedCyclicQuadraticNetworkValue
  apply Finset.sum_eq_zero
  intro coefficients _
  have hfalse : ¬SystemSolution modulus input.1
      (List.ofFn fun i => (coefficients i).val) := by
    intro hsolution
    exact hno ⟨_, hsolution⟩
  simp [hfalse]

/-- On a successful Smith print, the same network value is exactly
the finite quadratic sum over the printed affine coset. -/
theorem fixedCyclicQuadraticNetworkValue_eq_coset_sum
    [NeZero modulus]
    (input : FixedCyclicQuadraticNetworkWord P)
    (coset : CosetWord)
    (hrun : (fixedCyclicQuadraticSupportProgram P modulus
      hpositive).run input = some coset) :
    fixedCyclicQuadraticNetworkValue P modulus
      hpositive input =
      ∑ coefficients : Fin input.1.1 → ZMod modulus,
        if CosetContains modulus coset
            (List.ofFn fun i => (coefficients i).val) then
          input.2.1 *
            (P.fieldQuadraticCoefficientWordProgram modulus).run
              ((List.ofFn fun i => (coefficients i).val),
                input.2.2)
        else 0 := by
  have hcoset :=
    (fixedCyclicQuadraticSupportProgram_some_exact
      P modulus hpositive input coset hrun).2.2
  unfold fixedCyclicQuadraticNetworkValue
  apply Finset.sum_congr rfl
  intro coefficients _
  rw [hcoset]

/-- Paid field value of the source quadratic table at one printed
affine offset, multiplied by the input scalar. -/
noncomputable def fixedCyclicQuadraticOffsetClient :
    Program
      (CosetWord × (P.K × (List P.K × List (List P.K))))
      P.K
      (prodBitEncoding cosetEncoding (QuadraticMetaEncoding P))
      P.bitEncoding := by
  let I := prodBitEncoding cosetEncoding (QuadraticMetaEncoding P)
  let coset : Program _ CosetWord I cosetEncoding :=
    projectFirst cosetEncoding (QuadraticMetaEncoding P)
  let sourceFields : Program _ (P.K × (List P.K × List (List P.K))) I
      (QuadraticMetaEncoding P) :=
    projectSecond cosetEncoding (QuadraticMetaEncoding P)
  let tail : Program _ (List ℕ × List (List ℕ)) I
      (prodBitEncoding NL_presentedQuadraticFixedCyclicNetworkSmithPacket NLL_presentedQuadraticFixedCyclicNetworkSmithPacket) :=
    (projectSecond N_presentedQuadraticFixedCyclicNetworkSmithPacket (prodBitEncoding NL_presentedQuadraticFixedCyclicNetworkSmithPacket NLL_presentedQuadraticFixedCyclicNetworkSmithPacket)).comp coset
  let offset : Program _ (List ℕ) I NL_presentedQuadraticFixedCyclicNetworkSmithPacket :=
    (projectFirst NL_presentedQuadraticFixedCyclicNetworkSmithPacket NLL_presentedQuadraticFixedCyclicNetworkSmithPacket).comp tail
  let scalar : Program _ P.K I P.bitEncoding :=
    (projectFirst P.bitEncoding (QuadraticTableEncoding P)).comp sourceFields
  let table : Program _ (List P.K × List (List P.K)) I
      (QuadraticTableEncoding P) :=
    (projectSecond P.bitEncoding (QuadraticTableEncoding P)).comp sourceFields
  let phase : Program _ P.K I P.bitEncoding :=
    (P.fieldQuadraticCoefficientWordProgram modulus).comp
      (offset.fanout table)
  exact P.multiplicationProgram.comp (scalar.fanout phase)

/-- The offset client evaluates the quadratic phase at the coset offset. -/
@[simp] theorem fixedCyclicQuadraticOffsetClient_run
    (coset : CosetWord)
    (scalar : P.K)
    (phases : List P.K)
    (polarRows : List (List P.K)) :
    (fixedCyclicQuadraticOffsetClient P modulus).run
        (coset, (scalar, (phases, polarRows))) =
      scalar *
        (P.fieldQuadraticCoefficientWordProgram modulus).run
          (coset.2.1, (phases, polarRows)) := by
  simp [fixedCyclicQuadraticOffsetClient]

/-- A single paid source pass produces either infeasibility or the
exact Smith coset paired with its computed affine-offset field phase. -/
noncomputable def fixedCyclicQuadraticSmithOffsetProgram :
    Program (FixedCyclicQuadraticNetworkWord P)
      (Option (CosetWord × P.K))
      (fixedCyclicQuadraticNetworkEncoding P)
      (optionBitEncoding
        (prodBitEncoding cosetEncoding P.bitEncoding)) := by
  let I := fixedCyclicQuadraticNetworkEncoding P
  let support : Program _ (Option CosetWord) I
      (optionBitEncoding cosetEncoding) :=
    fixedCyclicQuadraticSupportProgram P modulus hpositive
  let sourceFields : Program _ (P.K × (List P.K × List (List P.K))) I
      (QuadraticMetaEncoding P) :=
    projectSecond sizedSystemEncoding (QuadraticMetaEncoding P)
  exact
    (mapOptionWithRetained
      (fixedCyclicQuadraticOffsetClient P modulus)
      (0, ([], []))).comp (support.fanout sourceFields)

/-- The Smith offset program computes the solution coset. -/
@[simp] theorem fixedCyclicQuadraticSmithOffsetProgram_run
    (input : FixedCyclicQuadraticNetworkWord P) :
    (fixedCyclicQuadraticSmithOffsetProgram P modulus
      hpositive).run input =
      ((cyclicSizedAllPositiveSolver modulus hpositive).solve.run
        input.1).map fun coset =>
          (coset, input.2.1 *
            (P.fieldQuadraticCoefficientWordProgram modulus).run
              (coset.2.1, input.2.2)) := by
  rcases input with ⟨system, ⟨scalar, ⟨phases, polarRows⟩⟩⟩
  simp [fixedCyclicQuadraticSmithOffsetProgram,
    fixedCyclicQuadraticOffsetClient_run]

end SymPlGH.Bridge
