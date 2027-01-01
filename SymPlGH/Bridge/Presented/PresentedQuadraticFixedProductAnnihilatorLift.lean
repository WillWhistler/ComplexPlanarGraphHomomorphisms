module

public import SymPlGH.Bridge.Presented.PresentedQuadraticFixedCyclicFinalEvaluator
public import SymPlGH.Bridge.FiniteNetworkAffine.FiniteNetworkAffineProductAnnihilatorSemantics
public import SymPlGH.Bridge.FiniteNetworkAffine.FiniteNetworkAffineProductTypedHom
public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicSystemAppend
public import SymPlGH.Complexity.Structured.FramedListAppend

/-!
# Fixed-product source coordinates for the fixed-cyclic quadratic evaluator

A fixed finite abelian group has a fixed direct-product presentation.
The source word carries an edge count and a common-modulus quadratic
system on the flattened edge-factor coordinates. One paid lift adds
the factor annihilator equations before invoking the fixed-cyclic
evaluator. These equations exclude all residues outside the physical
group, even when the common modulus is larger than a factor order.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Complexity SymPlGH.Complexity.Structured
open FiniteNetworkCyclicSmith

abbrev N_presentedQuadraticFixedProductAnnihilatorLift := natBitEncoding
abbrev Pair_presentedQuadraticFixedProductAnnihilatorLift := prodBitEncoding N_presentedQuadraticFixedProductAnnihilatorLift N_presentedQuadraticFixedProductAnnihilatorLift
abbrev Row_presentedQuadraticFixedProductAnnihilatorLift := prodBitEncoding (listBitEncoding Pair_presentedQuadraticFixedProductAnnihilatorLift) N_presentedQuadraticFixedProductAnnihilatorLift
abbrev Rows_presentedQuadraticFixedProductAnnihilatorLift := listBitEncoding Row_presentedQuadraticFixedProductAnnihilatorLift

/-- An edge-count-paid network over a fixed finite-product group. The
quadratic table and affine equations use common-modulus coordinates;
the separately paid edge count specifies the number of physical group
variables. -/
abbrev FixedProductQuadraticNetworkWord
    {d : ℕ} (P : Presentation d) :=
  ℕ × FixedCyclicQuadraticNetworkWord P

/-- The bit encoding of `FixedProductQuadraticNetworkWord P`. -/
noncomputable abbrev fixedProductQuadraticNetworkEncoding
    {d : ℕ} (P : Presentation d) :
    BitEncoding (FixedProductQuadraticNetworkWord P) :=
  prodBitEncoding unaryNatBitEncoding
    (fixedCyclicQuadraticNetworkEncoding P)

namespace FixedAffineProductPresentation

variable {G : Type*} [AddCommGroup G]
variable (C : FixedAffineProductPresentation G)

/-- The exact cyclic source after adding one annihilator equation for
each edge-factor coordinate. The width is the source width; exact
physical semantics requires it to equal `edgeCount * factorCount`. -/
def liftQuadraticNetwork
    {d : ℕ} {P : Presentation d}
    (input : FixedProductQuadraticNetworkWord P) :
    FixedCyclicQuadraticNetworkWord P :=
  ((input.2.1.1,
      input.2.1.2 ++ C.annihilatorRows input.1),
    input.2.2)

/-- Standard-TM2 printer for the fixed-product-to-cyclic source lift.
The edge count is unary-paid, and the fixed factor table is compiled
into the machine. -/
noncomputable def liftQuadraticNetworkProgram
    {d : ℕ} (P : Presentation d) :
    Program (FixedProductQuadraticNetworkWord P)
      (FixedCyclicQuadraticNetworkWord P)
      (fixedProductQuadraticNetworkEncoding P)
      (fixedCyclicQuadraticNetworkEncoding P) := by
  let Meta := prodBitEncoding P.bitEncoding
    (prodBitEncoding (listBitEncoding P.bitEncoding)
      (listBitEncoding (listBitEncoding P.bitEncoding)))
  let Input := fixedProductQuadraticNetworkEncoding P
  let Cyclic := fixedCyclicQuadraticNetworkEncoding P
  let edges : Program _ ℕ Input unaryNatBitEncoding :=
    projectFirst unaryNatBitEncoding Cyclic
  let old : Program _ (FixedCyclicQuadraticNetworkWord P)
      Input Cyclic :=
    projectSecond unaryNatBitEncoding Cyclic
  let system : Program _ SystemWord Input sizedSystemEncoding :=
    (projectFirst sizedSystemEncoding Meta).comp old
  let fields : Program _ (P.K × (List P.K × List (List P.K)))
      Input Meta :=
    (projectSecond sizedSystemEncoding Meta).comp old
  let width : Program _ ℕ Input unaryNatBitEncoding :=
    (projectFirst unaryNatBitEncoding Rows_presentedQuadraticFixedProductAnnihilatorLift).comp system
  let oldRows : Program _ (List FiniteNetworkCyclicSmith.NumericRow) Input Rows_presentedQuadraticFixedProductAnnihilatorLift :=
    (projectSecond unaryNatBitEncoding Rows_presentedQuadraticFixedProductAnnihilatorLift).comp system
  let annihilators : Program _ (List FiniteNetworkCyclicSmith.NumericRow) Input Rows_presentedQuadraticFixedProductAnnihilatorLift :=
    C.annihilatorRowsProgram.comp edges
  let rows : Program _ (List FiniteNetworkCyclicSmith.NumericRow) Input Rows_presentedQuadraticFixedProductAnnihilatorLift :=
    (appendFramedList Row_presentedQuadraticFixedProductAnnihilatorLift).comp (oldRows.fanout annihilators)
  exact (width.fanout rows).fanout fields

/-- The lift program lifts a quadratic network along the annihilator. -/
@[simp] theorem liftQuadraticNetworkProgram_run
    {d : ℕ} (P : Presentation d)
    (input : FixedProductQuadraticNetworkWord P) :
    (C.liftQuadraticNetworkProgram P).run input =
      C.liftQuadraticNetwork input := by
  simp [liftQuadraticNetworkProgram, liftQuadraticNetwork]

/-- The appended physical-factor equations are exactly a membership
test for the fixed product group. The original affine equations retain
their own validity semantics, so malformed source rows remain
infeasible. -/
theorem liftQuadraticNetwork_solution_iff
    {d : ℕ} {P : Presentation d}
    (input : FixedProductQuadraticNetworkWord P)
    (hwidth : input.2.1.1 = input.1 * C.factorCount)
    (labels : List ℕ) :
    SystemSolution C.commonModulus
      (C.liftQuadraticNetwork input).1 labels ↔
      SystemSolution C.commonModulus input.2.1 labels ∧
        C.LabelWordValid input.1 labels := by
  rw [liftQuadraticNetwork,
    systemSolution_appendRows]
  constructor
  · rintro ⟨hbase, hextra⟩
    refine ⟨hbase, (C.annihilatorSystem_solution_iff
      input.1 labels).mp ?_⟩
    apply (systemSolution_iff_linearRows _ _ _).mpr
    refine ⟨C.annihilatorRows_systemValid input.1,
      ?_, hbase.2.2.1, ?_⟩
    · rw [← hwidth]
      exact hbase.2.1
    · intro row hrow
      exact (hextra row hrow).2
  · rintro ⟨hbase, hvalid⟩
    refine ⟨hbase, ?_⟩
    have hannih :=
      (C.annihilatorSystem_solution_iff input.1 labels).mpr
        hvalid
    have hlinear :=
      (systemSolution_iff_linearRows _ _ _).mp hannih
    intro row hrow
    refine ⟨?_, hlinear.2.2.2 row hrow⟩
    rw [hwidth]
    exact hlinear.1.2 row hrow

/-- Every lifted cyclic solution is a genuine fixed-product group
assignment; no additional common-modulus coefficient survives the
annihilator equations. The witness is unique by the fixed-product
encoding injectivity theorem. -/
theorem liftQuadraticNetwork_solution_encoded
    {d : ℕ} {P : Presentation d}
    (basis : Fin d ≃ G)
    (input : FixedProductQuadraticNetworkWord P)
    (hwidth : input.2.1.1 = input.1 * C.factorCount)
    (labels : List ℕ)
    (hsolution : SystemSolution C.commonModulus
      (C.liftQuadraticNetwork input).1 labels) :
    ∃ assignment : Fin input.1 → Fin d,
      C.encodeLabelWord basis
        (List.ofFn fun edge => (assignment edge).val) = labels ∧
      SystemSolution C.commonModulus input.2.1 labels := by
  obtain ⟨hbase, hvalid⟩ :=
    (C.liftQuadraticNetwork_solution_iff input hwidth labels).mp
      hsolution
  obtain ⟨numeric, hlength, hbound, hencode⟩ :=
    (C.labelWord_valid_iff_numeric_labels basis labels).mp
      hvalid
  let assignment : Fin input.1 → Fin d :=
    fun edge => ⟨numeric[edge.val]'(by omega),
      hbound _ (List.getElem_mem (by omega))⟩
  have htyped :
      (List.ofFn fun edge : Fin input.1 =>
        (assignment edge).val) = numeric := by
    apply List.ext_get
    · simp [hlength]
    · intro index hfirst hsecond
      simp [assignment]
  exact ⟨assignment, by rw [htyped]; exact hencode, hbase⟩

/-- Conversely every physical group assignment satisfying the source
affine equations survives the lifted system, with its exact encoded
coordinate word. -/
theorem liftQuadraticNetwork_solution_of_encoded
    {d : ℕ} {P : Presentation d}
    (basis : Fin d ≃ G)
    (input : FixedProductQuadraticNetworkWord P)
    (hwidth : input.2.1.1 = input.1 * C.factorCount)
    (assignment : Fin input.1 → Fin d)
    (hsource : SystemSolution C.commonModulus input.2.1
      (C.encodeLabelWord basis
        (List.ofFn fun edge => (assignment edge).val))) :
    SystemSolution C.commonModulus
      (C.liftQuadraticNetwork input).1
      (C.encodeLabelWord basis
        (List.ofFn fun edge => (assignment edge).val)) := by
  apply (C.liftQuadraticNetwork_solution_iff input hwidth _).mpr
  exact ⟨hsource, C.labelWord_valid_of_typed basis assignment⟩

end FixedAffineProductPresentation

end SymPlGH.Bridge
