module

public import SymPlGH.Evaluation.Ordinary.Record.Q.QBitSolve
public import SymPlGH.Evaluation.Ordinary.Record.Q.QPacketValue
public import SymPlGH.Bridge.BooleanCSP.BooleanCSPAffineSupportPrintedColumns
public import SymPlGH.Algorithm.Pfaffian.BooleanParityRowSystemFreeAssignmentEquiv
public import SymPlGH.Algorithm.Pfaffian.NumericIncidenceParityOptionMachine
public import SymPlGH.Algorithm.Pfaffian.NumericIncidenceParityArithmeticMachine
public import SymPlGH.Statement.FieldArithmeticProgram

/-!
# The phase sum of the bit system of a type Q record, costed

See Lemma 17.27. The bit equations are eliminated to a triangular basis; its printed coset (one offset and one
generator per free column) pulls the quadratic phase packet back to the free coordinates, and the Gaussian evaluator
sums it. The constant phase times the evaluator value is the phase sum over the solutions of the bit equations
(`affinePacket_phaseSum`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary

open SymPlGH SymPlGH.Bridge SymPlGH.Algorithm.Pfaffian SymPlGH.Core SymPlGH.Statement SymPlGH.Problem.Matching
open SymPlGH.Bridge.FiniteNetworkCyclicSmith SymPlGH.Complexity.Structured
open LinearMap (BilinForm)
open scoped BigOperators

/-- The printed generators give the linear part of back-substitution, the free columns read in the printed order. -/
theorem printedLinear_apply {w : ℕ} (basis : BoolParityBasis) (hlen : w = basis.length)
    (g : Fin (booleanCosetOfBasis basis).2.length → ZMod 2) (v : Fin w) :
    booleanWordGeneratorLinearMap w (booleanCosetOfBasis basis).2 g v =
      boolBasisFieldLinear basis (fun c => g (Fin.cast (booleanCosetOfBasis_generators_length basis).symm c))
        (Fin.cast hlen v) := by
  simp only [booleanWordGeneratorLinearMap, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul]
  change _ = ∑ c : Fin (boolBasisFreeCount basis), g (Fin.cast (booleanCosetOfBasis_generators_length basis).symm c) *
    (boolBasisFieldCoordinate basis (Fin.cast hlen v) (Pi.single c 1) + boolBasisFieldOffset basis (Fin.cast hlen v))
  refine Fintype.sum_equiv (finCongr (booleanCosetOfBasis_generators_length basis)) _ _ fun c => ?_
  rw [← boolBasisFieldLinear_single, boolBasisFieldLinear_single_eq_printedGenerator]
  simp [booleanWordVector, boolParityValue, boolToF2]

/-- Bits and `ZMod 2`. -/
def boolF2Equiv : Bool ≃ ZMod 2 where
  toFun := boolToF2
  invFun := boolOfZModTwo
  left_inv b := by cases b <;> rfl
  right_inv := boolParityValue_boolOfZModTwo

open Classical in
/-- **The phase sum over the solutions of the bit equations** (Lemma 17.27, Clifford summands): when the packet
represents the quadratic phase `Q` and the elimination of the rows succeeds, the constant phase of the pulled-back
packet of the printed coset times the Gaussian evaluator on it is the sum of the phase over the solutions. -/
theorem affinePacket_phaseSum {q : ℕ} (P : Presentation q) (ι : P.K) (hι : ι ^ 2 = -1) {w : ℕ}
    (C : BilinForm (ZMod 2) (Fin w → ZMod 2)) (Q : BooleanModFourQuadratic C) (matrix : Fin w → Fin w → Bool)
    (phases : Fin w → Fin 4) (hmatrix : ∀ i j, boolToF2 (matrix i j) = C (Pi.single i 1) (Pi.single j 1))
    (hphases : ∀ i, ((phases i).val : ZMod 4) = Q (Pi.single i 1)) (rows : List BoolParityRow)
    (hw : ∀ row ∈ rows, row.1.length = w) (basis : BoolParityBasis)
    (hres : boolBasisAddRows (List.replicate w none) rows = some basis) :
    fourthPhase ι ((booleanFullPhaseAffinePacket ((booleanMatrixOfFn matrix, List.ofFn phases),
        booleanCosetOfBasis basis)).1.val : ZMod 4) *
      SymPlGH.Bridge.Presentation.booleanFullPhaseEvaluator P ι
        (booleanFullPhaseAffinePacket ((booleanMatrixOfFn matrix, List.ofFn phases), booleanCosetOfBasis basis)).2 =
    ∑ x ∈ Finset.univ.filter (fun x => ∀ row ∈ rows, RowHolds w row x), fourthPhase ι (Q x) := by
  classical
  have hlen : basis.length = w := boolBasisAddRows_result_length w rows hw basis hres
  have hval := qAffinePacket_value P ι hι C Q matrix phases hmatrix hphases
    (booleanCosetOfBasis basis).1 (booleanCosetOfBasis basis).2 ((booleanCosetOfBasis_offset_length basis).trans hlen)
    (fun g hg => (booleanCosetOfBasis_generator_width basis g hg).trans hlen)
  dsimp only at hval
  rw [hval, Finset.sum_filter]
  let eb : (Fin w → Bool) ≃ (Fin w → ZMod 2) := Equiv.piCongrRight fun _ => boolF2Equiv
  rw [← Fintype.sum_equiv eb (fun a => if ∀ row ∈ rows, BoolParityRow.Satisfied row (List.ofFn a)
      then fourthPhase ι (Q fun j => boolToF2 (a j)) else 0) _ (fun a => by
    simp only [eb, boolF2Equiv]
    refine if_congr ⟨fun h row hr => (satisfied_iff_rowHolds w row (hw row hr) a).1 (h row hr),
      fun h row hr => (satisfied_iff_rowHolds w row (hw row hr) a).2 (h row hr)⟩ rfl rfl)]
  rw [boolBasisAddRows_sum_over_free w rows hw basis hres]
  let eg : (Fin (boolBasisFreeCount basis) → Bool) ≃ (Fin (booleanCosetOfBasis basis).2.length → ZMod 2) :=
    (Equiv.piCongrRight fun _ => boolF2Equiv).trans
      (Equiv.arrowCongr (finCongr (booleanCosetOfBasis_generators_length basis).symm) (Equiv.refl _))
  refine (Fintype.sum_equiv eg _ _ fun free => ?_).symm
  congr 2
  funext v
  have hlist := boolBasisAddRows_freeAssignmentEquiv_apply_list w rows hw basis hres free
  have hpt : (boolBasisAddRowsFreeAssignmentEquiv w rows hw basis hres free).val v =
      (boolBasisBackSubstituteFree basis (List.ofFn free))[v.val]?.getD false := by
    rw [← hlist]
    simp
  have hfree : boolListOfZModVector (boolBasisFreeCount basis) (fun c => boolToF2 (free c)) = List.ofFn free := by
    simp only [boolListOfZModVector]
    congr 1
    funext c
    cases free c <;> rfl
  have hco := congrFun (boolBasisFieldCoordinate_eq_offset_add_linear basis fun c => boolToF2 (free c))
    (Fin.cast hlen.symm v)
  simp only [boolBasisFieldCoordinate, hfree, Pi.add_apply] at hco
  rw [hpt, Pi.add_apply, printedLinear_apply basis hlen.symm]
  change boolParityValue _ = _ at hco
  refine hco.trans ?_
  congr 1
  rw [boolBasisFieldOffset_apply]
  rfl

abbrev U_qPhaseProgram := unaryNatBitEncoding
abbrev QPhaseProgram.Bits := listBitEncoding boolBitEncoding
open QPhaseProgram
abbrev Row_qPhaseProgram := prodBitEncoding Bits boolBitEncoding
abbrev Basis_qPhaseProgram := listBitEncoding (optionBitEncoding Row_qPhaseProgram)

/-- Bits of a bit system: the width in unary and the rows. -/
abbrev qSystemBits : BitEncoding (ℕ × List BoolParityRow) := prodBitEncoding U_qPhaseProgram (listBitEncoding Row_qPhaseProgram)

variable {q : ℕ} (P : Presentation q) (ι : P.K)

/-- **The costed phase sum of a bit system with a phase packet**: eliminate, print the coset, pull the packet back,
and multiply its constant phase by the Gaussian evaluator; zero when the system is inconsistent. -/
def qPhaseProgram :
    Program ((ℕ × List BoolParityRow) × BooleanFullPhaseBranchInput) P.K
      (prodBitEncoding qSystemBits booleanFullPhaseBranchInputEncoding) P.bitEncoding := by
  let sys := projectFirst qSystemBits booleanFullPhaseBranchInputEncoding
  let packet := projectSecond qSystemBits booleanFullPhaseBranchInputEncoding
  let elim := qEliminateProgram.comp sys
  let present := (optionIsSomeProgram Basis_qPhaseProgram).comp elim
  let basis := (optionGetD Basis_qPhaseProgram []).comp elim
  let coset := booleanCosetOfBasisProgram.comp basis
  let pulled := booleanFullPhaseAffinePacketProgram.comp (packet.fanout coset)
  let tag := (ofFiniteDomain phase4BitEncoding P.bitEncoding fun t : Fin 4 => fourthPhase ι (t.val : ZMod 4)).comp
    ((projectFirst _ _).comp pulled)
  let ev := (SymPlGH.Bridge.Presentation.booleanFullPhaseEvaluatorProgram P ι).comp ((projectSecond _ _).comp pulled)
  let val := P.multiplicationProgram.comp (tag.fanout ev)
  exact (selectByBool P.bitEncoding).comp (present.fanout (val.fanout (constant _ P.bitEncoding 0)))

/-- The phase sum of a bit system at a basis. -/
def qPhaseAt (packet : BooleanFullPhaseBranchInput) (basis : BoolParityBasis) : P.K :=
  fourthPhase ι ((booleanFullPhaseAffinePacket (packet, booleanCosetOfBasis basis)).1.val : ZMod 4) *
    SymPlGH.Bridge.Presentation.booleanFullPhaseEvaluator P ι
      (booleanFullPhaseAffinePacket (packet, booleanCosetOfBasis basis)).2

set_option backward.isDefEq.respectTransparency false in
/-- The phase program computes the phase sum of the bit system. -/
theorem qPhaseProgram_run (w : ℕ) (rows : List BoolParityRow) (hw : ∀ row ∈ rows, row.1.length = w)
    (packet : BooleanFullPhaseBranchInput) :
    (qPhaseProgram P ι).run ((w, rows), packet) =
      ((boolBasisAddRows (List.replicate w none) rows).map (qPhaseAt P ι packet)).getD 0 := by
  simp only [qPhaseProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    qEliminateProgram_run w rows hw, optionIsSomeProgram_run, optionGetD_run, booleanCosetOfBasisProgram_run,
    selectByBool_run, constant_run]
  cases boolBasisAddRows (List.replicate w none) rows with
  | none => rfl
  | some basis => rfl

open Classical in
/-- **The costed phase sum is the phase sum over the solutions** of the bit system, zero when it has none. -/
theorem qPhaseProgram_value (hι : ι ^ 2 = -1) {w : ℕ} (C : BilinForm (ZMod 2) (Fin w → ZMod 2))
    (Q : BooleanModFourQuadratic C) (matrix : Fin w → Fin w → Bool) (phases : Fin w → Fin 4)
    (hmatrix : ∀ i j, boolToF2 (matrix i j) = C (Pi.single i 1) (Pi.single j 1))
    (hphases : ∀ i, ((phases i).val : ZMod 4) = Q (Pi.single i 1)) (rows : List BoolParityRow)
    (hw : ∀ row ∈ rows, row.1.length = w) :
    (qPhaseProgram P ι).run ((w, rows), (booleanMatrixOfFn matrix, List.ofFn phases)) =
      ∑ x ∈ Finset.univ.filter (fun x => ∀ row ∈ rows, RowHolds w row x), fourthPhase ι (Q x) := by
  rw [qPhaseProgram_run P ι w rows hw]
  cases hres : boolBasisAddRows (List.replicate w none) rows with
  | some basis => exact affinePacket_phaseSum P ι hι C Q matrix phases hmatrix hphases rows hw basis hres
  | none =>
    symm
    refine Finset.sum_eq_zero fun x hx => absurd (Finset.mem_filter.1 hx).2 ?_
    refine qBitSolve_none w rows hw ?_ x
    rw [qBitSolveProgram_run w rows hw, boolSolveRows, hres]
    rfl

end SymPlGH.Evaluation.Ordinary
