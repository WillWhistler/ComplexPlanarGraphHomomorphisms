module

public import SymPlGH.Problem.SplitGridIsingEvaluator
public import SymPlGH.Problem.TwoSorted.TwoSortedTwinCouponExactValue
public import SymPlGH.Problem.TwoSorted.TwoSortedPublicAlgorithmIff
public import SymPlGH.Problem.CoefficientFieldBranches
public import PlanarHom.FixedPowerMachines
public import PlanarHom.FixedFieldPolynomialMachines

/-!
# Ising evaluation of blocks with one twin class at each grid point

The kernel is a product of two-state interactions after absorbing its
endpoint gauges into the twin amplitudes. A common sign character at
each phase residue turns the degree moment on either shore into a
scalar and spin insertions. The amplitudes may give nonperiodic
scalars, so the algorithm computes these from the full degrees.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement PlanarHom.Complexity
open SymPlGH.Complexity.Structured
open scoped BigOperators Classical

/-- A shore indexed by twins at every cube colour. The amplitudes are
constant on the given levels. At each residue, all of the phase power
sums on the levels are multiples of one sign character. -/
structure IsingShoreProfile
    (F : ExactFieldPresentation) (layers twins levels : ℕ) where
  period : ℕ
  period_pos : 0 < period
  level : Fin twins → Fin levels
  amplitude : Fin levels → F.K
  phase : Fin twins → (Fin layers → Fin 2) → F.K
  phaseOrder : ∀ twin colour, phase twin colour ^ period = 1
  bits : Fin period → Fin layers → Bool
  coefficient : Fin levels → Fin period → F.K
  characterLaw : ∀ levelIndex residue colour,
    (∑ twin : Fin twins with level twin = levelIndex,
      phase twin colour ^ residue.val) =
      coefficient levelIndex residue *
        SymPlGH.GHStatement.isingCubeCharacter F (bits residue) colour

namespace IsingShoreProfile

variable {F : ExactFieldPresentation} {layers twins levels : ℕ}
  (S : IsingShoreProfile F layers twins levels)

/-- The weight of a twin at an Ising colour: its amplitude at its level times its phase at the
    colour. -/
def weight (twin : Fin twins) (colour : Fin layers → Fin 2) : F.K :=
  S.amplitude (S.level twin) * S.phase twin colour

/-- The moment of the given degree at an Ising colour: the sum of the weights of all twins raised
    to that degree. -/
def moment (degree : ℕ) (colour : Fin layers → Fin 2) : F.K :=
  ∑ twin : Fin twins, S.weight twin colour ^ degree

/-- The scalar of a degree: the moment of that degree at the zero colour of the Ising cube. -/
def scalar (degree : ℕ) : F.K :=
  S.moment degree (SymPlGH.GHStatement.isingCubeZero layers)

/-- The residue of a degree modulo the period. -/
def degreeResidue (degree : ℕ) : Fin S.period :=
  ⟨degree % S.period, Nat.mod_lt _ S.period_pos⟩

/-- The insertion bits of a degree, read from its residue modulo the period. -/
def insertionAt (degree : ℕ) : Fin layers → Bool :=
  S.bits (S.degreeResidue degree)

private def insertionTable : ShoreInsertionTable layers where
  period := S.period
  period_pos := S.period_pos
  active residue := decide (∃ levelIndex, S.coefficient levelIndex residue ≠ 0)
  insertion := S.bits

private theorem pow_phase_at_residue (degree : ℕ) (twin : Fin twins)
    (colour : Fin layers → Fin 2) :
    S.phase twin colour ^ degree =
      S.phase twin colour ^ (S.degreeResidue degree).val := by
  change _ = _ ^ (degree % S.period)
  calc
    _ = S.phase twin colour ^ (degree % S.period + S.period * (degree / S.period)) :=
      congrArg (fun n => S.phase twin colour ^ n) (Nat.mod_add_div degree S.period).symm
    _ = _ := by simp [pow_add, pow_mul, S.phaseOrder]

private theorem moment_eq_profile (degree : ℕ) (colour : Fin layers → Fin 2) :
    S.moment degree colour =
      (∑ a : Fin levels,
        S.amplitude a ^ degree * S.coefficient a (S.degreeResidue degree)) *
      SymPlGH.GHStatement.isingCubeCharacter F (S.insertionAt degree) colour := by
  let residue := S.degreeResidue degree
  unfold moment weight
  simp only [mul_pow, S.pow_phase_at_residue degree]
  rw [← Finset.sum_fiberwise Finset.univ S.level, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  have h (twin : Fin twins) (ht : twin ∈ Finset.univ.filter (fun t => S.level t = a)) :
      S.amplitude (S.level twin) ^ degree = S.amplitude a ^ degree := by
    rw [(Finset.mem_filter.mp ht).2]
  calc
    _ = ∑ twin : Fin twins with S.level twin = a,
        S.amplitude a ^ degree * S.phase twin colour ^ residue.val := by
      exact Finset.sum_congr rfl (fun twin ht => by rw [h twin ht])
    _ = _ := by
      rw [← Finset.mul_sum, S.characterLaw a residue]
      exact (mul_assoc _ _ _).symm

/-- This equality includes degree zero and residues with zero scalars.
The scalar can be read at the all-zero cube colour, by a fixed sum of
powers in the supplied field. -/
theorem moment_eq_scalar_mul_character (degree : ℕ) (colour : Fin layers → Fin 2) :
    S.moment degree colour =
      S.scalar degree *
        SymPlGH.GHStatement.isingCubeCharacter F (S.insertionAt degree) colour := by
  have hscalar : S.scalar degree =
      ∑ a : Fin levels,
        S.amplitude a ^ degree * S.coefficient a (S.degreeResidue degree) := by
    simpa only [scalar, SymPlGH.GHStatement.isingCubeCharacter_zero, mul_one] using
      S.moment_eq_profile degree (SymPlGH.GHStatement.isingCubeZero layers)
  rw [hscalar, S.moment_eq_profile]

/-- The vertex scalar is polynomial-time computable from a unary input. -/
theorem fp_scalar : FP BitEncoding.unaryNat
    (numberFieldEncoding F.planarHomBasis) S.scalar := by
  exact PlanarHom.FixedFieldPolynomialMachines.fp_sum F.planarHomBasis
    BitEncoding.unaryNat Finset.univ
    (fun degree twin => S.weight twin (SymPlGH.GHStatement.isingCubeZero layers) ^ degree)
    (fun twin _ => PlanarHom.FixedPowerMachines.fp_power F.planarHomBasis
      (S.weight twin (SymPlGH.GHStatement.isingCubeZero layers)))

end IsingShoreProfile

/-- The two-shore square-grid form of a fixed rectangular block.
`block` states the entrywise factorization after absorbing the two
gauge factors into the phases and multiplying the layer parameters.
All constants and colour maps are fixed in the supplied exact field. -/
structure OneClassIsingGrid {l r : ℕ} (P : Presentation l r) where
  layers : ℕ
  leftTwins : ℕ
  rightTwins : ℕ
  leftLevels : ℕ
  rightLevels : ℕ
  left : IsingShoreProfile P.field layers leftTwins leftLevels
  right : IsingShoreProfile P.field layers rightTwins rightLevels
  leftColours : Fin l ≃ (Fin layers → Fin 2) × Fin leftTwins
  rightColours : Fin r ≃ (Fin layers → Fin 2) × Fin rightTwins
  weights : Fin layers → P.field.K
  block : ∀ i j, P.block i j =
    left.weight (leftColours i).2 (leftColours i).1 *
      IsingGrid.kernel weights (leftColours i).1 (rightColours j).1 *
      right.weight (rightColours j).2 (rightColours j).1

private theorem classMoment_prodColour
    {c n t : ℕ} {X K : Type} [Fintype X] [CommSemiring K]
    (cube : X ≃ Fin c) (colour : Fin n ≃ X × Fin t)
    (weight : Fin t → X → K) (degree : ℕ) (x : X) :
    classMoment (fun i => cube (colour i).1)
      (fun i => weight (colour i).2 (colour i).1) (cube x) degree =
      ∑ twin, weight twin x ^ degree := by
  unfold classMoment
  calc
    _ = ∑ pair : X × Fin t, if pair.1 = x then weight pair.2 pair.1 ^ degree else 0 := by
      apply Fintype.sum_equiv colour
      intro i
      simp only [Equiv.apply_eq_iff_eq]
    _ = _ := by
      rw [Fintype.sum_prod_type, Finset.sum_eq_single x]
      · simp
      · intro other _ h
        simp [h]
      · simp

/-- Collect each endpoint factor at its actual degree, then sum over
the twins independently at every vertex. -/
theorem bareValue_eq_classMoments
    {l r c d : ℕ} (P : Presentation l r)
    (leftClass : Fin l → Fin c) (rightClass : Fin r → Fin d)
    (core : Fin c → Fin d → P.field.K)
    (leftWeight : Fin l → P.field.K) (rightWeight : Fin r → P.field.K)
    (hblock : ∀ i j, P.block i j =
      phasedBlock leftClass rightClass core leftWeight rightWeight i j)
    (input : PlaneInput) :
    bareValue P input =
      weightedEdgeTableValue input.val (Classical.choose input.property)
        (fun _ => core)
        (fun v i => classMoment leftClass leftWeight i (input.val.leftDegree v))
        (fun v j => classMoment rightClass rightWeight j (input.val.rightDegree v)) := by
  let g := input.val
  let h : g.Valid := Classical.choose input.property
  let G : CouponIncidence (Fin g.leftVertices) (Fin g.rightVertices) (Fin g.edges.length)
      (Fin 0) :=
    { baseLeft := fun e => ⟨(g.edges.get e).1, (h e).1⟩
      baseRight := fun e => ⟨(g.edges.get e).2, (h e).2⟩
      couponLeft := Fin.elim0
      couponRight := Fin.elim0 }
  have leftDegree (v : Fin g.leftVertices) : G.baseLeftDegree v = g.leftDegree v := by
    change (@Finset.filter _ (fun e => G.baseLeft e = v) (Classical.decPred _) Finset.univ).card = _
    unfold GraphCode.leftDegree
    congr 1
    ext e
    simp [G, Fin.ext_iff, List.get_eq_getElem]
  have rightDegree (v : Fin g.rightVertices) : G.baseRightDegree v = g.rightDegree v := by
    change (@Finset.filter _ (fun e => G.baseRight e = v) (Classical.decPred _) Finset.univ).card = _
    unfold GraphCode.rightDegree
    congr 1
    ext e
    simp [G, Fin.ext_iff, List.get_eq_getElem]
  have ht := G.value_eq_phasedMoments leftClass rightClass
    leftWeight rightWeight core 0
  simpa only [bareValue, CouponIncidence.value, CouponIncidence.weightedBaseValue,
    weightedEdgeTableValue, hblock, Finset.univ_eq_empty (α := Fin 0), Finset.prod_empty,
    mul_one, Nat.zero_mul, Nat.add_zero, leftDegree, rightDegree, G, g, h] using ht

namespace OneClassIsingGrid

variable {l r : ℕ} {P : Presentation l r} (D : OneClassIsingGrid P)

/-- The scalar at a vertex of a plane input, given by the left or right scalar of its degree. -/
def vertexScalar (input : PlaneInput) (v : Fin input.toOrdinaryInput.val.vertices) :
    P.field.K :=
  input.joinVertexFunction
    (fun x => D.left.scalar (input.val.leftDegree x))
    (fun y => D.right.scalar (input.val.rightDegree y)) v

/-- The vertices of a plane input that carry an insertion on the given layer, by the insertion bits
    of their degrees. -/
def sites (input : PlaneInput) (layer : Fin D.layers) :
    Fin input.toOrdinaryInput.val.vertices → Bool :=
  input.joinVertexFunction
    (fun x => D.left.insertionAt (input.val.leftDegree x) layer)
    (fun y => D.right.insertionAt (input.val.rightDegree y) layer)

/-- The bare value is a layered Ising sum with the grid weights and vertex scalars. -/
theorem bareValue_eq_layeredIsing (input : PlaneInput) :
    bareValue P input =
      SymPlGH.GHStatement.layeredIsingSum P.field
        (input.toOrdinaryInput.val.toGraph (Classical.choose input.toOrdinaryInput.property))
        D.weights (D.vertexScalar input) (D.sites input) := by
  let X := Fin D.layers → Fin 2
  let e := Fintype.equivFin X
  let core (x y : Fin (Fintype.card X)) := IsingGrid.kernel D.weights (e.symm x) (e.symm y)
  let leftClass (i : Fin l) := e (D.leftColours i).1
  let rightClass (j : Fin r) := e (D.rightColours j).1
  let leftWeight (i : Fin l) := D.left.weight (D.leftColours i).2 (D.leftColours i).1
  let rightWeight (j : Fin r) := D.right.weight (D.rightColours j).2 (D.rightColours j).1
  have hb : ∀ i j, P.block i j =
      phasedBlock leftClass rightClass core leftWeight rightWeight i j := by
    intro i j
    simpa only [phasedBlock, core, leftClass, rightClass, leftWeight, rightWeight,
      Equiv.symm_apply_apply] using D.block i j
  rw [bareValue_eq_classMoments P leftClass rightClass core leftWeight rightWeight hb]
  rw [← weightedEdgeTableValue_reindex input.val (Classical.choose input.property) e e]
  simp only [core, Equiv.symm_apply_apply, leftClass, rightClass, leftWeight, rightWeight]
  simp_rw [classMoment_prodColour e D.leftColours D.left.weight,
    classMoment_prodColour e D.rightColours D.right.weight]
  change weightedEdgeTableValue input.val (Classical.choose input.property)
    (fun _ => IsingGrid.kernel D.weights)
    (fun v => D.left.moment (input.val.leftDegree v))
    (fun v => D.right.moment (input.val.rightDegree v)) = _
  rw [show (fun v => D.left.moment (input.val.leftDegree v)) =
    (fun v x => D.left.scalar (input.val.leftDegree v) *
      SymPlGH.GHStatement.isingCubeCharacter P.field
        (D.left.insertionAt (input.val.leftDegree v)) x) by
    funext v x
    exact D.left.moment_eq_scalar_mul_character _ _]
  rw [show (fun v => D.right.moment (input.val.rightDegree v)) =
    (fun v x => D.right.scalar (input.val.rightDegree v) *
      SymPlGH.GHStatement.isingCubeCharacter P.field
        (D.right.insertionAt (input.val.rightDegree v)) x) by
    funext v x
    exact D.right.moment_eq_scalar_mul_character _ _]
  exact IsingGrid.weightedKernelValue_eq_layered P.field input D.weights _ _ _ _

private abbrev LocalValueBits (F : ExactFieldPresentation) :=
  F.toValueCodecPresentation.bitEncoding

private abbrev SourceInputBits := BitEncoding.ofLocal SymPlGH.TwoSorted.publicInputBits

/-- Write the degree on each shore in unary. -/
def unaryDegreeRowsProgram :
    Program PlaneInput (List ℕ × List ℕ) publicInputBits
      (SymPlGH.prodBitEncoding (SymPlGH.listBitEncoding SymPlGH.unaryNatBitEncoding)
        (SymPlGH.listBitEncoding SymPlGH.unaryNatBitEncoding)) :=
  let rowsBits := SymPlGH.listBitEncoding (SymPlGH.listBitEncoding SymPlGH.natBitEncoding)
  let rows := (projectSecond publicInputBits (SymPlGH.prodBitEncoding rowsBits rowsBits)).comp
    incidenceGaugeRecordProgram
  let degrees := mapFramedList (framedListLengthUnary SymPlGH.natBitEncoding)
  (degrees.parallel degrees).comp rows

/-- The writer preserves the original vertex order on both shores. -/
theorem unaryDegreeRowsProgram_run (input : PlaneInput) :
    unaryDegreeRowsProgram.run input =
      (List.ofFn input.val.leftDegree, List.ofFn input.val.rightDegree) := by
  change (input.val.leftIncidenceRows.map List.length,
    input.val.rightIncidenceRows.map List.length) = _
  rw [GraphCode.leftIncidenceRows_eq_ofFn, GraphCode.rightIncidenceRows_eq_ofFn]
  simp only [List.map_ofFn, Function.comp_def, List.length_replicate]

private def scalarProgram {F : ExactFieldPresentation} {layers twins levels : ℕ}
    (S : IsingShoreProfile F layers twins levels) :
    Program ℕ F.K SymPlGH.unaryNatBitEncoding (LocalValueBits F) :=
  ((PlanarHom.SourceUnaryRecode.fp_recode.comp S.fp_scalar).comp
    (SymPlGH.Bridge.PlanarHomFieldAnswerRecode.source_to_presentation_bits
      F.planarHomBasis F.toValueCodecPresentation (LinearMap.id : F.K →ₗ[ℚ] F.K))).toLocalProgram
    (LocalValueBits F) (fun _ => rfl)

private def scalarProductProgram :
    Program PlaneInput P.field.K publicInputBits (LocalValueBits P.field) :=
  let F := P.field.toValueCodecPresentation
  let values := ((mapFramedList (scalarProgram D.left)).parallel
    (mapFramedList (scalarProgram D.right))).comp unaryDegreeRowsProgram
  F.multiplicationProgram.comp ((F.fieldListProduct.parallel F.fieldListProduct).comp values)

set_option backward.isDefEq.respectTransparency false in
private theorem scalarProductProgram_run (input : PlaneInput) :
    D.scalarProductProgram.run input = ∏ v, D.vertexScalar input v := by
  simp only [scalarProductProgram, Program.comp_run, Program.parallel_run,
    SymPlGH.Statement.Presentation.fieldListProduct_run,
    SymPlGH.Statement.Presentation.multiplicationProgram_run, unaryDegreeRowsProgram_run,
    mapFramedList_run, List.map_ofFn, List.prod_ofFn, vertexScalar,
    input.prod_joinVertexFunction]
  rfl

private theorem fp_siteList (layer : Fin D.layers) :
    FP SourceInputBits BitEncoding.bool.list (fun input => List.ofFn (D.sites input layer)) := by
  let localSites := BitEncoding.ofLocal (SymPlGH.listBitEncoding SymPlGH.boolBitEncoding)
  have hrecode : FP localSites BitEncoding.bool.list (id : List Bool → List Bool) := by
    exact (PlanarHom.SourceListRecode.fp_recode BitEncoding.bool).transportInput
      (ea := localSites) id (fun xs => by
        change (SymPlGH.listBitEncoding BitEncoding.bool.toFinEncoding).encode xs =
          (SymPlGH.listBitEncoding SymPlGH.boolBitEncoding).encode xs
        simpa only [List.map_id] using
          (SymPlGH.listBitEncoding_encode_map_of_encode_eq BitEncoding.bool.toFinEncoding
            SymPlGH.boolBitEncoding id (fun _ => rfl) xs).symm)
  have h := (FP.ofLocalProgram
    (splitSiteListProgram D.left.insertionTable D.right.insertionTable layer)).comp hrecode
  exact h.congr (fun input => by
    simp only [Function.comp_apply, id_eq, splitSiteListProgram_run, sites,
      input.ofFn_joinVertexFunction, splitInsertionSites]
    rfl)

include D in
/-- The bare value is polynomial-time computable. -/
theorem fp_bareValue :
    FP (BitEncoding.ofLocal publicInputBits)
      (numberFieldEncoding P.field.planarHomBasis) (bareValue P) := by
  have hscalar : FP SourceInputBits (numberFieldEncoding P.field.planarHomBasis)
      (fun input => ∏ v, D.vertexScalar input v) :=
    ((FP.ofLocalProgram D.scalarProductProgram).comp
      (SymPlGH.Bridge.PlanarHomFieldAnswerReverse.presentation_to_source_basis_fp
        P.field.toValueCodecPresentation P.field.planarHomBasis
        (LinearMap.id : P.field.K →ₗ[ℚ] P.field.K))).congr
      (fun input => D.scalarProductProgram_run input)
  have hgraph : FP SourceInputBits SymPlGH.GHStatement.publicInputBits PlaneInput.toOrdinaryInput :=
    PlaneInput.toOrdinaryBitized_polytime
  have heval := SymPlGH.GHStatement.fp_layeredIsingSum_of_clients SourceInputBits
    P.field D.layers PlaneInput.toOrdinaryInput D.weights D.vertexScalar D.sites hscalar
    (fun layer => SymPlGH.GHStatement.fp_requestedSpinIsingValue_of_siteWriters SourceInputBits
      P.field (D.weights layer) PlaneInput.toOrdinaryInput (fun input => D.sites input layer)
      (hgraph.comp SymPlGH.GHStatement.fp_publicPlanarHomGraphCode) (D.fp_siteList layer))
  exact heval.congr (fun input => (D.bareValue_eq_layeredIsing input).symm)

include D in
/-- The bare problem has a polynomial-time algorithm. -/
theorem has_bare_polynomial_time_algorithm : HasBarePolynomialTimeAlgorithm P := by
  have hinput : Nonempty (Turing.TM2ComputableInPolyTime
      encodePlaneInput publicInputBits.encode (id : PlaneInput → PlaneInput)) :=
    ⟨SymPlGH.Bridge.AlphabetMachine.bitizeOutputWitness
      encodePlaneInput encodePlaneInput_injective⟩
  have hfirst := SymPlGH.Complexity.TM2OutputSize.comp_polytime_witnesses
    hinput D.fp_bareValue
  simpa only [HasBarePolynomialTimeAlgorithm, PlanarCounting.Statement.HasPolynomialTimeAlgorithm,
    Function.comp_def, id_eq, BitEncoding.ofLocal, BitEncoding.toFinEncoding] using
    SymPlGH.Complexity.TM2OutputSize.comp_polytime_witnesses hfirst P.field.planar_hom_answer_writer

include D in
/-- The exact symmetric-block evaluator handles arbitrary public plane
multigraphs, including isolated vertices. On a bipartite connected
component it adds the contributions of both shore orientations. -/
theorem hasPolynomialTimeAlgorithm :
    SymPlGH.GHStatement.HasPolynomialTimeAlgorithm P.symmetricBlockPresentation :=
  (bareAlgorithm_iff_publicBlockAlgorithm P).mp D.has_bare_polynomial_time_algorithm

end OneClassIsingGrid
end SymPlGH.TwoSorted
