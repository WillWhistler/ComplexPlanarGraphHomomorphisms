module

public import SymPlGH.Bridge.BooleanCSPCaiFuXZZ.BooleanCSPCaiFuXZZPlanarSignedNandLeafRowProgram
public import SymPlGH.Problem.GraphMatrix.GraphMatrixIndependentSetPowerTwoNodesProgram
public import SymPlGH.Problem.GraphMatrix.GraphMatrixRationalLagrangePrefixEval
public import SymPlGH.Complexity.Structured.RationalAlternatingSum
public import PlanarHom.LocalUnaryRecode
public import PlanarHom.LocalListRecode

/-!
# Paid signed NAND recovery from public cover answers

The source's literal unary rows pay for the interpolation nodes and for the
sign `(-1)^m`. The oracle answer list is rationalized, interpolated, evaluated
at `-1`, and then converted to the exact natural count.
-/

@[expose] public section

namespace SymPlGH.Bridge

open PlanarCounting.Statement
open SymPlGH.GHStatement
open PlanarHom.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Problem.GraphMatrix
open Polynomial

noncomputable abbrev SourceBits_booleanCSPCaiFuXZZPlanarSignedNandRecoveryProgram :=
  MixedCode.encoding.restrict (MixedCode.PlanarValid 1 1)
abbrev N_booleanCSPCaiFuXZZPlanarSignedNandRecoveryProgram := natBitEncoding
abbrev Q_booleanCSPCaiFuXZZPlanarSignedNandRecoveryProgram := ratBitEncoding
abbrev NR_booleanCSPCaiFuXZZPlanarSignedNandRecoveryProgram := listBitEncoding N_booleanCSPCaiFuXZZPlanarSignedNandRecoveryProgram
abbrev QR_booleanCSPCaiFuXZZPlanarSignedNandRecoveryProgram := listBitEncoding Q_booleanCSPCaiFuXZZPlanarSignedNandRecoveryProgram
noncomputable abbrev I_booleanCSPCaiFuXZZPlanarSignedNandRecoveryProgram :=
  prodBitEncoding SourceBits_booleanCSPCaiFuXZZPlanarSignedNandRecoveryProgram.toFinEncoding NR_booleanCSPCaiFuXZZPlanarSignedNandRecoveryProgram

/-- Count the actual marked unary rows in local unary encoding, with one
physical list frame paying for each marker. -/
noncomputable def xzzSignedNandMarkCountProgram :
    Program {g : MixedCode // g.PlanarValid 1 1} ℕ
      SourceBits_booleanCSPCaiFuXZZPlanarSignedNandRecoveryProgram.toFinEncoding unaryNatBitEncoding := by
  let sourceMarks := xzzSignedNandRawMarks_fp.toLocalProgram
    BitEncoding.nat.list.toFinEncoding (by intro _; rfl)
  let localMarks := (PlanarHom.LocalListRecode.localProgram BitEncoding.nat).comp
    sourceMarks
  exact (framedListLengthUnary BitEncoding.nat.toFinEncoding).comp localMarks

/-- The mark count program returns the number of unary constraints. -/
@[simp] theorem xzzSignedNandMarkCountProgram_run
    (source : {g : MixedCode // g.PlanarValid 1 1}) :
    xzzSignedNandMarkCountProgram.run source =
      source.val.unaries.length := by
  change (source.val.unaries.map Prod.fst).length =
    source.val.unaries.length
  simp

/-- Source-paid nodes `2^0, ..., 2^m` in the exact sample order. -/
noncomputable def xzzSignedNandNodeRowProgram :
    Program {g : MixedCode // g.PlanarValid 1 1} (List ℚ)
      SourceBits_booleanCSPCaiFuXZZPlanarSignedNandRecoveryProgram.toFinEncoding QR_booleanCSPCaiFuXZZPlanarSignedNandRecoveryProgram :=
  independentSetPowerTwoNodeRowProgram.comp
    xzzSignedNandMarkCountProgram

/-- The node row program lists the interpolation nodes. -/
@[simp] theorem xzzSignedNandNodeRowProgram_run
    (source : {g : MixedCode // g.PlanarValid 1 1}) :
    xzzSignedNandNodeRowProgram.run source =
      (List.range (source.val.unaries.length + 1)).map
        (fun index => (2 : ℚ) ^ index) := by
  simp [xzzSignedNandNodeRowProgram]

/-- Evaluation at `-1` before the source parity correction. -/
noncomputable def xzzRationalAlternatingValueProgram :
    Program (List ℚ) ℚ QR_booleanCSPCaiFuXZZPlanarSignedNandRecoveryProgram Q_booleanCSPCaiFuXZZPlanarSignedNandRecoveryProgram :=
  rationalListSum.comp
    ((mapFramedList rationalAlternatingEntry).comp
      (enumerateFramedList Q_booleanCSPCaiFuXZZPlanarSignedNandRecoveryProgram))

/-- The alternating value program computes the alternating sum of the coefficients. -/
@[simp] theorem xzzRationalAlternatingValueProgram_run
    (coefficients : List ℚ) :
    xzzRationalAlternatingValueProgram.run coefficients =
      (coefficients.mapIdx (fun index value =>
        value * (-1 : ℚ) ^ index)).sum := by
  simp only [xzzRationalAlternatingValueProgram, Program.comp_run,
    rationalListSum_run, mapFramedList_run, enumerateFramedList_run]
  rw [List.mapIdx_eq_ofFn, List.map_ofFn, List.mapIdx_eq_ofFn]
  congr 1
  apply congrArg List.ofFn
  funext index
  exact rationalAlternatingEntry_run index.val _

/-- The total recovery machine accepts arbitrary natural response lists.
On the actual public sample row its result is the signed NAND source count. -/
noncomputable def xzzSignedNandCoverRecoveryProgram :
    Program ({g : MixedCode // g.PlanarValid 1 1} × List ℕ) ℕ I_booleanCSPCaiFuXZZPlanarSignedNandRecoveryProgram N_booleanCSPCaiFuXZZPlanarSignedNandRecoveryProgram := by
  let source := projectFirst SourceBits_booleanCSPCaiFuXZZPlanarSignedNandRecoveryProgram.toFinEncoding NR_booleanCSPCaiFuXZZPlanarSignedNandRecoveryProgram
  let answers := projectSecond SourceBits_booleanCSPCaiFuXZZPlanarSignedNandRecoveryProgram.toFinEncoding NR_booleanCSPCaiFuXZZPlanarSignedNandRecoveryProgram
  let count := xzzSignedNandMarkCountProgram.comp source
  let nodes := xzzSignedNandNodeRowProgram.comp source
  let samples := (mapFramedList naturalToRational).comp answers
  let coefficients := rationalLagrangePolynomialProgram.comp
    (nodes.fanout samples)
  let value := xzzRationalAlternatingValueProgram.comp coefficients
  let parity := SymPlGH.Complexity.TM2NatParity.program.comp
    (unaryToBinary.comp count)
  let negValue := rationalNegation.comp value
  let signed := (selectByBool Q_booleanCSPCaiFuXZZPlanarSignedNandRecoveryProgram).comp
    (parity.fanout (negValue.fanout value))
  exact rationalNumeratorToNatural.comp signed

/-- The recovery program recovers the signed NAND value from the cover answers, with the sign given
    by the parity of the number of unaries. -/
@[simp] theorem xzzSignedNandCoverRecoveryProgram_run
    (source : {g : MixedCode // g.PlanarValid 1 1})
    (answers : List ℕ) :
    xzzSignedNandCoverRecoveryProgram.run (source, answers) =
      (if source.val.unaries.length.bodd then
        -xzzRationalAlternatingValueProgram.run
          (rationalLagrangePolynomialProgram.run
            (xzzSignedNandNodeRowProgram.run source,
              answers.map naturalToRational.run))
      else
        xzzRationalAlternatingValueProgram.run
          (rationalLagrangePolynomialProgram.run
            (xzzSignedNandNodeRowProgram.run source,
              answers.map naturalToRational.run))).num.toNat := by
  simp [xzzSignedNandCoverRecoveryProgram,
    xzzRationalAlternatingValueProgram_run,
    rationalLagrangePolynomialProgram_run]
  rfl

/-- Natural public vertex-cover answers to the physically printed sample
row. The same expression is the public oracle's answer on every query. -/
noncomputable def xzzSignedNandCoverAnswerRow
    (source : {g : MixedCode // g.PlanarValid 1 1}) : List ℕ :=
  (xzzSignedNandLeafTypedRow source).map fun query =>
    Nat.card {cover : Finset
        (Fin (PlaneGraphInput.toLocalGraphCode query).val.variableCount) //
      GraphVertexCover
        (edgesOfCode (PlaneGraphInput.toLocalGraphCode query)) cover}

private theorem xzzSignedNandMarkCount_eq_typed
    (source : {g : MixedCode // g.PlanarValid 1 1}) :
    (xzzSignedNandMarks source).length = source.val.unaries.length := by
  simp [xzzSignedNandMarks]

private theorem xzzSignedNandNodeRow_eq_typed
    (source : {g : MixedCode // g.PlanarValid 1 1}) :
    xzzSignedNandNodeRowProgram.run source =
      List.ofFn (xzzMarkedLeafNode
        (xzzSignedNandPlainInput source)
        (xzzSignedNandMarks source)) := by
  rw [xzzSignedNandNodeRowProgram_run, List.ofFn_eq_map]
  rw [← xzzSignedNandMarkCount_eq_typed source]
  rw [← List.map_coe_finRange_eq_range]
  simp only [List.map_map, Function.comp_def]
  apply List.map_congr_left
  intro index _
  rfl

private theorem xzzSignedNandAnswerRow_samples
    (source : {g : MixedCode // g.PlanarValid 1 1}) :
    (xzzSignedNandCoverAnswerRow source).map naturalToRational.run =
      List.ofFn (fun index : Fin
        (xzzSignedNandNodeRowProgram.run source).length =>
        (xzzMarkedLeafPolynomial
          (xzzSignedNandPlainInput source)
          (xzzSignedNandMarks source)).eval
            ((xzzSignedNandNodeRowProgram.run source).get index)) := by
  have hlength : (xzzSignedNandNodeRowProgram.run source).length =
      source.val.unaries.length + 1 := by
    simp
  simp only [hlength]
  simp only [xzzSignedNandCoverAnswerRow,
    xzzSignedNandLeafTypedRow, List.map_ofFn]
  have hlen := xzzSignedNandMarkCount_eq_typed source
  congr 1
  funext index
  simp only [Function.comp_apply, naturalToRational_run]
  have hnode : (xzzSignedNandNodeRowProgram.run source).get
      (Fin.cast hlength.symm index) =
      (2 : ℚ) ^ index.val := by
    simp [xzzSignedNandNodeRowProgram_run]
  simp only [hnode]
  change caiFuXZZGeneralPublicCoverValue
      (xzzMarkedLeafPublicQuery
        (xzzSignedNandPlainInput source)
        (xzzSignedNandMarks source) index.val) = _
  exact xzzMarkedLeafPublicQuery_coverSample _ _ _

/-- Exact source-paid answer correction, before restricting to the
nonnegative formula-count image. -/
theorem xzzSignedNandCoverRecoveryProgram_correct
    (source : {g : MixedCode // g.PlanarValid 1 1}) :
    xzzSignedNandCoverRecoveryProgram.run
      (source, xzzSignedNandCoverAnswerRow source) =
        (xzzSignedMarkedValue
          (xzzSignedNandPlainInput source)
          (xzzSignedNandMarks source)).num.toNat := by
  let input := xzzSignedNandPlainInput source
  let marks := xzzSignedNandMarks source
  let p := xzzMarkedLeafPolynomial input marks
  let nodes := xzzSignedNandNodeRowProgram.run source
  have hnodup : nodes.Nodup := by
    dsimp [nodes]
    rw [xzzSignedNandNodeRow_eq_typed]
    exact List.nodup_ofFn.mpr
      (xzzMarkedLeafNode_injective input marks)
  have hdegree : p.degree < nodes.length := by
    have hlen : nodes.length = marks.length + 1 := by
      simp only [nodes, xzzSignedNandNodeRowProgram_run,
        List.length_map, List.length_range]
      rw [xzzSignedNandMarkCount_eq_typed source]
    rw [hlen]
    exact
      xzzMarkedLeafPolynomial_degree_lt input marks
  have hnatDegree : p.natDegree < nodes.length := by
    by_cases hp : p = 0
    · simp [hp, nodes]
    · exact (Polynomial.natDegree_lt_iff_degree_lt hp).2 hdegree
  rw [xzzSignedNandCoverRecoveryProgram_run,
    xzzSignedNandAnswerRow_samples source,
    rationalLagrangePolynomialProgram_correct
      nodes p hnodup hdegree]
  have hsum : xzzRationalAlternatingValueProgram.run
      (List.ofFn fun index : Fin nodes.length => p.coeff index.val) =
        p.eval (-1) := by
    simpa only [xzzRationalAlternatingValueProgram_run,
      List.mapIdx_eq_ofFn, List.get_ofFn,
      List.length_ofFn, List.sum_ofFn, Fin.val_cast,
      Finset.sum_range] using
      (Polynomial.eval_eq_sum_range' hnatDegree (-1)).symm
  rw [hsum]
  have hsign :
      (if source.val.unaries.length.bodd then
        -p.eval (-1) else p.eval (-1)) =
      (-1 : ℚ) ^ marks.length * p.eval (-1) := by
    rw [xzzSignedNandMarkCount_eq_typed source]
    rw [neg_one_pow_eq_pow_mod_two, Nat.mod_two_of_bodd]
    cases source.val.unaries.length.bodd <;> simp
  rw [hsign]
  exact congrArg (fun value : ℚ => value.num.toNat)
    (xzzMarkedLeafPolynomial_eval_negOne input marks)

end SymPlGH.Bridge
