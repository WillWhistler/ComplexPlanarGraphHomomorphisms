module

public import SymPlGH.Bridge.BooleanCSPCaiFuGW.BooleanCSPCaiFuGWThreeRestrictedDiagonalInterpolation
public import SymPlGH.Bridge.BooleanCSPCaiFuGW.BooleanCSPCaiFuGWCoverFixedDegreeLabelBridge
public import SymPlGH.Bridge.BooleanCSPCaiFuGW.BooleanCSPCaiFuGWDiagonalFinisherHardTransport
public import SymPlGH.Bridge.BooleanCSPCaiFuGW.BooleanCSPCaiFuGWExceptionalIncidenceHardness
public import SymPlGH.Complexity.Structured.FramedListProofErasedForall

/-!
# Adaptive hardness with exactly degree-three equality vertices

The cover source starts with only EQ₃ and its required diagonals.
Certified diagonal elimination preserves those names. At the original
palette the only surviving left name is EQ₃, which certifies the
promised fixed-degree oracle input without changing its bytes.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Reduction.Exact

noncomputable section

variable (P : Presentation 2) (a b : P.K)

abbrev BooleanCSPCaiFuGWThreeFixedDegreeHardness.base := guoWilliamsGeneratorPresentation P a b
open BooleanCSPCaiFuGWThreeFixedDegreeHardness

abbrev BooleanCSPCaiFuGWThreeFixedDegreeHardness.fixedModel := CaiFuGWBinaryPlaneFixedDegreeModel
  (caiFuGWBinarySinglePresentation P (guoWilliamsGenerator a b)) 3

abbrev BooleanCSPCaiFuGWThreeFixedDegreeHardness.fixedBits := caiFuGWBinaryPlaneFixedDegreeModelBitEncoding
  (caiFuGWBinarySinglePresentation P (guoWilliamsGenerator a b)) 3

def AllThree (input : PlaneInput (base P a b)) : Prop :=
  ∀ row ∈ input.val.left, row.ports.length = 3

def BooleanCSPCaiFuGWThreeFixedDegreeHardness.packFixedModel (input : { input : PlaneInput (base P a b) // AllThree P a b input }) :
    fixedModel P a b :=
  ⟨⟨input.val, fun row occurs => Or.inl (input.property row occurs)⟩, input.property⟩

def BooleanCSPCaiFuGWThreeFixedDegreeHardness.packFixedModelProgram :
    Program { input : PlaneInput (base P a b) // AllThree P a b input } (fixedModel P a b)
      (BitEncoding.restrict (planeInputBitEncoding (base P a b)) (AllThree P a b))
      (fixedBits P a b) where
  run := packFixedModel P a b
  outputSize := PolynomialOutputSize.transport_encoding Subtype.val (packFixedModel P a b)
    (fun _ => rfl) (fun _ => rfl) (Program.identity (planeInputBitEncoding (base P a b))).outputSize
  polytime := PolytimeComputable.transport_encoding Subtype.val (packFixedModel P a b)
    (fun _ => rfl) (fun _ => rfl) (Program.identity (planeInputBitEncoding (base P a b))).polytime

theorem width_three (input : PlaneInput (base P a b))
    (labels : ∀ row ∈ input.val.left, GuoWilliamsThreeStageLeftLabel P a b row.label) :
    AllThree P a b input := by
  intro row occurs
  obtain ⟨bounded, arity⟩ := input.property.1.1 row occurs
  have label : row.label = 3 := (labels row occurs).resolve_right (Nat.not_le.mpr bounded)
  have copyArity : ((base P a b).palette.left.get ⟨row.label, bounded⟩).arity = row.label := by
    simp [base, guoWilliamsGeneratorPresentation, guoWilliamsF2Palette,
      caiFuBoundedCopyPalette, List.get_eq_getElem, List.getElem_map, List.getElem_range, caiFuCopySignature]
  exact arity.trans (copyArity.trans label)

abbrev BooleanCSPCaiFuGWThreeFixedDegreeHardness.coverSingle (Q : Presentation 2) :=
  caiFuGWBinarySinglePresentation Q (guoWilliamsGenerator 0 1)

/-- Any literal degree-three cover path over the restricted recognizers
and a certified diagonal family give the promised degree-three query. -/
def guoWilliamsThreeFixedDegreeCoverFiniteQuery
    (rows : List (P.K × P.K))
    (hcover : let Q := guoWilliamsThreeCoverRecognizerPresentation P a b rows
      (fun p : Fin 2 → Fin 2 => guoWilliamsGenerator (0 : Q.K) 1 (p 0) (p 1)) ∈
        actualBoundaryValues Q.palette 2 (fun _ => false))
    (hInterp : GuoWilliamsDegreeThreeDiagonalInterpolation P a b) :
    let Q := guoWilliamsThreeCoverRecognizerPresentation P a b rows
    StructuredFiniteQuery (caiFuGWBinaryPlaneFixedDegreeModelBitEncoding (coverSingle Q) 3)
      (fixedBits P a b) (valueBitEncoding Q) (valueBitEncoding P)
      (fun input : CaiFuGWBinaryPlaneFixedDegreeModel (coverSingle Q) 3 =>
        planarHolantTarget (caiFuBoundedCopyPresentation (coverSingle Q) 4) input.val.val)
      (fun input : fixedModel P a b => planarHolantTarget (base P a b) input.val.val) := by
  let Q := guoWilliamsThreeCoverRecognizerPresentation P a b rows
  let cover := guoWilliamsCoverFixedToPaletteFiniteQuery Q ⟨0, Nat.zero_lt_succ _⟩ 3
    (guoWilliamsThreeCoverRecognizer_eqThree P a b rows) hcover
  let translate := guoWilliamsThreeCoverRecognizerFiniteQuery P a b rows
  let remove := guoWilliamsDegreeThreeFiniteDiagonalInterpolation P a b hInterp
    (GuoWilliamsThreeStageLeftLabel P a b) (Or.inl rfl) rows
  let plain := remove.val.comp (translate.comp cover)
  have certified (input : CaiFuGWBinaryPlaneFixedDegreeModel (coverSingle Q) 3) :
      ∀ query ∈ plain.queries input, AllThree P a b query := by
    intro query member
    change query ∈ ((cover.queries input).flatMap translate.queries).flatMap remove.val.queries at member
    obtain ⟨extended, extendedMem, outputMem⟩ := List.mem_flatMap.mp member
    obtain ⟨small, _, translated⟩ := List.mem_flatMap.mp extendedMem
    exact width_three P a b query (remove.property extended
      (guoWilliamsThreeCoverRecognizerFiniteQuery_leftLabels P a b rows small extended translated)
      query outputMem)
  let paid := plain.queryProgram.certifyOutput
    (predicate := fun queries => ∀ query ∈ queries, AllThree P a b query) (fun input => by
    rw [plain.queryProgram_run]
    exact certified input)
  let elementwise := proofErasedForallListProgram (AllThree P a b) (planeInputBitEncoding (base P a b))
  let pack := mapFramedList (packFixedModelProgram P a b)
  let query := pack.comp (elementwise.comp paid)
  refine {
    queries := query.run
    recover := plain.recover
    correct := ?_
    queryProgram := query
    recoveryProgram := plain.recoveryProgram
    queryProgram_run := fun _ => rfl
    recoveryProgram_run := plain.recoveryProgram_run }
  intro input
  have answers :
      (query.run input).map (fun output : fixedModel P a b => planarHolantTarget (base P a b) output.val.val) =
        (plain.queries input).map (planarHolantTarget (base P a b)) := by
    change (pack.run ((elementwise.comp paid).run input)).map _ = _
    rw [mapFramedList_run, List.map_map]
    change ((listSubtypeOfForall (AllThree P a b) (plain.queryProgram.run input) _).map
      (planarHolantTarget (base P a b) ∘ Subtype.val)) = _
    rw [← List.map_map]
    have evidence : ∀ q ∈ plain.queryProgram.run input, AllThree P a b q :=
      (plain.queryProgram_run input).symm ▸ certified input
    have erased := listSubtypeOfForall_map_val (AllThree P a b) (plain.queryProgram.run input) evidence
    exact congrArg (List.map (planarHolantTarget (base P a b))) (erased.trans (plain.queryProgram_run input))
  exact (congrArg (plain.recover input) answers).trans (plain.correct input)

/-- Hardness on the exact promised degree-three model follows from its
cover query, using the fixed-degree cover seed. -/
theorem guoWilliamsThree_fixedDegreeHard_of_cover
    (rows : List (P.K × P.K))
    (hcover : let Q := guoWilliamsThreeCoverRecognizerPresentation P a b rows
      (fun p : Fin 2 → Fin 2 => guoWilliamsGenerator (0 : Q.K) 1 (p 0) (p 1)) ∈
        actualBoundaryValues Q.palette 2 (fun _ => false))
    (hInterp : GuoWilliamsDegreeThreeDiagonalInterpolation P a b) :
    CaiFuGWBinaryPlaneFixedDegreeModelEncodedHard
      (caiFuGWBinarySinglePresentation P (guoWilliamsGenerator a b)) 3 := by
  intro problem
  let Q := guoWilliamsThreeCoverRecognizerPresentation P a b rows
  obtain ⟨outer⟩ := guo_williams_cover_fixed_three_encoded_hard Q problem
  let inner := guoWilliamsThreeFixedDegreeCoverFiniteQuery P a b rows hcover hInterp
  obtain ⟨coefficient, exponent, size⟩ := planarHolantTarget_polynomialOutputSize (base P a b)
  exact ⟨outer.compOfOracleOutputSize inner []
    ⟨coefficient, exponent, fun input => size input.val.val⟩⟩


private theorem coverRegularResources (initial : List (P.K × P.K)) (u v : P.K) :
    GuoWilliamsRegularDiagonalResources
      (guoWilliamsThreeCoverRecognizerPresentation P a b (initial ++ guoWilliamsRegularCoverRows P u v))
      u v :=
  guoWilliamsRegularCoverResources_of_named
    (guoWilliamsThreeCoverRecognizerPresentation P a b (initial ++ guoWilliamsRegularCoverRows P u v))
    u v (fun x y listed => guoWilliamsThreeCoverRecognizer_diagonal P a b _ x y
      (List.mem_append.mpr (Or.inr listed)))

/-- Figure 3.2(c) with its restricted recognizers gives a hard seed
whose oracle queries all have physical equality degree three. -/
theorem guoWilliamsRegularThree_fixedDegreeHard_of_diagonalInterpolation
    (ha : a ≠ 0) (hb : b ≠ 0) (hone : a * b ≠ 1) (hneg : a * b ≠ -1)
    (hInterp : GuoWilliamsDegreeThreeDiagonalInterpolation P a b) :
    CaiFuGWBinaryPlaneFixedDegreeModelEncodedHard
      (caiFuGWBinarySinglePresentation P (guoWilliamsGenerator a b)) 3 := by
  let rows := guoWilliamsRegularCoverRows P a b
  let Q := guoWilliamsThreeCoverRecognizerPresentation P a b rows
  have resources : GuoWilliamsRegularDiagonalResources Q a b := coverRegularResources P a b [] a b
  have cover := guoWilliamsFinisherRegular_cover_actualBoundary Q a b ha hb hone hneg
    (guoWilliamsThreeCoverRecognizer_generator P a b rows)
    resources.theta resources.gamma resources.rho
  exact guoWilliamsThree_fixedDegreeHard_of_cover P a b rows cover hInterp

/-- The product-minus-one Figure 3.2 path has the same fixed-degree
oracle after its additional exact diagonal eliminations. -/
theorem guoWilliamsNegativeOneThree_fixedDegreeHard_of_diagonalInterpolation
    (product : a * b = -1)
    (hInterp : GuoWilliamsDegreeThreeDiagonalInterpolation P a b) :
    CaiFuGWBinaryPlaneFixedDegreeModelEncodedHard
      (caiFuGWBinarySinglePresentation P (guoWilliamsGenerator a b)) 3 := by
  let c := 5 / (2 * a)
  let d : P.K := 2 * c
  let initial : List (P.K × P.K) := [((6 * a)⁻¹, -(a / 24)), (-(3 / a), a), (c, c⁻¹)]
  let rows := initial ++ guoWilliamsRegularCoverRows P c⁻¹ d
  let Q := guoWilliamsThreeCoverRecognizerPresentation P a b rows
  have named (u v : P.K) (listed : (u, v) ∈ initial) :=
    guoWilliamsThreeCoverRecognizer_diagonal P a b rows u v (List.mem_append.mpr (Or.inl listed))
  have resources : GuoWilliamsRegularDiagonalResources Q c⁻¹ d :=
    coverRegularResources P a b initial c⁻¹ d
  have cover := guoWilliamsFinisherNegativeOne_cover_actualBoundary Q a b c product rfl
    (guoWilliamsThreeCoverRecognizer_generator P a b rows)
    (named _ _ List.mem_cons_self)
    (named _ _ (List.mem_cons_of_mem _ List.mem_cons_self))
    (named _ _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
    resources
  exact guoWilliamsThree_fixedDegreeHard_of_cover P a b rows cover hInterp


end

end SymPlGH.Bridge
