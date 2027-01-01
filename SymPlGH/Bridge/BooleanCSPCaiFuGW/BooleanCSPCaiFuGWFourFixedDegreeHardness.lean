module

public import SymPlGH.Bridge.BooleanCSPCaiFuGW.BooleanCSPCaiFuGWFourCoverRecognizerPalette
public import SymPlGH.Bridge.BooleanCSPCaiFuGW.BooleanCSPCaiFuGWDiagonalFinisherHardTransport
public import SymPlGH.Bridge.BooleanCSPCaiFuGW.BooleanCSPCaiFuGWExceptionalIncidenceHardness
public import SymPlGH.Complexity.Structured.FramedListProofErasedForall

/-!
# Adaptive hardness with exactly degree-four equality vertices

The cover source starts with only EQ₄ and its required diagonals.
Certified diagonal elimination preserves those names. At the original
palette the only surviving left name is EQ₄, which certifies the
promised fixed-degree oracle input without changing its bytes.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Reduction.Exact

noncomputable section

variable (P : Presentation 2) (a b : P.K)

abbrev BooleanCSPCaiFuGWFourFixedDegreeHardness.base := guoWilliamsGeneratorPresentation P a b
open BooleanCSPCaiFuGWFourFixedDegreeHardness

abbrev BooleanCSPCaiFuGWFourFixedDegreeHardness.fixedModel := CaiFuGWBinaryPlaneFixedDegreeModel
  (caiFuGWBinarySinglePresentation P (guoWilliamsGenerator a b)) 4

abbrev BooleanCSPCaiFuGWFourFixedDegreeHardness.fixedBits := caiFuGWBinaryPlaneFixedDegreeModelBitEncoding
  (caiFuGWBinarySinglePresentation P (guoWilliamsGenerator a b)) 4

def AllFour (input : PlaneInput (base P a b)) : Prop :=
  ∀ row ∈ input.val.left, row.ports.length = 4

def BooleanCSPCaiFuGWFourFixedDegreeHardness.packFixedModel (input : { input : PlaneInput (base P a b) // AllFour P a b input }) :
    fixedModel P a b :=
  ⟨⟨input.val, fun row occurs => Or.inr (input.property row occurs)⟩, input.property⟩

def BooleanCSPCaiFuGWFourFixedDegreeHardness.packFixedModelProgram :
    Program { input : PlaneInput (base P a b) // AllFour P a b input } (fixedModel P a b)
      (BitEncoding.restrict (planeInputBitEncoding (base P a b)) (AllFour P a b))
      (fixedBits P a b) where
  run := packFixedModel P a b
  outputSize := PolynomialOutputSize.transport_encoding Subtype.val (packFixedModel P a b)
    (fun _ => rfl) (fun _ => rfl) (Program.identity (planeInputBitEncoding (base P a b))).outputSize
  polytime := PolytimeComputable.transport_encoding Subtype.val (packFixedModel P a b)
    (fun _ => rfl) (fun _ => rfl) (Program.identity (planeInputBitEncoding (base P a b))).polytime

theorem width_four (input : PlaneInput (base P a b))
    (labels : ∀ row ∈ input.val.left, GuoWilliamsFourStageLeftLabel P a b row.label) :
    AllFour P a b input := by
  intro row occurs
  obtain ⟨bounded, arity⟩ := input.property.1.1 row occurs
  have label : row.label = 4 := (labels row occurs).resolve_right (Nat.not_le.mpr bounded)
  have copyArity : ((base P a b).palette.left.get ⟨row.label, bounded⟩).arity = row.label := by
    simp [base, guoWilliamsGeneratorPresentation, guoWilliamsF2Palette,
      caiFuBoundedCopyPalette, List.get_eq_getElem, List.getElem_map, List.getElem_range, caiFuCopySignature]
  exact arity.trans (copyArity.trans label)

abbrev BooleanCSPCaiFuGWFourFixedDegreeHardness.coverSingle (Q : Presentation 2) :=
  caiFuGWBinarySinglePresentation Q (guoWilliamsGenerator 0 1)

/-- Any literal degree-four cover path over the restricted recognizers
and a certified diagonal family give the promised degree-four query. -/
def guoWilliamsFourFixedDegreeCoverFiniteQuery
    (rows : List (P.K × P.K))
    (hcover : let Q := guoWilliamsFourCoverRecognizerPresentation P a b rows
      (fun p : Fin 2 → Fin 2 => guoWilliamsGenerator (0 : Q.K) 1 (p 0) (p 1)) ∈
        actualBoundaryValues Q.palette 2 (fun _ => false))
    (hInterp : GuoWilliamsDegreeFourDiagonalInterpolation P a b) :
    let Q := guoWilliamsFourCoverRecognizerPresentation P a b rows
    StructuredFiniteQuery (caiFuGWBinaryPlaneFixedDegreeModelBitEncoding (coverSingle Q) 4)
      (fixedBits P a b) (valueBitEncoding Q) (valueBitEncoding P)
      (fun input : CaiFuGWBinaryPlaneFixedDegreeModel (coverSingle Q) 4 =>
        planarHolantTarget (caiFuBoundedCopyPresentation (coverSingle Q) 4) input.val.val)
      (fun input : fixedModel P a b => planarHolantTarget (base P a b) input.val.val) := by
  let Q := guoWilliamsFourCoverRecognizerPresentation P a b rows
  let cover := guoWilliamsCoverFixedToPaletteFiniteQuery Q ⟨0, Nat.zero_lt_succ _⟩ 4
    (guoWilliamsFourCoverRecognizer_eqFour P a b rows) hcover
  let translate := guoWilliamsFourCoverRecognizerFiniteQuery P a b rows
  let remove := guoWilliamsDegreeFourFiniteDiagonalInterpolation P a b hInterp
    (GuoWilliamsFourStageLeftLabel P a b) (Or.inl rfl) rows
  let plain := remove.val.comp (translate.comp cover)
  have certified (input : CaiFuGWBinaryPlaneFixedDegreeModel (coverSingle Q) 4) :
      ∀ query ∈ plain.queries input, AllFour P a b query := by
    intro query member
    change query ∈ ((cover.queries input).flatMap translate.queries).flatMap remove.val.queries at member
    obtain ⟨extended, extendedMem, outputMem⟩ := List.mem_flatMap.mp member
    obtain ⟨small, _, translated⟩ := List.mem_flatMap.mp extendedMem
    exact width_four P a b query (remove.property extended
      (guoWilliamsFourCoverRecognizerFiniteQuery_leftLabels P a b rows small extended translated)
      query outputMem)
  let paid := plain.queryProgram.certifyOutput
    (predicate := fun queries => ∀ query ∈ queries, AllFour P a b query) (fun input => by
    rw [plain.queryProgram_run]
    exact certified input)
  let elementwise := proofErasedForallListProgram (AllFour P a b) (planeInputBitEncoding (base P a b))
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
    change ((listSubtypeOfForall (AllFour P a b) (plain.queryProgram.run input) _).map
      (planarHolantTarget (base P a b) ∘ Subtype.val)) = _
    rw [← List.map_map]
    have evidence : ∀ q ∈ plain.queryProgram.run input, AllFour P a b q :=
      (plain.queryProgram_run input).symm ▸ certified input
    have erased := listSubtypeOfForall_map_val (AllFour P a b) (plain.queryProgram.run input) evidence
    exact congrArg (List.map (planarHolantTarget (base P a b))) (erased.trans (plain.queryProgram_run input))
  exact (congrArg (plain.recover input) answers).trans (plain.correct input)

/-- Hardness on the exact promised degree-four model follows from its
cover query, using the fixed-degree cover seed. -/
theorem guoWilliamsFour_fixedDegreeHard_of_cover
    (rows : List (P.K × P.K))
    (hcover : let Q := guoWilliamsFourCoverRecognizerPresentation P a b rows
      (fun p : Fin 2 → Fin 2 => guoWilliamsGenerator (0 : Q.K) 1 (p 0) (p 1)) ∈
        actualBoundaryValues Q.palette 2 (fun _ => false))
    (hInterp : GuoWilliamsDegreeFourDiagonalInterpolation P a b) :
    CaiFuGWBinaryPlaneFixedDegreeModelEncodedHard
      (caiFuGWBinarySinglePresentation P (guoWilliamsGenerator a b)) 4 := by
  intro problem
  let Q := guoWilliamsFourCoverRecognizerPresentation P a b rows
  obtain ⟨outer⟩ := guo_williams_cover_fixed_four_encoded_hard Q problem
  let inner := guoWilliamsFourFixedDegreeCoverFiniteQuery P a b rows hcover hInterp
  obtain ⟨coefficient, exponent, size⟩ := planarHolantTarget_polynomialOutputSize (base P a b)
  exact ⟨outer.compOfOracleOutputSize inner []
    ⟨coefficient, exponent, fun input => size input.val.val⟩⟩

private theorem coverRegularResources (initial : List (P.K × P.K)) (u v : P.K) :
    GuoWilliamsRegularDiagonalResources
      (guoWilliamsFourCoverRecognizerPresentation P a b (initial ++ guoWilliamsRegularCoverRows P u v))
      u v :=
  guoWilliamsRegularCoverResources_of_named
    (guoWilliamsFourCoverRecognizerPresentation P a b (initial ++ guoWilliamsRegularCoverRows P u v))
    u v (fun x y listed => guoWilliamsFourCoverRecognizer_diagonal P a b _ x y
      (List.mem_append.mpr (Or.inr listed)))

/-- Figure 4.2(c) with its restricted recognizers gives a hard seed
whose oracle queries all have physical equality degree four. -/
theorem guoWilliamsRegularFour_fixedDegreeHard_of_diagonalInterpolation
    (ha : a ≠ 0) (hb : b ≠ 0) (hone : a * b ≠ 1) (hneg : a * b ≠ -1)
    (hInterp : GuoWilliamsDegreeFourDiagonalInterpolation P a b) :
    CaiFuGWBinaryPlaneFixedDegreeModelEncodedHard
      (caiFuGWBinarySinglePresentation P (guoWilliamsGenerator a b)) 4 := by
  let rows := guoWilliamsRegularCoverRows P a b
  let Q := guoWilliamsFourCoverRecognizerPresentation P a b rows
  have resources : GuoWilliamsRegularDiagonalResources Q a b := coverRegularResources P a b [] a b
  have cover := guoWilliamsFinisherRegular_cover_actualBoundary Q a b ha hb hone hneg
    (guoWilliamsFourCoverRecognizer_generator P a b rows)
    resources.theta resources.gamma resources.rho
  exact guoWilliamsFour_fixedDegreeHard_of_cover P a b rows cover hInterp

/-- The product-minus-one Figure 4.2 path has the same fixed-degree
oracle after its additional exact diagonal eliminations. -/
theorem guoWilliamsNegativeOneFour_fixedDegreeHard_of_diagonalInterpolation
    (product : a * b = -1)
    (hInterp : GuoWilliamsDegreeFourDiagonalInterpolation P a b) :
    CaiFuGWBinaryPlaneFixedDegreeModelEncodedHard
      (caiFuGWBinarySinglePresentation P (guoWilliamsGenerator a b)) 4 := by
  let c := 5 / (2 * a)
  let d : P.K := 2 * c
  let initial : List (P.K × P.K) := [((6 * a)⁻¹, -(a / 24)), (-(3 / a), a), (c, c⁻¹)]
  let rows := initial ++ guoWilliamsRegularCoverRows P c⁻¹ d
  let Q := guoWilliamsFourCoverRecognizerPresentation P a b rows
  have named (u v : P.K) (listed : (u, v) ∈ initial) :=
    guoWilliamsFourCoverRecognizer_diagonal P a b rows u v (List.mem_append.mpr (Or.inl listed))
  have resources : GuoWilliamsRegularDiagonalResources Q c⁻¹ d :=
    coverRegularResources P a b initial c⁻¹ d
  have cover := guoWilliamsFinisherNegativeOne_cover_actualBoundary Q a b c product rfl
    (guoWilliamsFourCoverRecognizer_generator P a b rows)
    (named _ _ List.mem_cons_self)
    (named _ _ (List.mem_cons_of_mem _ List.mem_cons_self))
    (named _ _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
    resources
  exact guoWilliamsFour_fixedDegreeHard_of_cover P a b rows cover hInterp

/-- Figure 4.2(a) with only the named recognizers keeps the fixed
EQ₄ oracle in the zero-left case. -/
theorem guoWilliamsZeroLeftFour_fixedDegreeHard_of_diagonalInterpolation
    (hb : b ≠ 0) (hInterp : GuoWilliamsDegreeFourDiagonalInterpolation P 0 b) :
    CaiFuGWBinaryPlaneFixedDegreeModelEncodedHard
      (caiFuGWBinarySinglePresentation P (guoWilliamsGenerator 0 b)) 4 := by
  let twice : P.K := 2 * b
  let initial : List (P.K × P.K) := [(b, b⁻¹)]
  let rows := initial ++ guoWilliamsRegularCoverRows P b⁻¹ twice
  let Q := guoWilliamsFourCoverRecognizerPresentation P 0 b rows
  have cover := guoWilliamsFinisherZeroLeft_cover_actualBoundary Q b hb
    (guoWilliamsFourCoverRecognizer_generator P 0 b rows)
    (guoWilliamsFourCoverRecognizer_diagonal P 0 b rows b b⁻¹
      (List.mem_append.mpr (Or.inl List.mem_cons_self)))
    (coverRegularResources P 0 b initial b⁻¹ twice)
  exact guoWilliamsFour_fixedDegreeHard_of_cover P 0 b rows cover hInterp

/-- The zero-right Figure 4.2 path uses the same fixed EQ₄ oracle. -/
theorem guoWilliamsZeroRightFour_fixedDegreeHard_of_diagonalInterpolation
    (ha : a ≠ 0) (hInterp : GuoWilliamsDegreeFourDiagonalInterpolation P a 0) :
    CaiFuGWBinaryPlaneFixedDegreeModelEncodedHard
      (caiFuGWBinarySinglePresentation P (guoWilliamsGenerator a 0)) 4 := by
  let twice : P.K := 2 * a
  let initial : List (P.K × P.K) := [(a⁻¹, a)]
  let rows := initial ++ guoWilliamsRegularCoverRows P twice a⁻¹
  let Q := guoWilliamsFourCoverRecognizerPresentation P a 0 rows
  have cover := guoWilliamsFinisherZeroRight_cover_actualBoundary Q a ha
    (guoWilliamsFourCoverRecognizer_generator P a 0 rows)
    (guoWilliamsFourCoverRecognizer_diagonal P a 0 rows a⁻¹ a
      (List.mem_append.mpr (Or.inl List.mem_cons_self)))
    (coverRegularResources P a 0 initial twice a⁻¹)
  exact guoWilliamsFour_fixedDegreeHard_of_cover P a 0 rows cover hInterp

end

end SymPlGH.Bridge
