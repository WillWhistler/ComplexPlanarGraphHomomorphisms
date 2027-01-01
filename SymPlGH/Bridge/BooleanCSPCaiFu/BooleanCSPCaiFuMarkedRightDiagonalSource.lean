module

public import SymPlGH.Bridge.BooleanCSPCaiFuGW.BooleanCSPCaiFuGWMarkedDiagonalSource
public import SymPlGH.Bridge.Gadget.GadgetCanonicalHostMachine
public import SymPlGH.Bridge.Gadget.GadgetForeignMarkerMachine
public import SymPlGH.Bridge.Palette.PaletteArityProfile
public import SymPlGH.Bridge.Challenge.ChallengeClosedRawFormula

/-!
# Homogeneous sampling at a right diagonal label

The source label, both arities and the ordered raw input are fixed.
Only the two diagonal entries read by that label vary. Swapping the
two lists in the algebraic Holant sum uses the homogeneous
coefficient theorem.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Diagram SymPlGH.Complexity SymPlGH.Complexity.Structured
open scoped Classical

noncomputable section

variable {K : Type} [Field K]

def BooleanCSPCaiFuMarkedRightDiagonalSource.oppositePalette (palette : Palette K 2) : Palette K 2 :=
  ⟨palette.right, palette.left⟩
open BooleanCSPCaiFuMarkedRightDiagonalSource

def oppositeRawCode (code : RawCode) : RawCode :=
  ⟨code.edgeCount, code.right, code.left⟩

/-- The literal right diagonal mark. -/
def caiFuMarkedRightDiagonalPresentation (P : Presentation 2) (w₀ w₁ : P.K) : Presentation 2 :=
  P.extend [] [guoWilliamsMarkedDiagonalSignature w₀ w₁]

/-- Retune the erased coefficient table without changing the public
input, its labels or its planar rotations. -/
def caiFuMarkedRightDiagonalReweight (P : Presentation 2) (a b u v : P.K)
    (input : PlaneInput (caiFuMarkedRightDiagonalPresentation P a b)) :
    PlaneInput (caiFuMarkedRightDiagonalPresentation P u v) :=
  planeInputEquivOfSameArityProfile _ _ (by
    intro shore
    cases shore <;> simp [caiFuMarkedRightDiagonalPresentation, Presentation.extend,
      Palette.extend, paletteSide, guoWilliamsMarkedDiagonalSignature]) input

/-- Reweighting the marked right diagonal keeps the underlying instance. -/
@[simp] theorem caiFuMarkedRightDiagonalReweight_val (P : Presentation 2) (a b u v : P.K)
    (input : PlaneInput (caiFuMarkedRightDiagonalPresentation P a b)) :
    (caiFuMarkedRightDiagonalReweight P a b u v input).val = input.val := rfl

/-- The number of marked right diagonal rows of a code. -/
def caiFuMarkedRightDiagonalDegree (palette : Palette K 2) (code : RawCode) : ℕ :=
  guoWilliamsMarkedDiagonalDegree (oppositePalette palette) (oppositeRawCode code)

/-- The coefficients of the value as a polynomial in the marked right diagonal. -/
def caiFuMarkedRightDiagonalCoefficient (palette : Palette K 2) (code : RawCode) :
    Fin (caiFuMarkedRightDiagonalDegree palette code + 1) → K :=
  guoWilliamsMarkedDiagonalCoefficient (oppositePalette palette) (oppositeRawCode code)

/-- The planar Holant value with marked right diagonals is the homogeneous diagonal value of the
    marked coefficient at `v` and `u`. -/
theorem caiFuMarkedRightDiagonalPlaneValue_eq_homogeneous (P : Presentation 2) (u v : P.K)
    (input : PlaneInput (caiFuMarkedRightDiagonalPresentation P u v)) :
    planarHolantTarget (caiFuMarkedRightDiagonalPresentation P u v) input =
      guoWilliamsDiagonalHomogeneousValue
        (caiFuMarkedRightDiagonalCoefficient P.palette input.val) v u := by
  let sig := guoWilliamsMarkedDiagonalSignature u v
  let code := input.val
  let original := P.palette.extend [] [sig]
  let flipped := (oppositePalette P.palette).extend [sig] []
  let swapped := oppositeRawCode code
  obtain ⟨left, right, leftOnce, rightOnce⟩ := input.property.1
  have well : swapped.WellFormed flipped := ⟨right, left, rightOnce, leftOnce⟩
  have value : holant original code = holant flipped swapped := by
    unfold holant
    apply Finset.sum_congr rfl
    intro assignment _
    exact mul_comm _ _
  exact value.trans (guoWilliamsMarkedDiagonal_value_eq_homogeneous
    (oppositePalette P.palette) swapped u v well)

/-- The number of foreign vertices of the extended host is the marked right diagonal degree. -/
theorem caiFuMarkedRightDiagonal_foreignCount (P : Presentation 2) (u v : P.K)
    (input : PlaneInput (caiFuMarkedRightDiagonalPresentation P u v)) :
    foreignVertexCount P.palette
        (canonicalExtendedHost P [] [guoWilliamsMarkedDiagonalSignature u v] input).code =
      caiFuMarkedRightDiagonalDegree P.palette input.val := by
  let code := input.val
  have canonicalLabels :
      paletteLabels (canonicalExtendedHost P [] [guoWilliamsMarkedDiagonalSignature u v] input).code =
        closedRawLabelRows code := by
    rw [closedRawLabelRows_eq_ofFn]
    rfl
  rw [foreignVertexCount_eq_paletteLabels_countP, canonicalLabels]
  unfold closedRawLabelRows
  rw [List.countP_append, List.countP_map, List.countP_map]
  have leftNotForeign (row : Row code.edgeCount) (member : row ∈ code.left) :
      decide (IsForeignLabel P.palette (false, row.label)) = false := by
    have hlabel : row.label < P.palette.left.length := by
      have label := (input.property.1.1 row member).choose
      simpa [caiFuMarkedRightDiagonalPresentation, Presentation.extend, Palette.extend] using label
    simp [IsForeignLabel, paletteSide, Nat.not_le.mpr hlabel]
  have rightForeign (row : Row code.edgeCount) (member : row ∈ code.right) :
      decide (IsForeignLabel P.palette (true, row.label)) =
        decide (row.label = P.palette.right.length) := by
    have upper : row.label < P.palette.right.length + 1 := by
      have label := (input.property.1.2.1 row member).choose
      simpa [caiFuMarkedRightDiagonalPresentation, Presentation.extend, Palette.extend] using label
    rw [decide_eq_decide]
    change P.palette.right.length ≤ row.label ↔ row.label = P.palette.right.length
    omega
  have leftCount :
      code.left.countP (fun row => decide (IsForeignLabel P.palette (false, row.label))) =
        code.left.countP (fun _ => false) := by
    apply List.countP_congr
    intro row member
    rw [leftNotForeign row member]
  have rightCount :
      code.right.countP (fun row => decide (IsForeignLabel P.palette (true, row.label))) =
        code.right.countP (fun row => decide (row.label = P.palette.right.length)) := by
    apply List.countP_congr
    intro row member
    rw [rightForeign row member]
  change code.left.countP (fun row => decide (IsForeignLabel P.palette (false, row.label))) +
    code.right.countP (fun row => decide (IsForeignLabel P.palette (true, row.label))) = _
  rw [leftCount, rightCount]
  simp [caiFuMarkedRightDiagonalDegree, guoWilliamsMarkedDiagonalDegree,
    guoWilliamsMarkedDiagonalRows, oppositePalette, oppositeRawCode, List.countP_eq_length_filter, code]
  rfl

/-- The count of marked right rows is a unary number printed from the
original physical label frames. -/
def caiFuMarkedRightDiagonalDegreeProgram (P : Presentation 2) (u v : P.K) :
    Program (PlaneInput (caiFuMarkedRightDiagonalPresentation P u v)) ℕ
      (planeInputBitEncoding (caiFuMarkedRightDiagonalPresentation P u v)) unaryNatBitEncoding := by
  let sig := guoWilliamsMarkedDiagonalSignature u v
  let host := canonicalExtendedHostProgram P [] [sig]
  let paid := foreignMarkerProgram P.palette
  let read : Program (ClosedPalettePlaneCode (P.palette.extend [] [sig])) (List Unit)
      (closedPalettePlaneCodeBitEncoding (P.palette.extend [] [sig])) (listBitEncoding unitBitEncoding) :=
    { run := fun code => paid.run code.code
      outputSize := PolynomialOutputSize.transport_encoding (rawFunction := paid.run)
        ClosedPalettePlaneCode.code _ (fun _ => rfl) (fun _ => rfl) paid.outputSize
      polytime := PolytimeComputable.transport_encoding (rawFunction := paid.run)
        ClosedPalettePlaneCode.code _ (fun _ => rfl) (fun _ => rfl) paid.polytime }
  exact (framedListLengthUnary unitBitEncoding).comp (read.comp host)

/-- The marked right diagonal degree program computes the degree data of the input. -/
@[simp] theorem caiFuMarkedRightDiagonalDegreeProgram_run (P : Presentation 2) (u v : P.K)
    (input : PlaneInput (caiFuMarkedRightDiagonalPresentation P u v)) :
    (caiFuMarkedRightDiagonalDegreeProgram P u v).run input =
      caiFuMarkedRightDiagonalDegree P.palette input.val := by
  change ((foreignMarkerProgram P.palette).run
    (canonicalExtendedHost P [] [guoWilliamsMarkedDiagonalSignature u v] input).code).length = _
  rw [foreignMarkerProgram_length]
  exact caiFuMarkedRightDiagonal_foreignCount P u v input

end

end SymPlGH.Bridge
