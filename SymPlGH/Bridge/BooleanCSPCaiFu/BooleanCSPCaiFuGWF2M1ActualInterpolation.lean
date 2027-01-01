module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuGWF2M1PaidFinisher
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuGWF3M2ActualInterpolation
public import SymPlGH.Bridge.BooleanCSPCaiFuGW.BooleanCSPCaiFuGWZeroProductFinishers

/-!
# Exact marked-diagonal queries from the paid F₂ M₁ finishers

The two finite-query endpoints below use the checked three-choice
physical code printers. The source supplies a paid right starter, its
exact recursive matrix table, and a circle certificate. The spectral
and hard-source hypotheses are kept explicit at their callers.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Reduction.Exact
open scoped Matrix

noncomputable section

abbrev F2M1RightCodeAt (P : Presentation 2) (a b : P.K) :=
  PaletteLabelledOpenBoundary (guoWilliamsF2Palette a b) (fun _ : Fin 2 => false)

abbrev F2M1LeftCodeAt (P : Presentation 2) (a b : P.K) :=
  PaletteLabelledOpenBoundary (guoWilliamsF2Palette a b) (fun _ : Fin 2 => true)

abbrev f2m1RightBitsAt (P : Presentation 2) (a b : P.K) :=
  paletteLabelledOpenBoundaryEncoding (guoWilliamsF2Palette a b)
    (fun _ : Fin 2 => false)

abbrev f2m1LeftBitsAt (P : Presentation 2) (a b : P.K) :=
  paletteLabelledOpenBoundaryEncoding (guoWilliamsF2Palette a b)
    (fun _ : Fin 2 => true)

/-- Any physically printed three-choice diagonal finisher with exact
matrix rows and circles zero yields the marked-diagonal finite query. -/
def guoWilliamsThreeChoiceActualInterpolation
    (P : Presentation 2) (a b : P.K)
    (F : Matrix (Fin 2) (Fin 3) P.K)
    (M : Matrix (Fin 3) (Fin 3) P.K)
    (finished : Fin 3 →
      PaletteFormalBoundary (guoWilliamsF2Palette a b) (fun _ : Fin 2 => false) →
      PaletteFormalBoundary (guoWilliamsF2Palette a b) (fun _ : Fin 2 => true))
    (finisher : Program (ℕ × F2M1RightCodeAt P a b) (F2M1LeftCodeAt P a b)
      (prodBitEncoding natBitEncoding (f2m1RightBitsAt P a b))
      (f2m1LeftBitsAt P a b))
    (finisherExact : ∀ label source,
      finisher.run (label.val, PaletteLabelledOpenBoundary.ofBoundary source) =
        PaletteLabelledOpenBoundary.ofBoundary (finished label source))
    (finisherCircles : ∀ label source,
      source.gadget.shape.circles = 0 →
      (finished label source).gadget.shape.circles = 0)
    (finisherValue : ∀ label source,
      (∀ x y : Fin 2, source.sourceValue ![x,y] = source.sourceValue ![y,x]) →
      ∀ x y : Fin 2,
        (finished label source).sourceValue ![x,y] =
          let coords := (guoWilliamsThreeFinisherFamily F M label) *ᵥ
            guoWilliamsBoundaryCoordinates source
          guoWilliamsDiagonal (coords 0) (coords 1) x y)
    (starter : Program (List Unit)
      (F2M1RightCodeAt P a b)
      (listBitEncoding unitBitEncoding) (f2m1RightBitsAt P a b))
    (boundary : ℕ → PaletteFormalBoundary (guoWilliamsF2Palette a b)
      (fun _ : Fin 2 => false))
    (starterCode : ∀ i, starter.run (List.replicate i ()) =
      PaletteLabelledOpenBoundary.ofBoundary (boundary i))
    (starterCircleFree : ∀ i, (boundary i).gadget.shape.circles = 0)
    (left : List (Statement.Signature P.K 2)) (u v : P.K)
    (A B : Matrix (Fin 2) (Fin 2) P.K)
    (symmetricA : A.IsSymm) (symmetricB : B.IsSymm) (starterUnit : IsUnit A)
    (transitionUnit : IsUnit (A * B))
    (nonScalar : ∀ k : ℕ, 0 < k → ∀ c : P.K,
      (A * B) ^ k ≠ c • (1 : Matrix (Fin 2) (Fin 2) P.K))
    (starterTable : ∀ i x y, (boundary i).sourceValue ![x,y] =
      ((A * B) ^ i * A) x y)
    (normalDet : (guoWilliamsFinisherNormalMatrix
      (guoWilliamsThreeFinisherFamily F M)).det ≠ 0) :
    let target := (guoWilliamsGeneratorPresentation P a b).extend left []
    let source := guoWilliamsMarkedDiagonalPresentation target u v
    StructuredFiniteQuery (planeInputBitEncoding source) (planeInputBitEncoding target)
      (valueBitEncoding target) (valueBitEncoding target)
      (planarHolantTarget source) (planarHolantTarget target) := by
  let target := (guoWilliamsGeneratorPresentation P a b).extend left []
  let source := guoWilliamsMarkedDiagonalPresentation target u v
  let widen := PaletteLabelledOpenBoundary.extendProgram
    (guoWilliamsF2Palette a b) (fun _ : Fin 2 => true) left []
  let finiteFinisher := widen.comp finisher
  let query := guoWilliamsMarkedDiagonalPhysicalQueryProgram target u v
    starter finiteFinisher
  refine guoWilliamsMarkedDiagonalFiniteQuery target u v A B
    (guoWilliamsThreeFinisherFamily F M)
    symmetricA symmetricB starterUnit transitionUnit nonScalar normalDet query ?_
  intro input label i
  dsimp only
  let right := boundary i.val
  let finish := finished label right
  let widened := finish.extend left []
  have literal : finiteFinisher.run (label.val,
      starter.run (List.replicate i.val ())) =
      PaletteLabelledOpenBoundary.ofBoundary widened := by
    change widen.run (finisher.run
      (label.val, starter.run (List.replicate i.val ()))) = _
    rw [starterCode i.val, finisherExact label right,
      PaletteLabelledOpenBoundary.extendProgram_ofBoundary]
  have circle_free : widened.gadget.shape.circles = 0 :=
    finisherCircles label right (starterCircleFree i.val)
  have symmetricRight (x y : Fin 2) :
      right.sourceValue ![x,y] = right.sourceValue ![y,x] :=
    (starterTable i.val x y).trans
      (((guoWilliams_recursiveStarter_isSymm A B symmetricA symmetricB i.val).apply y x).trans
        (starterTable i.val y x).symm)
  have coordinates : guoWilliamsBoundaryCoordinates right =
      guoWilliamsRecursiveStarterCoordinates A B i.val := by
    change ![right.sourceValue ![0,0], right.sourceValue ![0,1],
      right.sourceValue ![1,1]] = _
    simp only [right, starterTable, guoWilliamsRecursiveStarterCoordinates]
  let column := (guoWilliamsThreeFinisherFamily F M label) *ᵥ
    guoWilliamsRecursiveStarterCoordinates A B i.val
  refine guoWilliamsMarkedDiagonalPhysicalQueryProgram_value
    target u v starter finiteFinisher input label i widened literal circle_free
    (column 0) (column 1) ?_
  intro x y
  change finish.sourceValue ![x,y] =
    guoWilliamsDiagonal (column 0) (column 1) x y
  have value := finisherValue label right symmetricRight x y
  dsimp only at value
  rw [coordinates] at value
  exact value

/-- Degree-four F₂/M₁ three-choice actual finite query. -/
def guoWilliamsF2M1FourActualInterpolation
    (P : Presentation 2) (a b : P.K)
    (starter : Program (List Unit) (F2M1RightCodeAt P a b)
      (listBitEncoding unitBitEncoding) (f2m1RightBitsAt P a b))
    (boundary : ℕ → PaletteFormalBoundary (guoWilliamsF2Palette a b)
      (fun _ : Fin 2 => false))
    (starterCode : ∀ i, starter.run (List.replicate i ()) =
      PaletteLabelledOpenBoundary.ofBoundary (boundary i))
    (starterCircleFree : ∀ i, (boundary i).gadget.shape.circles = 0)
    (left : List (Statement.Signature P.K 2)) (u v : P.K)
    (A B : Matrix (Fin 2) (Fin 2) P.K)
    (symmetricA : A.IsSymm) (symmetricB : B.IsSymm) (starterUnit : IsUnit A)
    (transitionUnit : IsUnit (A * B))
    (nonScalar : ∀ k : ℕ, 0 < k → ∀ c : P.K,
      (A * B) ^ k ≠ c • (1 : Matrix (Fin 2) (Fin 2) P.K))
    (starterTable : ∀ i x y, (boundary i).sourceValue ![x,y] =
      ((A * B) ^ i * A) x y)
    (normalDet : (guoWilliamsFinisherNormalMatrix
      (guoWilliamsThreeFinisherFamily (guoWilliamsF2 4 a b)
        (guoWilliamsM1 4 a b))).det ≠ 0) :
    let target := (guoWilliamsGeneratorPresentation P a b).extend left []
    let source := guoWilliamsMarkedDiagonalPresentation target u v
    StructuredFiniteQuery (planeInputBitEncoding source) (planeInputBitEncoding target)
      (valueBitEncoding target) (valueBitEncoding target)
      (planarHolantTarget source) (planarHolantTarget target) :=
  guoWilliamsThreeChoiceActualInterpolation P a b
    (guoWilliamsF2 4 a b) (guoWilliamsM1 4 a b)
    (guoWilliamsF2M1FourFinishedBoundary a b)
    (guoWilliamsF2M1FourFinisherProgram a b)
    (guoWilliamsF2M1FourFinisherProgram_exact a b)
    (guoWilliamsF2M1FourFinishedBoundary_circles a b)
    (guoWilliamsF2M1FourFinishedBoundary_value a b)
    starter boundary starterCode starterCircleFree left u v A B
    symmetricA symmetricB starterUnit transitionUnit nonScalar starterTable normalDet

/-- A three-choice query inherits the host's left labels and the
labels certified on the chosen starter and its finisher. -/
theorem guoWilliamsThreeChoiceActualInterpolation_leftLabels
    (P : Presentation 2) (a b : P.K)
    (F : Matrix (Fin 2) (Fin 3) P.K) (M : Matrix (Fin 3) (Fin 3) P.K)
    (finished : Fin 3 →
      PaletteFormalBoundary (guoWilliamsF2Palette a b) (fun _ : Fin 2 => false) →
      PaletteFormalBoundary (guoWilliamsF2Palette a b) (fun _ : Fin 2 => true))
    (finisher : Program (ℕ × F2M1RightCodeAt P a b) (F2M1LeftCodeAt P a b)
      (prodBitEncoding natBitEncoding (f2m1RightBitsAt P a b)) (f2m1LeftBitsAt P a b))
    (finisherExact : ∀ label source,
      finisher.run (label.val, PaletteLabelledOpenBoundary.ofBoundary source) =
        PaletteLabelledOpenBoundary.ofBoundary (finished label source))
    (finisherCircles : ∀ label source, source.gadget.shape.circles = 0 →
      (finished label source).gadget.shape.circles = 0)
    (finisherValue : ∀ label source,
      (∀ x y : Fin 2, source.sourceValue ![x,y] = source.sourceValue ![y,x]) →
      ∀ x y : Fin 2, (finished label source).sourceValue ![x,y] =
        let coords := (guoWilliamsThreeFinisherFamily F M label) *ᵥ guoWilliamsBoundaryCoordinates source
        guoWilliamsDiagonal (coords 0) (coords 1) x y)
    (starter : Program (List Unit) (F2M1RightCodeAt P a b)
      (listBitEncoding unitBitEncoding) (f2m1RightBitsAt P a b))
    (boundary : ℕ → PaletteFormalBoundary (guoWilliamsF2Palette a b) (fun _ : Fin 2 => false))
    (starterCode : ∀ i, starter.run (List.replicate i ()) = PaletteLabelledOpenBoundary.ofBoundary (boundary i))
    (starterCircleFree : ∀ i, (boundary i).gadget.shape.circles = 0)
    (left : List (Statement.Signature P.K 2)) (u v : P.K)
    (A B : Matrix (Fin 2) (Fin 2) P.K)
    (symmetricA : A.IsSymm) (symmetricB : B.IsSymm) (starterUnit : IsUnit A)
    (transitionUnit : IsUnit (A * B))
    (nonScalar : ∀ k : ℕ, 0 < k → ∀ c : P.K, (A * B) ^ k ≠ c • (1 : Matrix (Fin 2) (Fin 2) P.K))
    (starterTable : ∀ i x y, (boundary i).sourceValue ![x,y] = ((A * B) ^ i * A) x y)
    (normalDet : (guoWilliamsFinisherNormalMatrix (guoWilliamsThreeFinisherFamily F M)).det ≠ 0)
    (accept : ℕ → Prop)
    (finisherLabels : ∀ label source,
      source.UsesLabels (fun name => name.1 = false → accept name.2) →
      (finished label source).UsesLabels (fun name => name.1 = false → accept name.2))
    (starterLabels : ∀ i, (boundary i).UsesLabels (fun name => name.1 = false → accept name.2))
    {input : PlaneInput (guoWilliamsMarkedDiagonalPresentation
      ((guoWilliamsGeneratorPresentation P a b).extend left []) u v)}
    (host : ∀ row ∈ input.val.left, accept row.label)
    {output : PlaneInput ((guoWilliamsGeneratorPresentation P a b).extend left [])}
    (member : output ∈ (guoWilliamsThreeChoiceActualInterpolation P a b F M finished
      finisher finisherExact finisherCircles finisherValue starter boundary starterCode starterCircleFree
      left u v A B symmetricA symmetricB starterUnit transitionUnit nonScalar starterTable normalDet).queries input) :
    ∀ row ∈ output.val.left, accept row.label := by
  let target := (guoWilliamsGeneratorPresentation P a b).extend left []
  let widen := PaletteLabelledOpenBoundary.extendProgram
    (guoWilliamsF2Palette a b) (fun _ : Fin 2 => true) left []
  let finiteFinisher := widen.comp finisher
  let entry := guoWilliamsMarkedDiagonalPhysicalQueryProgram target u v starter finiteFinisher
  unfold guoWilliamsThreeChoiceActualInterpolation at member
  dsimp only at member
  obtain ⟨tag, i, printed⟩ := guoWilliamsMarkedDiagonalFiniteQuery_mem_origin target u v A B
    (guoWilliamsThreeFinisherFamily F M) symmetricA symmetricB starterUnit transitionUnit nonScalar
    normalDet entry _ input output member
  rw [printed]
  apply guoWilliamsMarkedDiagonalPhysicalQueryProgram_leftLabels target u v starter finiteFinisher
    input tag i accept host
  change PaletteCodeUsesLabels _ (widen.run (finisher.run
    (tag.val, starter.run (List.replicate i.val ())))).val
  rw [starterCode i.val, finisherExact tag (boundary i.val), PaletteLabelledOpenBoundary.extendProgram_ofBoundary]
  exact PaletteFormalBoundary.usesLabels_extend
    (finisherLabels tag (boundary i.val) (starterLabels i.val)) left []

/-- In the degree-four zero-product case the physical F₂/M₁ finisher
has the required nonsingular three-choice normalization. -/
def guoWilliamsF2M1FourZeroProductActualInterpolation
    (P : Presentation 2) (a b : P.K)
    (hX : a * b = 0) (hY : a ^ 4 + b ^ 4 ≠ 0)
    (starter : Program (List Unit) (F2M1RightCodeAt P a b)
      (listBitEncoding unitBitEncoding) (f2m1RightBitsAt P a b))
    (boundary : ℕ → PaletteFormalBoundary (guoWilliamsF2Palette a b)
      (fun _ : Fin 2 => false))
    (starterCode : ∀ i, starter.run (List.replicate i ()) =
      PaletteLabelledOpenBoundary.ofBoundary (boundary i))
    (starterCircleFree : ∀ i, (boundary i).gadget.shape.circles = 0)
    (left : List (Statement.Signature P.K 2)) (u v : P.K)
    (A B : Matrix (Fin 2) (Fin 2) P.K)
    (symmetricA : A.IsSymm) (symmetricB : B.IsSymm) (starterUnit : IsUnit A)
    (transitionUnit : IsUnit (A * B))
    (nonScalar : ∀ k : ℕ, 0 < k → ∀ c : P.K,
      (A * B) ^ k ≠ c • (1 : Matrix (Fin 2) (Fin 2) P.K))
    (starterTable : ∀ i x y, (boundary i).sourceValue ![x,y] =
      ((A * B) ^ i * A) x y) :
    let target := (guoWilliamsGeneratorPresentation P a b).extend left []
    let source := guoWilliamsMarkedDiagonalPresentation target u v
    StructuredFiniteQuery (planeInputBitEncoding source) (planeInputBitEncoding target)
      (valueBitEncoding target) (valueBitEncoding target)
      (planarHolantTarget source) (planarHolantTarget target) := by
  letI : CharZero P.K := Algebra.charZero_of_charZero ℚ P.K
  exact guoWilliamsF2M1FourActualInterpolation P a b starter boundary starterCode
    starterCircleFree left u v A B symmetricA symmetricB starterUnit transitionUnit
    nonScalar starterTable (guoWilliamsF2M1_degreeFour_det_ne_zero a b hX hY)


end
end SymPlGH.Bridge
