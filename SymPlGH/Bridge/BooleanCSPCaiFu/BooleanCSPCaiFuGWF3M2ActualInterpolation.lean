module

public import SymPlGH.Bridge.BooleanCSPCaiFuGW.BooleanCSPCaiFuGWMarkedDiagonalActualQuery
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuGWF3M2FinishedBoundary

/-!
# Actual F₃M₂^j diagonal interpolation at equality degree four

The three ordered finishers use the original binary generator and the
degree-four copy row. Any fixed list of other left signatures can
remain in the target while a single diagonal recognizer is removed.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Reduction.Exact
open scoped Matrix

noncomputable section

/-- Keep the given exact field and name the degree-four copy palette
with one right generator `[a,1,b]`. -/
def guoWilliamsGeneratorPresentation (P : Presentation 2) (a b : P.K) : Presentation 2 :=
  { P with palette := guoWilliamsF2Palette a b }

variable (P : Presentation 2) (a b : P.K)

abbrev BooleanCSPCaiFuGWF3M2ActualInterpolation.rightBits :=
  paletteLabelledOpenBoundaryEncoding (guoWilliamsF2Palette a b) (fun _ : Fin 2 => false)
open BooleanCSPCaiFuGWF3M2ActualInterpolation

variable
  (starter : Program (List Unit)
    (PaletteLabelledOpenBoundary (guoWilliamsF2Palette a b) (fun _ : Fin 2 => false))
    (listBitEncoding unitBitEncoding) (rightBits P a b))
  (boundary : ℕ → PaletteFormalBoundary (guoWilliamsF2Palette a b) (fun _ : Fin 2 => false))
  (starterCode : ∀ i, starter.run (List.replicate i ()) = PaletteLabelledOpenBoundary.ofBoundary (boundary i))
  (starterCircleFree : ∀ i, (boundary i).gadget.shape.circles = 0)

abbrev finisherMatrices :=
  guoWilliamsThreeFinisherFamily guoWilliamsF3DegreeFour (guoWilliamsM2 4 a b)

/-- The paid, actual simultaneous diagonal elimination for F₃M₂^j.
The only starter inputs are its paid code, circle law, and ordered
matrix powers; the polynomial recovery works over the original field. -/
def guoWilliamsF3M2ActualInterpolation
    (left : List (Statement.Signature P.K 2)) (u v : P.K)
    (A B : Matrix (Fin 2) (Fin 2) P.K)
    (symmetricA : A.IsSymm) (symmetricB : B.IsSymm) (starterUnit : IsUnit A)
    (transitionUnit : IsUnit (A * B))
    (nonScalar : ∀ k : ℕ, 0 < k → ∀ c : P.K, (A * B) ^ k ≠ c • (1 : Matrix (Fin 2) (Fin 2) P.K))
    (starterTable : ∀ i x y, (boundary i).sourceValue ![x,y] = ((A * B) ^ i * A) x y)
    (normalDet : (guoWilliamsFinisherNormalMatrix (finisherMatrices P a b)).det ≠ 0) :
    let target := (guoWilliamsGeneratorPresentation P a b).extend left []
    let source := guoWilliamsMarkedDiagonalPresentation target u v
    StructuredFiniteQuery (planeInputBitEncoding source) (planeInputBitEncoding target)
      (valueBitEncoding target) (valueBitEncoding target)
      (planarHolantTarget source) (planarHolantTarget target) := by
  let target := (guoWilliamsGeneratorPresentation P a b).extend left []
  let source := guoWilliamsMarkedDiagonalPresentation target u v
  let widen := PaletteLabelledOpenBoundary.extendProgram
    (guoWilliamsF2Palette a b) (fun _ : Fin 2 => true) left []
  let finiteFinisher := widen.comp (guoWilliamsF3M2FinisherProgram a b)
  let query := guoWilliamsMarkedDiagonalPhysicalQueryProgram target u v starter finiteFinisher
  refine guoWilliamsMarkedDiagonalFiniteQuery target u v A B (finisherMatrices P a b)
    symmetricA symmetricB starterUnit transitionUnit nonScalar normalDet query ?_
  intro input label i
  dsimp only
  let right := boundary i.val
  let finish := guoWilliamsF3M2FinishedBoundary a b label right
  let widened := finish.extend left []
  have literal : finiteFinisher.run (label.val, starter.run (List.replicate i.val ())) =
      PaletteLabelledOpenBoundary.ofBoundary widened := by
    change widen.run ((guoWilliamsF3M2FinisherProgram a b).run
      (label.val, starter.run (List.replicate i.val ()))) = _
    rw [starterCode i.val, guoWilliamsF3M2FinisherProgram_exact,
      PaletteLabelledOpenBoundary.extendProgram_ofBoundary]
  have circle_free : widened.gadget.shape.circles = 0 :=
    guoWilliamsF3M2FinishedBoundary_circles a b label right (starterCircleFree i.val)
  have symmetricRight (x y : Fin 2) : right.sourceValue ![x,y] = right.sourceValue ![y,x] :=
    (starterTable i.val x y).trans (((guoWilliams_recursiveStarter_isSymm A B
      symmetricA symmetricB i.val).apply y x).trans (starterTable i.val y x).symm)
  have coordinates : guoWilliamsBoundaryCoordinates right =
      guoWilliamsRecursiveStarterCoordinates A B i.val := by
    change ![right.sourceValue ![0,0], right.sourceValue ![0,1], right.sourceValue ![1,1]] = _
    simp only [right, starterTable, guoWilliamsRecursiveStarterCoordinates]
  let column := finisherMatrices P a b label *ᵥ guoWilliamsRecursiveStarterCoordinates A B i.val
  refine guoWilliamsMarkedDiagonalPhysicalQueryProgram_value target u v starter finiteFinisher
    input label i widened literal circle_free (column 0) (column 1) ?_
  intro x y
  change finish.sourceValue ![x,y] = guoWilliamsDiagonal (column 0) (column 1) x y
  have value := guoWilliamsF3M2FinishedBoundary_value a b label right symmetricRight x y
  dsimp only at value
  rw [coordinates] at value
  exact value

/-- The exact finite query preserves any host left-label restriction
that admits EQ₄ and holds for every starter. -/
theorem guoWilliamsF3M2ActualInterpolation_leftLabels
    (left : List (Statement.Signature P.K 2)) (u v : P.K)
    (A B : Matrix (Fin 2) (Fin 2) P.K)
    (symmetricA : A.IsSymm) (symmetricB : B.IsSymm) (starterUnit : IsUnit A)
    (transitionUnit : IsUnit (A * B))
    (nonScalar : ∀ k : ℕ, 0 < k → ∀ c : P.K, (A * B) ^ k ≠ c • (1 : Matrix (Fin 2) (Fin 2) P.K))
    (starterTable : ∀ i x y, (boundary i).sourceValue ![x,y] = ((A * B) ^ i * A) x y)
    (normalDet : (guoWilliamsFinisherNormalMatrix (finisherMatrices P a b)).det ≠ 0)
    (accept : ℕ → Prop) (eqFour : accept 4)
    (starterLabels : ∀ i, (boundary i).UsesLabels (fun label => label.1 = false → accept label.2))
    {input : PlaneInput (guoWilliamsMarkedDiagonalPresentation
      ((guoWilliamsGeneratorPresentation P a b).extend left []) u v)}
    (host : ∀ row ∈ input.val.left, accept row.label)
    {output : PlaneInput ((guoWilliamsGeneratorPresentation P a b).extend left [])}
    (member : output ∈ (guoWilliamsF3M2ActualInterpolation P a b
      starter boundary starterCode starterCircleFree left u v A B symmetricA symmetricB starterUnit
      transitionUnit nonScalar starterTable normalDet).queries input) :
    ∀ row ∈ output.val.left, accept row.label := by
  let target := (guoWilliamsGeneratorPresentation P a b).extend left []
  let widen := PaletteLabelledOpenBoundary.extendProgram
    (guoWilliamsF2Palette a b) (fun _ : Fin 2 => true) left []
  let finiteFinisher := widen.comp (guoWilliamsF3M2FinisherProgram a b)
  let entry := guoWilliamsMarkedDiagonalPhysicalQueryProgram target u v starter finiteFinisher
  unfold guoWilliamsF3M2ActualInterpolation at member
  dsimp only at member
  obtain ⟨tag, i, printed⟩ := guoWilliamsMarkedDiagonalFiniteQuery_mem_origin target u v A B
    (finisherMatrices P a b) symmetricA symmetricB starterUnit transitionUnit nonScalar normalDet
    entry _ input output member
  rw [printed]
  apply guoWilliamsMarkedDiagonalPhysicalQueryProgram_leftLabels target u v starter finiteFinisher
    input tag i accept host
  change PaletteCodeUsesLabels _ (widen.run ((guoWilliamsF3M2FinisherProgram a b).run
    (tag.val, starter.run (List.replicate i.val ())))).val
  rw [starterCode i.val, guoWilliamsF3M2FinisherProgram_exact,
    PaletteLabelledOpenBoundary.extendProgram_ofBoundary]
  have labels := guoWilliamsF3M2FinishedBoundary_usesLabels a b tag (boundary i.val)
    (fun _ => eqFour) (by simp) (starterLabels i.val)
  exact PaletteFormalBoundary.usesLabels_extend labels left []

end

end SymPlGH.Bridge
