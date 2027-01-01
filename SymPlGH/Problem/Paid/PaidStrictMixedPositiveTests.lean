module

public import SymPlGH.Problem.Mixed.MixedStrictIsingSeed
public import SymPlGH.Problem.Public.PublicBalancedPointQuery
public import SymPlGH.Problem.Paid.PaidRationalIsingFrame

@[expose] public section

attribute [local simp] Function.swap

/-!
# Positive symmetric tests in the original strict mixed chart

The balanced oracle classifies each positive rational sample.
Hadamard powers of the uniform contraction force its Liu–Meng
coordinates back to the given physical cube.
-/

noncomputable section

namespace SymPlGH.IsingProbes

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.MixedTriangles SymPlGH.TwoSorted
open PlanarHom.Boolean (Cube tensor tensor_pos W)
open PlanarHom.Structures PlanarHom.Complexity PlanarHom.Complexity.MixedCode PlanarHom.FiniteLanguageAliases
open SymPlGH.Reduction.Exact
open scoped Classical Matrix BigOperators

variable {d b t h : ℕ}
variable (host : Presentation h) (F : ExactFieldPresentation) (M : Fin b → CubeMatrix d F.K)
variable (charge : Fin b → ℤ) (sides : Fin t → Fin 3 → Fin b)

local instance (G : ExactFieldPresentation) : CharZero G.K := G.charZero

local notation "Neutral" => (setOf (fun A : CubeMatrix d F.K => ∃ l, charge l = 0 ∧ M l = A))
local notation "Ternary" => Set.range (Code.cycleTable M sides)
local notation "Frame" => mixedFrame Neutral Ternary
local notation "Component" => matrixAllOnesComponent Frame (mixedFrame_ones Neutral Ternary)

private theorem classify_positive_mixedPoint
    (nonhard : ¬ IsTuringHard host)
    (common : ∀ l i, charge (sides l i) = charge (sides l 0))
    (access : StructuredFiniteQuery
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding (BalancedPlaneValid charge))
      publicInputBits.toFinEncoding (numberFieldEncoding F.planarHomBasis).toFinEncoding
      (numberFieldEncoding host.field.planarHomBasis).toFinEncoding
      (fun g : {g // BalancedPlaneValid charge g} => totalEvaluation M Fin.elim0 (fun _ => 1) g.val)
      (value host))
    (A : CubeMatrix d ℚ) (pos : ∀ x y, 0 < A x y) (symm : Aᵀ = A)
    (member : A.map (Rat.castHom F.K) ∈ Component) : NonnegativeClass (A.map (Rat.castHom ℝ)) := by
  let P := rationalFramePresentation A symm
  let embed : P.field.K →ₐ[ℚ] F.K := Algebra.ofId ℚ F.K
  let e := (numberedSite d).symm
  let S := {A | PlacedBinaryValue Neutral Ternary A}
  let C : CubeMatrix d F.K := A.map (Rat.castHom F.K)
  have closed : @IsClosed _ (matrixFrameTopology (Cube d) F.K) Frame :=
    @isClosed_closure _ (matrixFrameTopology (Cube d) F.K) S
  have nonzero (x y : Cube d) : C x y ≠ 0 := by
    change (A x y : F.K) ≠ 0
    exact Rat.cast_ne_zero.mpr (pos x y).ne'
  obtain ⟨paid⟩ := exists_paidMixedCofacialAllOnesPoint F M charge sides common Frame
    (mixedFrame_ones Neutral Ternary) closed (fun _ a _ b => mixedFrame_hadamard _ _ a b)
    C member nonzero (@subset_closure _ (matrixFrameTopology (Cube d) F.K) S) Set.Subset.rfl
  let larger := appendOne M C
  let numbered (l : Fin (b+1)) := (larger l).submatrix e e
  let newCharge := appendOne charge 0
  have exactReads (x y : Fin (Fintype.card (Cube d))) :
      numbered (Fin.last b) x y = embed (P.interaction.table x y) := by
    have old := congrArg (fun Z : CubeMatrix d F.K => Z (e x) (e y)) (appendOne_aux M C)
    refine old.trans ?_
    change (Rat.castHom F.K) (A (e x) (e y)) = embed.toRingHom (A (e x) (e y))
    exact DFunLike.congr_fun (Subsingleton.elim _ _) _
  let query := publicToBalancedLabelStructuredFiniteQuery P F embed numbered newCharge
    (Fin.last b) (appendOne_aux charge 0) exactReads
  have exactValue := funext (totalEvaluation_balancedColourReindex e larger newCharge)
  exact rationalFrameClass_of_publicQuery A symm pos host nonhard
    (access.comp (paid.comp (query.changeSemantics rfl exactValue)))

end SymPlGH.IsingProbes
