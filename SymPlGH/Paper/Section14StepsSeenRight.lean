module

public import SymPlGH.Paper.Section14StepsNumbers

/-!
# A decomposition seen from the right (Lemma 14.31), for a wire with a carried decomposition

The setting is that of Lemma 13.18 for the code `s` of a family `F` with `n + 2` labels. Let `θ` be a
decomposition of a wire `Y` by the label wire, with the projections `Π_a = θ(e_a ⊗ ·)`, and let
`θ' : Y ⊗ L → Y` commute with the passages of the label wire, with projections `Π'_a = θ'(· ⊗ e_a)` of
sum `1`, such that `θ = θ' ∘ P_{LY}` (for a displacement wire this is (14.fromright)). Put
`Θ'_i (X ⊗ η) = ∑_a Π'_a X ⊗ γ_i(e_a) η` on `Y ⊗ N`.

* `seenRight_carried` (**Lemma 14.31**, (14.seenright)): `P_{NY} Θ_i = Θ'_i P_{NY}`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.StepsSeenRight

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure
open SymPlGH.Paper.NumberedWires SymPlGH.Paper.StepsNumbering SymPlGH.Paper.StepsNumbers
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {σ : Type} [Fintype σ] [DecidableEq σ] (F : CodeFamily σ) (s : σ) (n : ℕ)

local notation "H" => (Fin (n + 2) → F.X s)
local notation "O" => F.regularProjection s n
local notation "m" => F.regularMul s n

variable {Y : Type} [Fintype Y] [DecidableEq Y]

/-- `Θ'_i (X ⊗ η) = ∑_a Π'_a X ⊗ γ_i(e_a) η` on `Y ⊗ N`, for projections `Π'_a` of `Y`. -/
def thetaRight (Q' : F.X s → Matrix Y Y ℂ) (i : Fin (n + 2)) : Matrix (Y × H) (Y × H) ℂ :=
  ∑ a, Q' a ⊗ₖ leftMulM m (gam F s n i a)

/-- **Lemma 14.31 (seen from the right), (14.seenright)**: for a decomposition `θ = θ' ∘ P_{LY}` of
`Y`, the passage of `N` through `Y` carries the numbered part at the number `i` to the decomposition
by the projections `Π'_a` with the elements `γ_i(e_a)`: `P_{NY} Θ_i = Θ'_i P_{NY}`. -/
theorem seenRight_carried (full : Fintype.card (F.X s) = n + 2) (P : F.Carrier Y)
    (D : Decomposition F s P) (θ' : Matrix Y (Y × F.X s) ℂ)
    (passes' : ∀ a b, passageBlock (P.pass s) a b * θ' =
      θ' * passageBlock (successiveCarrierPassage (P.pass s) (F.cross s s)) a b)
    (herm' : ∀ a, (Matrix.of fun y y' => θ' y (y', a)).IsHermitian)
    (idem' : ∀ a, (Matrix.of fun y y' => θ' y (y', a)) * (Matrix.of fun y y' => θ' y (y', a)) =
      Matrix.of fun y y' => θ' y (y', a))
    (sum' : ∑ a, (Matrix.of fun y y' => θ' y (y', a)) = 1)
    (hθ : D.θ = θ' * P.pass s) (i : Fin (n + 2)) :
    numPass F s n (P.pass s) * Theta F s n D i =
      thetaRight F s n (fun a => Matrix.of fun y y' => θ' y (y', a)) i * numPass F s n (P.pass s) := by
  have hc := (criterion F s n full P D θ' passes' herm' idem' sum' hθ).2 i
  have hc' : numPass F s n (P.pass s) * Theta F s n D i * (numPass F s n (P.pass s))ᴴ =
      ∑ a, (Matrix.of fun y y' => θ' y (y', a)) ⊗ₖ (leftMulM m (gam F s n i a) * O) := hc
  have hR : Theta F s n D i * (O ⊗ₖ (1 : Matrix Y Y ℂ)) = Theta F s n D i :=
    ((theta_numberedParts F s n full P D).1 i).1.2
  have hcc : (numPass F s n (P.pass s))ᴴ * numPass F s n (P.pass s) = O ⊗ₖ (1 : Matrix Y Y ℂ) :=
    (AdjoiningNumbering.numbering_passage F s n P).2.1
  have hP : ((1 : Matrix Y Y ℂ) ⊗ₖ O) * numPass F s n (P.pass s) = numPass F s n (P.pass s) := by
    unfold numPass projectedMatrixPassage
    rw [← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, F.regularProjection_idem s n]
  calc numPass F s n (P.pass s) * Theta F s n D i
      = numPass F s n (P.pass s) * Theta F s n D i * (numPass F s n (P.pass s))ᴴ *
          numPass F s n (P.pass s) := by
        rw [Matrix.mul_assoc _ (numPass F s n (P.pass s))ᴴ, hcc, Matrix.mul_assoc, hR]
    _ = (∑ a, (Matrix.of fun y y' => θ' y (y', a)) ⊗ₖ leftMulM m (gam F s n i a) :
          Matrix (Y × H) (Y × H) ℂ) *
          (((1 : Matrix Y Y ℂ) ⊗ₖ O) * numPass F s n (P.pass s)) := by
        rw [hc', ← Matrix.mul_assoc]
        congr 1
        rw [Matrix.sum_mul]
        exact Finset.sum_congr rfl fun a _ => by rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
    _ = _ := by rw [hP]; rfl

end SymPlGH.Paper.StepsSeenRight
