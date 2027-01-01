module

public import SymPlGH.Evaluation.Symmetric.SectorOpenedPoints
public import SymPlGH.Evaluation.Symmetric.CodeOpening

/-!
# The opened points of the code in the first opening are orthonormal and complete

See Theorems 13.16 and 17.5 and Lemma
17.6. In the first opening the opened point `p_a : 1 → K` of the code is
the sector state of the point `a` of the fibre of the code, and its adjoint is the sector costate of the
conjugate point (`openedAdjoint_sectorState`). The pairing of a conjugate point with a point is the
Kronecker delta (`CodeOpeningData.point_cap`) and the fibre cup of the code expands in the points and
their conjugates (`CodeOpeningData.code_cup`, from the zigzag of the fibre pairing), so the opened points
are the complete orthonormal opened points of the code sector at its points (`sectorPointsOfCup`): the
opened points of the code in the first opening (`CodeOpeningData.openedCodePoints`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Symmetric

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces SymPlGH.CompactOpening SymPlGH.ComplexDagger
open scoped TensorProduct

namespace CodeOpeningData

variable {F₁ : Alphabet Unit} {Φ : TypedFamily F₁} {Kin : Structural.CodeOpeningInput Φ.passage}
  (K : CodeOpeningData Φ Kin)

/-- **The fibre cup of the code expands in the points and their conjugates.** -/
theorem code_cup :
    transportedCup (I := K.fib) (η_ K.code (K.codeᘁ)) (1 : ℂ) =
      ∑ a, K.point a ⊗ₜ[ℂ] K.daggerFibre.vectors.conjugate K.code (K.point a) := by
  let _ : ExactPairing (K.fib.obj K.code) (K.fib.obj (K.codeᘁ)) :=
    transportedExactPairing (I := K.fib) K.code (K.codeᘁ)
  refine cup_eq_sum_of_eval (V := K.fib.obj K.code) (W := K.fib.obj (K.codeᘁ)) K.point
    (fun a => K.daggerFibre.vectors.conjugate K.code (K.point a)) fun i j => ?_
  change fibreCap (F := K.fib) (ε_ K.code (K.codeᘁ)) (K.daggerFibre.vectors.conjugate K.code (K.point i))
    (K.point j) = _
  exact K.point_cap i j

attribute [local instance] openedMonoidal monoidal_opened_preadditive monoidal_opened_linear

/-- The code as an object of the first opening. -/
abbrev codeOpened : K.Opened₁ := (centralImage K.J).obj K.code

/-- **The opened points of the code in the first opening** (Theorem 13.16): orthonormal and complete, the opened
points of the code sector at its points. -/
def openedCodePoints : OpenedPoints K.openedDagger K.codeOpened (Fintype.card K.Point) :=
  have cap (i j : Fin (Fintype.card K.Point)) : fibreCap (F := K.fib) (ε_ K.code (K.codeᘁ))
      (K.daggerFibre.vectors.conjugate K.code (K.point ((Fintype.equivFin K.Point).symm i)))
      (K.point ((Fintype.equivFin K.Point).symm j)) = if i = j then 1 else 0 := by
    rw [K.point_cap]
    by_cases h : i = j
    · subst h
      simp
    · have h' : (Fintype.equivFin K.Point).symm i ≠ (Fintype.equivFin K.Point).symm j :=
        fun e => h ((Fintype.equivFin K.Point).symm.injective e)
      simp only [h', h, ↓reduceIte]
  have cup : transportedCup (I := K.fib) (η_ K.code (K.codeᘁ)) (1 : ℂ) =
      ∑ i, K.point ((Fintype.equivFin K.Point).symm i) ⊗ₜ[ℂ]
        K.daggerFibre.vectors.conjugate K.code (K.point ((Fintype.equivFin K.Point).symm i)) := by
    rw [K.code_cup]
    exact (Equiv.sum_comp (Fintype.equivFin K.Point).symm
      (fun a => K.point a ⊗ₜ[ℂ] K.daggerFibre.vectors.conjugate K.code (K.point a))).symm
  sectorPointsOfCup K.daggerFibre K.passage_unitary K.code (fun i => K.point ((Fintype.equivFin K.Point).symm i))
    cap cup

end CodeOpeningData

end SymPlGH.Evaluation.Symmetric
