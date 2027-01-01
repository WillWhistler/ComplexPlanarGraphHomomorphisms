module

public import SymPlGH.Problem.Directed.DirectedMomentReturnValue

/-!
# The moment path as a real vertex weight

On the diagonal, the product of the two directions has the square of
the original moment value. Its exact nonnegative readout determines
the squared norm of the moment path itself.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarHom.Boolean (Cube)
open SymPlGH.TypedIncidence
open scoped BigOperators Classical

variable {d l r : ℕ} {A Y K : Type} [Fintype A] [Fintype Y] [Field K]

/-- The embedded squared norm of a diagonal entry of the powered moment path table is `|Y| ^ 4`
    times the squared modulus of the directed moment polynomial evaluated at the sample. -/
theorem directedMomentPathDiagonalNorm_realizes
    (left : Fin l ≃ Cube d × A) (weights : Fin d → ℕ)
    (a : Fin l → K) (g : Cube d → K)
    (aLive : ∀ i, a i ≠ 0) (gLive : ∀ x, g x ≠ 0)
    (Ψ H : Cube d → Cube d → K)
    (dephased : ∀ x y, Ψ x y / Ψ y y = g x / g y * H x y)
    (conj : K →+* K) (embed : K →+* ℂ)
    (conjugates : ∀ k, embed (conj k) = star (embed k))
    (unitPhase : ∀ i, Complex.normSq (embed (a i * g (left i).1)) = 1)
    (m n : ℕ) (t : K) (i : Fin l) :
    let a' := fun i => a i * g (left i).1
    let kernel := fun x y => t ^ cubeWeightDistance weights x y
    let F := fun m => directedTwinCrossTable (r := r) (Y := Y) (fun i => (left i).1) a Ψ kernel m
    let path := restrictedPoweredPathTable (F m) (F n) (crossDomains l r 0) 1 1
    let E := fun x => embed (signedTwinMoment left a' ((n : ℤ) - m) x)
    let HC := fun x y => embed (H x y)
    let p := (directedMomentPolynomial weights HC E m n (left i).1 (left i).1).eval (embed t)
    embed (entryNormSquare conj path (Fin.castAdd r i) (Fin.castAdd r i)) =
      (((Fintype.card Y : ℝ)^4 * Complex.normSq p : ℝ) : ℂ) := by
  let a' := fun i => a i * g (left i).1
  let kernel := fun x y => t ^ cubeWeightDistance weights x y
  let F := fun m => directedTwinCrossTable (r := r) (Y := Y) (fun i => (left i).1) a Ψ kernel m
  let path := restrictedPoweredPathTable (F m) (F n) (crossDomains l r 0) 1 1
  let k := path (Fin.castAdd r i) (Fin.castAdd r i)
  let E := fun x => embed (signedTwinMoment left a' ((n : ℤ) - m) x)
  let HC := fun x y => embed (H x y)
  let p := (directedMomentPolynomial weights HC E m n (left i).1 (left i).1).eval (embed t)
  have bridge := directedMomentReturnSample_realizes (r := r) (Y := Y) left weights a g aLive gLive Ψ H
    dephased conj embed conjugates unitPhase m n t i i
  change embed ((k * k) * conj (k * k)) =
    (((Fintype.card Y : ℝ)^8 * Complex.normSq (p * p) : ℝ) : ℂ) at bridge
  rw [map_mul, conjugates, Complex.star_def, Complex.mul_conj] at bridge
  have squares := Complex.ofReal_injective bridge
  rw [map_mul, Complex.normSq_mul, Complex.normSq_mul] at squares
  change embed (k * conj k) = (((Fintype.card Y : ℝ)^4 * Complex.normSq p : ℝ) : ℂ)
  rw [map_mul, conjugates, Complex.star_def, Complex.mul_conj]
  apply congrArg Complex.ofReal
  have nonnegative : 0 ≤ (Fintype.card Y : ℝ)^4 * Complex.normSq p :=
    mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (Complex.normSq_nonneg _)
  apply (mul_self_inj_of_nonneg (Complex.normSq_nonneg _) nonnegative).mp
  calc
    _ = (Fintype.card Y : ℝ)^8 * (Complex.normSq p * Complex.normSq p) := squares
    _ = _ := by ring

end SymPlGH.TwoSorted
