module

public import SymPlGH.Problem.Directed.DirectedSignedMomentValue
public import SymPlGH.Problem.Directed.DirectedMomentClassSupport
public import SymPlGH.Problem.Source.SourceTypedEntryProducts

/-!
# Exact nonnegative readout of a directed signed moment

The phases left at the two terminals have squared norm one. Taking
the product of the two orientations and its conjugate therefore
exposes the weighted-cube return polynomial with its twin-size
coefficient.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarHom.Boolean (Cube)
open SymPlGH.TypedIncidence
open scoped BigOperators Classical

variable {d l r : ℕ} {A Y K : Type} [Fintype A] [Fintype Y] [Field K]

/-- The exact field value of the squared direction product realizes the
sampled nonnegative moment return in the chosen complex embedding. -/
theorem directedMomentReturnSample_realizes
    (left : Fin l ≃ Cube d × A) (weights : Fin d → ℕ)
    (a : Fin l → K) (g : Cube d → K)
    (aLive : ∀ i, a i ≠ 0) (gLive : ∀ x, g x ≠ 0)
    (Ψ H : Cube d → Cube d → K)
    (dephased : ∀ x y, Ψ x y / Ψ y y = g x / g y * H x y)
    (conj : K →+* K) (embed : K →+* ℂ)
    (conjugates : ∀ k, embed (conj k) = star (embed k))
    (unitPhase : ∀ i, Complex.normSq (embed (a i * g (left i).1)) = 1)
    (m n : ℕ) (t : K) (i j : Fin l) :
    let a' := fun i => a i * g (left i).1
    let kernel := fun x y => t ^ cubeWeightDistance weights x y
    let F := fun m => directedTwinCrossTable (r := r) (Y := Y) (fun i => (left i).1) a Ψ kernel m
    let path := restrictedPoweredPathTable (F m) (F n) (crossDomains l r 0) 1 1
    let E := fun x => embed (signedTwinMoment left a' ((n : ℤ) - m) x)
    let HC := fun x y => embed (H x y)
    embed (entryNormSquare conj (directedSymmetrizedTable path) (Fin.castAdd r i) (Fin.castAdd r j)) =
      (directedMomentReturnSample (fun i => (left i).1) weights HC E m n
        (embed t) ((Fintype.card Y : ℝ)^8) i j : ℂ) := by
  let a' := fun i => a i * g (left i).1
  let kernel := fun x y => t ^ cubeWeightDistance weights x y
  let F := fun m => directedTwinCrossTable (r := r) (Y := Y) (fun i => (left i).1) a Ψ kernel m
  let path := restrictedPoweredPathTable (F m) (F n) (crossDomains l r 0) 1 1
  let E := fun x => embed (signedTwinMoment left a' ((n : ℤ) - m) x)
  let HC := fun x y => embed (H x y)
  let p (x y : Fin l) := (directedMomentPolynomial weights HC E m n (left x).1 (left y).1).eval (embed t)
  have value (x y : Fin l) :
      embed (path (Fin.castAdd r x) (Fin.castAdd r y)) =
        (Fintype.card Y : ℂ)^2 * (embed (a' x)) ^ m * ((embed (a' y)) ^ n)⁻¹ * p x y := by
    change embed (restrictedPoweredPathTable (F m) (F n) (crossDomains l r 0) 1 1
      (Fin.castAdd r x) (Fin.castAdd r y)) = _
    unfold F
    rw [directedTwinCrossPath_signedMoment (Y := Y) left a g aLive gLive Ψ kernel H dephased m n x y]
    unfold p
    rw [directedMomentPolynomial_eval]
    simp only [a', E, HC, kernel, map_mul, map_pow, map_inv₀, map_natCast, map_sum]
  let product := directedSymmetrizedTable path (Fin.castAdd r i) (Fin.castAdd r j)
  change embed (product * conj product) =
    (directedMomentReturnSample (fun i => (left i).1) weights HC E m n
      (embed t) ((Fintype.card Y : ℝ)^8) i j : ℂ)
  rw [map_mul, conjugates, Complex.star_def, Complex.mul_conj]
  apply congrArg Complex.ofReal
  unfold directedMomentReturnSample
  change Complex.normSq (embed (path (Fin.castAdd r i) (Fin.castAdd r j) *
      path (Fin.castAdd r j) (Fin.castAdd r i))) =
    (Fintype.card Y : ℝ)^8 * Complex.normSq (p i j * p j i)
  rw [map_mul, value, value]
  have norm (i : Fin l) : Complex.normSq (embed (a' i)) = 1 := unitPhase i
  simp only [Complex.normSq_mul, Complex.normSq_inv, Complex.normSq_natCast,
    map_pow Complex.normSq, norm, one_pow, inv_one, mul_one]
  ring

end SymPlGH.TwoSorted
