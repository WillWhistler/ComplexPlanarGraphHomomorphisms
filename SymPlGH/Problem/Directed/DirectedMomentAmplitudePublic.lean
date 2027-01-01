module

public import SymPlGH.Problem.Directed.DirectedMomentPublicModulus
public import SymPlGH.Problem.Directed.DirectedMomentPublicSupport
public import SymPlGH.Problem.ComplexMomentSampleGrid
public import SymPlGH.Problem.CubeMomentAmplitudeEquations
public import PlanarHom.RectangularRowConvolution

/-!
# Amplitude equations for a paid signed moment

The nonnegative support test makes the diagonal moment polynomials
nonzero. On an exact complex grid avoiding their roots, the positive
baseline forces constancy of squared modulus. Reading ordered
coefficients gives each amplitude equation over the original field.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarHom.Boolean (Cube xor)
open PlanarHom.RectangularWalshConvolution (xorEquiv)
open SymPlGH.GHStatement SymPlGH.TypedIncidence
open PlanarHom.Complexity
open PlanarHom.Complexity.MixedCode
open PlanarHom.PrescribedDomains
open scoped BigOperators Classical

private theorem momentDiagonal_eval_amplitudes {d : ℕ} {K B : Type} [Field K]
    (amplitude : Cube d → B) (power : B → ℕ)
    (weights : Fin d → ℕ)
    (distance : ∀ s v, cubeWeightDistance weights s (xor s v) = power (amplitude v))
    (H : Cube d → Cube d → K) (phase E : Cube d → K)
    (kernel : ∀ x y, H x y = phase (xor x y))
    (embed : K →+* ℂ) (m n : ℕ) (s : Cube d) (z : ℂ) :
    (directedMomentPolynomial weights (fun s t => embed (H s t)) (fun s => embed (E s)) m n s s).eval z =
      ∑ v : Cube d, embed (phase v ^ (m + n) * E (xor s v)) * z ^ ((m + n) * power (amplitude v)) := by
  rw [directedMomentPolynomial_eval]
  symm
  apply Fintype.sum_equiv (xorEquiv s)
  intro v
  change _ = embed (E (xor s v)) *
    ((embed (H s (xor s v)) * z ^ cubeWeightDistance weights s (xor s v)) ^ m *
      (embed (H (xor s v) s) * z ^ cubeWeightDistance weights (xor s v) s) ^ n)
  have first : xor s (xor s v) = v := (xorEquiv s).left_inv v
  have second : xor (xor s v) s = v := by
    have symmetric : xor (xor s v) s = xor s (xor s v) := funext fun i => Bool.xor_comm _ _
    exact symmetric.trans first
  rw [kernel s, kernel (xor s v), first, second, cubeWeightDistance_symm weights s (xor s v), distance]
  simp only [map_mul, map_pow, pow_mul', pow_add, mul_pow]
  ring

variable {d l r : ℕ} {A Y K : Type} [Fintype A] [Nonempty A] [Fintype Y] [Nonempty Y]
  [Field K] [Algebra ℚ K] [CharZero K]

/-- Exact amplitude equations at a fixed positive two-bundle
moment. The finite palette pays for the cross table and both
directed powers at each exact sample. -/
theorem directedMomentAmplitudeEquations_of_public_discSamples
    {B₀ : Type} [Fintype B₀] {b u dimension host : ℕ}
    (P : SymPlGH.GHStatement.Presentation host) (basis : Module.Basis (Fin dimension) ℚ K)
    (left : Fin l ≃ Cube d × A) (right : Fin r ≃ Cube d × Y)
    (weights : Fin d → ℕ) (positive : ∀ i, 0 < weights i)
    (amplitude : Cube d → B₀) (power : B₀ → ℕ) (separate : Function.Injective power)
    (distance : ∀ s v, cubeWeightDistance weights s (xor s v) = power (amplitude v))
    (zeroFibre : ∀ v, amplitude v = amplitude (fun _ => false) ↔ v = (fun _ => false))
    (a : Fin l → K) (c : Fin r → K) (g : Cube d → K)
    (aLive : ∀ i, a i ≠ 0) (gLive : ∀ x, g x ≠ 0)
    (Ψ H : Cube d → Cube d → K) (phase : Cube d → K)
    (phaseZero : phase (fun _ => false) = 1) (phaseLive : ∀ v, phase v ≠ 0)
    (kernel : ∀ x y, H x y = phase (xor x y))
    (dephased : ∀ x y, Ψ x y / Ψ y y = g x / g y * H x y)
    (conj : K →+* K) (embed : K →ₐ[ℚ] ℂ)
    (conjugates : ∀ k, embed (conj k) = star (embed k))
    (imaginary : K) (iRead : embed imaginary = Complex.I)
    (unitPhase : ∀ i, Complex.normSq (embed (a i * g (left i).1)) = 1)
    (unitCross : ∀ i j, Complex.normSq (embed (a i * c j * Ψ (left i).1 (right j).1)) = 1)
    (m n : ℕ) (hm : 0 < m) (hn : 0 < n) (ref : Cube d)
    (refLive : signedTwinMoment left (fun i => a i * g (left i).1) ((n : ℤ) - m) ref ≠ 0)
    (M : K → Fin b → Matrix (Fin (l + r)) (Fin (l + r)) K)
    (U : Fin u → Fin (l + r) → K) (B : Fin b → Fin 2 → Fin 2 → Prop) (T : Fin u → Fin 2 → Prop)
    (cross first second : Fin b) (crossPlaced : B cross 0 1)
    (firstPlaced : B first 0 0) (secondPlaced : B second 0 0)
    (crossRead : ∀ t, M t cross = torsionTwinCrossTable (fun i => (left i).1) right a c Ψ
      (fun x y => t ^ cubeWeightDistance weights x y))
    (firstRead : ∀ t, M t first = directedTwinCrossTable (r := r) (Y := Y)
      (fun i => (left i).1) a Ψ (fun x y => t ^ cubeWeightDistance weights x y) m)
    (secondRead : ∀ t, M t second = directedTwinCrossTable (r := r) (Y := Y)
      (fun i => (left i).1) a Ψ (fun x y => t ^ cubeWeightDistance weights x y) n)
    (available : ∀ t, 0 < Complex.normSq (embed t) → Complex.normSq (embed t) < 1 →
      DomainProductQuery basis (M t) U (fun _ => 1) (crossDomains l r) B T
        SymPlGH.GHStatement.publicInputBits.toFinEncoding
        (numberFieldEncoding P.field.planarHomBasis).toFinEncoding (value P))
    (notHard : ¬ IsTuringHard P) :
    let E := signedTwinMoment left (fun i => a i * g (left i).1) ((n : ℤ) - m)
    (∀ s, Complex.normSq (embed (E s)) = Complex.normSq (embed (E ref))) ∧
      ∀ b : B₀, ∃ c : K, ∀ s : Cube d,
        (∑ v ∈ Finset.univ.filter (fun v => amplitude v = b), phase v ^ (m + n) * E (xor s v)) =
          c * E s := by
  let E := signedTwinMoment left (fun i => a i * g (left i).1) ((n : ℤ) - m)
  let EC := fun x => embed.toRingHom (E x)
  let HC := fun x y => embed.toRingHom (H x y)
  let site := fun i => (left i).1
  let S := {z : ℂ | ∃ t : K, 0 < Complex.normSq (embed t) ∧ Complex.normSq (embed t) < 1 ∧ embed t = z}
  have symmH (s t : Cube d) : H s t = H t s := by
    rw [kernel, kernel]
    congr 1
    funext i
    exact Bool.xor_comm _ _
  have sInfinite : S.Infinite := by
    obtain ⟨re, im, rInf, iInf, grid⟩ := exists_exactComplexGrid_avoiding_roots
      embed.toRingHom imaginary iRead (fun _ : Unit => (1 : Polynomial ℂ)) (fun _ => one_ne_zero)
    obtain ⟨y, hy⟩ := iInf.nonempty
    let shift (x : ℝ) := (x : ℂ) + Complex.I * (y : ℂ)
    have injective : Function.Injective shift := fun x v h => by
      apply Complex.ofReal_injective
      exact add_right_cancel h
    apply (rInf.image injective.injOn).mono
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨t, h, ht, _⟩ := grid x hx y hy
    exact ⟨t, ht.1, ht.2, h⟩
  have onto : Function.Surjective site := fun s =>
    ⟨left.symm (s, Classical.choice inferInstance), by simp [site]⟩
  have scale : (Fintype.card Y : ℝ)^8 ≠ 0 := pow_ne_zero _
    (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')
  have diagLive : ∀ s, directedMomentPolynomial weights HC EC m n s s ≠ 0 := by
    apply directedMomentPolynomial_diagonal_ne_zero_of_samples site onto weights positive HC
      (fun x y => (map_ne_zero embed).mpr ((kernel x y).symm ▸ phaseLive (xor x y)))
      (fun x y => congrArg embed (symmH x y)) EC ⟨ref, (map_ne_zero embed).mpr refLive⟩
      m n hm hn _ scale S sInfinite
    rintro _ ⟨t, tpos, tlt, rfl⟩
    exact directedMomentReturnSample_class_of_public_notHard (Y := Y) P basis left weights a g
      aLive gLive Ψ H dephased conj embed conjugates unitPhase m n t (M t) U B T first second
      firstPlaced secondPlaced (firstRead t) (secondRead t) (available t tpos tlt) notHard
  let p (s : Cube d) := directedMomentPolynomial weights HC EC m n s s
  obtain ⟨re, im, hre, him, grid⟩ := exists_exactComplexGrid_avoiding_roots
    embed.toRingHom imaginary iRead p diagLive
  let mPower (b : B₀) := (m + n) * power b
  have mSeparate : Function.Injective mPower := by
    intro b₁ b₂ h
    apply separate
    exact Nat.eq_of_mul_eq_mul_left (Nat.add_pos_left hm n) h
  apply cubeMoment_amplitudeEquations_of_complexGrid amplitude mPower mSeparate
    phase E (m + n) embed.toRingHom zeroFibre phaseZero ref refLive re im hre him
  intro x hx y hy s
  obtain ⟨t, read, strict, tLive⟩ := grid x hx y hy
  have atSample := directedMomentDiagonalNorm_constant_of_public_notHard P basis left right weights positive
    a c g aLive gLive Ψ H dephased conj embed conjugates unitPhase unitCross m n t strict
    (M t) U B T cross first second crossPlaced firstPlaced secondPlaced
    (crossRead t) (firstRead t) (secondRead t) (available t strict.1 strict.2) notHard tLive s ref
  have expansion (v : Cube d) := momentDiagonal_eval_amplitudes amplitude power weights distance
    H phase E kernel embed.toRingHom m n v (embed t)
  change Complex.normSq ((p s).eval (embed t)) = Complex.normSq ((p ref).eval (embed t)) at atSample
  unfold p HC EC at atSample
  change embed t = _ at read
  rw [expansion s, expansion ref, read] at atSample
  exact atSample

end SymPlGH.TwoSorted
