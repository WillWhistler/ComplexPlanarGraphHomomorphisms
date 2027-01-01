module

public import SymPlGH.Problem.Directed.DirectedMomentAmplitudePublic
public import SymPlGH.Problem.Directed.DirectedTwinPowerPair
public import SymPlGH.Problem.CubeMomentFibreIdentity

/-!
# Signed moment profiles of a paid two-sided grid

All sufficiently large total powers of the appropriate parity can
have the same signed private degree. The paid amplitude equations
then isolate each squared-phase fibre by finite interpolation.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarHom.Boolean (Cube xor)
open SymPlGH.GHStatement SymPlGH.TypedIncidence
open PlanarHom.Complexity
open PlanarHom.Complexity.MixedCode
open PlanarHom.PrescribedDomains
open PlanarHom.FiniteLanguageAliases
open scoped BigOperators Classical

variable {d l r : ℕ} {A Y K : Type} [Fintype A] [Nonempty A] [Fintype Y] [Nonempty Y]
  [Field K] [Algebra ℚ K] [CharZero K]

/-- At a nonzero signed moment, public nonhardness forces a common
squared modulus and a scalar translation equation for each amplitude
and squared phase. The normalized cross interaction and the copy
mask must be jointly paid throughout the exact unit disc. -/
theorem signedTwinMoment_profile_of_public_discSamples
    {B₀ : Type} [Fintype B₀] {b u dimension host : ℕ}
    (P : SymPlGH.GHStatement.Presentation host) (basis : Module.Basis (Fin dimension) ℚ K)
    (left : Fin l ≃ Cube d × A) (right : Fin r ≃ Cube d × Y)
    (weights : Fin d → ℕ) (positive : ∀ i, 0 < weights i)
    (amplitude : Cube d → B₀) (power : B₀ → ℕ) (separate : Function.Injective power)
    (distance : ∀ s v, cubeWeightDistance weights s (xor s v) = power (amplitude v))
    (zeroFibre : ∀ v, amplitude v = amplitude (fun _ => false) ↔ v = (fun _ => false))
    (a : Fin l → K) (c : Fin r → K) (g : Cube d → K) (gLive : ∀ x, g x ≠ 0)
    (Ψ H : Cube d → Cube d → K) (phase : Cube d → K)
    (phaseZero : phase (fun _ => false) = 1) (phaseLive : ∀ v, phase v ≠ 0)
    (kernel : ∀ x y, H x y = phase (xor x y))
    (dephased : ∀ x y, Ψ x y / Ψ y y = g x / g y * H x y)
    (period : ℕ) (periodPositive : 0 < period)
    (leftPhase : ∀ i, a i ^ period = 1) (rightPhase : ∀ i, c i ^ period = 1)
    (crossPhase : ∀ x y, Ψ x y ^ period = 1)
    (conj : K →+* K) (embed : K →ₐ[ℚ] ℂ)
    (conjugates : ∀ k, embed (conj k) = star (embed k))
    (imaginary : K) (iRead : embed imaginary = Complex.I)
    (unitPhase : ∀ i, Complex.normSq (embed (a i * g (left i).1)) = 1)
    (degree : ℕ) (ref : Cube d)
    (refLive : signedTwinMoment left (fun i => a i * g (left i).1) degree ref ≠ 0)
    (M : K → Fin b → Matrix (Fin (l + r)) (Fin (l + r)) K)
    (U : Fin u → Fin (l + r) → K) (B : Fin b → Fin 2 → Fin 2 → Prop) (T : Fin u → Fin 2 → Prop)
    (cross copy : Fin b) (crossPolicy : B cross 0 1) (copyPolicy : B copy 1 0)
    (crossRead : ∀ t, M t cross = torsionTwinCrossTable (fun i => (left i).1) right a c Ψ
      (fun x y => t ^ cubeWeightDistance weights x y))
    (copyRead : ∀ t, M t copy = torsionTwinCopyTable (fun i => (left i).1) right a c Ψ)
    (available : ∀ t, 0 < Complex.normSq (embed t) → Complex.normSq (embed t) < 1 →
      DomainProductQuery basis (M t) U (fun _ => 1) (crossDomains l r) B T
        SymPlGH.GHStatement.publicInputBits.toFinEncoding
        (numberFieldEncoding P.field.planarHomBasis).toFinEncoding (value P))
    (notHard : ¬ IsTuringHard P) :
    let E := signedTwinMoment left (fun i => a i * g (left i).1) degree
    let parity := if degree % 2 = 0 then 2 else 1
    (∀ s, Complex.normSq (embed (E s)) = Complex.normSq (embed (E ref))) ∧
      ∀ b : B₀, ∀ z : K, ∃ c : K, ∀ s : Cube d,
        (∑ v ∈ Finset.univ.filter (fun v => amplitude v = b ∧ phase v ^ 2 = z),
          phase v ^ parity * E (xor s v)) = c * E s := by
  let E := signedTwinMoment left (fun i => a i * g (left i).1) degree
  let start := degree + 1
  let extra := if degree % 2 = 0 then 1 else 0
  let parity := if degree % 2 = 0 then 2 else 1
  have parityRead : parity = degree % 2 + 2 * extra := by
    by_cases even : degree % 2 = 0
    · simp [parity, extra, even]
    · simp [parity, extra, even]
      omega
  let site := fun i => (left i).1
  have aLive (i : Fin l) : a i ≠ 0 := by
    intro h
    have powerOne := leftPhase i
    rw [h, zero_pow periodPositive.ne'] at powerOne
    exact zero_ne_one powerOne
  have unitCross (i : Fin l) (j : Fin r) :
      Complex.normSq (embed (a i * c j * Ψ (site i) (right j).1)) = 1 := by
    have h : (a i * c j * Ψ (site i) (right j).1) ^ period = 1 := by
      rw [mul_pow, mul_pow, leftPhase, rightPhase, crossPhase, mul_one, mul_one]
    have hC : embed (a i * c j * Ψ (site i) (right j).1) ^ period = 1 := by
      rw [← map_pow, h, map_one]
    rw [Complex.normSq_eq_norm_sq, Complex.norm_eq_one_of_pow_eq_one hC periodPositive.ne', one_pow]
  have equations (k : ℕ) :
      (∀ s, Complex.normSq (embed (E s)) = Complex.normSq (embed (E ref))) ∧
        ∀ b : B₀, ∃ c : K, ∀ s : Cube d,
          (∑ v ∈ Finset.univ.filter (fun v => amplitude v = b),
            phase v ^ (parity + 2 * (start + k)) * E (xor s v)) = c * E s := by
    let m := start + k - degree / 2 + extra
    let n := m + degree
    have hm : 0 < m := by dsimp [m, start]; omega
    have hn : 0 < n := by dsimp [n]; omega
    have total : m + n = parity + 2 * (start + k) := by
      rw [parityRead]
      dsimp [n, m, start]
      omega
    have signed : (n : ℤ) - (m : ℤ) = (degree : ℤ) := by dsimp [n]; omega
    let V (t : K) := fun x y => t ^ cubeWeightDistance weights x y
    let F (t : K) k := directedTwinCrossTable (r := r) (Y := Y) site a Ψ (V t) k
    let allowed (x y : Fin 2) := x = 0 ∧ y = 0
    let M' (t : K) := appendOne (appendOne (M t) (F t m)) (F t n)
    let B' := appendOne (appendOne B allowed) allowed
    let cross' := (cross.castAdd 1).castAdd 1
    let first := (Fin.last b).castAdd 1
    let second := Fin.last (b + 1)
    have pCross : B' cross' 0 1 := by
      simpa only [B', cross', appendOne_old] using crossPolicy
    have pFirst : B' first 0 0 := by
      simp only [B', first, appendOne_old, appendOne_aux, allowed, and_self]
    have pSecond : B' second 0 0 := by
      simp only [B', second, appendOne_aux, allowed, and_self]
    have paid t tpos tlt : DomainProductQuery basis (M' t) U (fun _ => 1) (crossDomains l r) B' T
        SymPlGH.GHStatement.publicInputBits.toFinEncoding
        (numberFieldEncoding P.field.planarHomBasis).toFinEncoding (value P) :=
      (available t tpos tlt).comp (directedTwinCrossPowerPairAppendStructuredFiniteQuery site right a c Ψ
        (V t) basis (M t) U B T cross copy (crossRead t) (copyRead t) crossPolicy copyPolicy
        period m n periodPositive leftPhase rightPhase (fun x => crossPhase x x))
    have result := directedMomentAmplitudeEquations_of_public_discSamples P basis left right weights
      positive amplitude power separate distance zeroFibre a c g aLive gLive Ψ H phase phaseZero
      phaseLive kernel dephased conj embed conjugates imaginary iRead unitPhase unitCross m n hm hn ref
      (by simpa only [signed, E] using refLive) M' U B' T cross' first second pCross pFirst pSecond
      (fun t => by simpa only [M', cross', appendOne_old] using crossRead t)
      (fun t => by simp only [M', first, appendOne_old, appendOne_aux, F, site, V])
      (fun t => by simp only [M', second, appendOne_aux, F, site, V])
      paid notHard
    dsimp only at result
    simpa only [signed, total, E] using result
  exact ⟨(equations 0).1, cubeMoment_squaredPhaseFibres_of_amplitudeFibres amplitude phase E
    parity start phaseLive ref refLive (fun k => (equations k).2)⟩

end SymPlGH.TwoSorted
