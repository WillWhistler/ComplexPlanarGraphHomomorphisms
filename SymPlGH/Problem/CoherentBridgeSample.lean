module

public import SymPlGH.Problem.ConjugateBridgePaidSamples
public import SymPlGH.Problem.GridSignNormalization

/-!
# Paying coherent conjugate bridge samples

Rotate a real disc parameter by a fixed exact phase of modulus one.
The normalized cross table and its copy mask then pay the directed
interaction. Its endpoint gauge includes the selected class signs,
and its code retains both original labels.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarHom.Boolean (Cube)
open PlanarHom.Complexity PlanarHom.Complexity.MixedCode
open PlanarHom.PrescribedDomains PlanarHom.FiniteLanguageAliases
open PlanarHom.HomogeneousSourceOrientation
open SymPlGH.GHStatement
open scoped BigOperators Classical

theorem cubeCoordinateProduct_weightDistance {d : ℕ} {K : Type} [Field K]
    (weights : Fin d → ℕ) (t : K) (x y : Cube d) :
    t ^ cubeWeightDistance weights x y =
      cubeCoordinateProduct (fun j => t ^ weights j) x y := by
  unfold cubeWeightDistance cubeCoordinateProduct
  rw [← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_congr rfl fun j _ => by by_cases h : x j = y j <;> simp [h]

/-- The cross and copy labels remain jointly paid at every exact disc
parameter. The query retains the two shore placement policies. -/
abbrev CoherentCrossCopyAccess
    {host l r k₁ k₂ d : ℕ} (P : SymPlGH.GHStatement.Presentation host)
    (F : PlanarCounting.Statement.ExactFieldPresentation)
    (left : Fin l ≃ Cube d × Fin k₁) (right : Fin r ≃ Cube d × Fin k₂)
    (a : Fin l → F.K) (c : Fin r → F.K) (Ψ : Cube d → Cube d → F.K)
    (weights : Fin d → ℕ) :=
  ∀ t : F.K, 0 < Complex.normSq (F.complexEmbedding t) →
    Complex.normSq (F.complexEmbedding t) < 1 →
    DomainProductQuery F.planarHomBasis (coherentCrossCopyTables left right a c Ψ weights t)
      (Fin.elim0 : Fin 0 → Fin (l + r) → F.K) (fun _ => 1)
      (crossDomains l r) (CrossBinaryPolicies 2) emptyPolicies
      SymPlGH.GHStatement.publicInputBits.toFinEncoding
      (numberFieldEncoding P.field.planarHomBasis).toFinEncoding (value P)

/-- A paid coherent disc family gives the directed label for every
sample of a fixed exact unit rotation. -/
def paidConjugateBridgeSampleOfCoherentQueries
    {host l r k₁ k₂ d : ℕ} [Nonempty (Fin k₂)]
    (P : SymPlGH.GHStatement.Presentation host) (F : PlanarCounting.Statement.ExactFieldPresentation)
    (left : Fin l ≃ Cube d × Fin k₁) (right : Fin r ≃ Cube d × Fin k₂)
    (weights : Fin d → ℕ)
    (a : Fin l → F.K) (c : Fin r → F.K) (Ψ : Cube d → Cube d → F.K)
    (period : ℕ) (periodPositive : 0 < period)
    (leftPhase : ∀ x, a x ^ period = 1) (rightPhase : ∀ y, c y ^ period = 1)
    (phase : ∀ x y, Ψ x y ^ period = 1)
    (gL gR : Cube d → F.K) (gLLive : ∀ x, gL x ≠ 0) (gRLive : ∀ x, gR x ≠ 0)
    (κ κ₀ ε : Fin d → F.K) (signs : ∀ j, ε j ^ 2 = 1)
    (phaseSigns : ∀ j, κ j = ε j * κ₀ j)
    (factors : ∀ x y, Ψ x y = gL x * gR y * cubeCoordinateProduct κ x y)
    (access : CoherentCrossCopyAccess P F left right a c Ψ weights)
    (n : ℕ) (u : F.K) (uNorm : Complex.normSq (F.complexEmbedding u) = 1)
    (t : ℝ) (member : t ∈ Set.range coherentRealSample) :
    let a' (i : Fin l) := a i * (gL (left i).1 * cubeIsingPhase ε (left i).1)
    let ω j := F.complexEmbedding ((κ₀ j * u ^ weights j) ^ n)
    PaidConjugateBridgeSample (r := r) P F.planarHomBasis left a' n
      (fun j => n * weights j) ω F.complexEmbedding.toRatAlgHom t := by
  let K := F.K
  let embed := F.complexEmbedding
  let : CharZero K := F.charZero
  let site (i : Fin l) := (left i).1
  let tK := (coherentSampleUnit K t : K) * u
  let θ := cubeIsingPhase ε
  let g (x : Cube d) := gL x * θ x
  let a' (i : Fin l) := a i * g (site i)
  let V (x y : Cube d) := tK ^ cubeWeightDistance weights x y
  let T := cubeCoordinateProduct (fun j => (κ₀ j * tK ^ weights j) ^ n)
  let directedTable := directedTwinCrossTable (r := r) (Y := Fin k₂) site a Ψ V n
  let M := coherentCrossCopyTables left right a c Ψ weights tK
  let B := CrossBinaryPolicies 2
  let Γ (x y : Fin 2) := x = 0 ∧ y = 0
  let NO : Fin 0 → Fin (l + r) → K := Fin.elim0
  let fresh := Fin.last 2
  have τ : embed (coherentSampleUnit K t : K) = (t : ℂ) :=
    coherentSampleUnit_real embed member
  have uUnit : Complex.normSq (embed u) = 1 := uNorm
  have tNorm : Complex.normSq (embed tK) = t ^ 2 := by
    change Complex.normSq (embed ((coherentSampleUnit K t : K) * u)) = t ^ 2
    rw [map_mul, τ, map_mul Complex.normSq, uUnit, mul_one, Complex.normSq_ofReal]
    ring
  have tPos : 0 < Complex.normSq (embed tK) := by
    rw [tNorm]
    exact pow_pos (coherentRealSample_pos member) _
  have tLt : Complex.normSq (embed tK) < 1 := by
    rw [tNorm]
    exact pow_lt_one₀ (coherentRealSample_pos member).le (coherentRealSample_lt_one member) (by decide)
  have payBase := access tK tPos tLt
  let copies := period * (n + 1) - n
  have hcopies : 0 < copies := by
    dsimp only [copies]
    have h := Nat.mul_le_mul_right (n + 1) periodPositive
    omega
  have hcompensates : period ∣ n + copies := by
    rw [show n + copies = period * (n + 1) by dsimp only [copies]; omega]
    exact dvd_mul_right _ _
  have payDirected := directedTwinCrossAppendStructuredFiniteQuery site right a c Ψ V
    F.planarHomBasis M NO B emptyPolicies 0 1 (by rfl) (by rfl)
    (by change (0 : Fin 2) ≠ 1; decide)
    (by change (1 : Fin 2) ≠ 0; decide)
    hcopies hcompensates leftPhase rightPhase (fun s => phase s s)
  refine {
    binaryCount := 3
    unaryCount := 0
    matrix := appendOne M directedTable
    unary := NO
    binaryPolicy := appendOne B Γ
    unaryPolicy := emptyPolicies
    directed := fresh
    placed := by
      change appendOne B Γ (Fin.last 2) 0 0
      rw [appendOne_aux]
      simp [Γ]
    scale := (Fintype.card (Fin k₂) : K)
    scaleLive := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
    interaction := T
    entries := ?_
    parameters := ?_
    available := payBase.comp payDirected }
  · have dephase (x y : Cube d) : Ψ x y / Ψ y y =
        g x / g y * cubeCoordinateProduct κ₀ x y := by
      have diag : cubeCoordinateProduct κ y y = 1 := by simp [cubeCoordinateProduct]
      have sign : cubeCoordinateProduct ε x y = θ x * θ y := by
        rw [cubeCoordinateProduct_xor, cubeIsingPhase_sign_xor ε signs]
      have inv (y : Cube d) : (θ y)⁻¹ = θ y :=
        inv_eq_of_mul_eq_one_left (by rw [← pow_two, cubeIsingPhase_sign_sq ε signs])
      calc
        _ = gL x / gL y * cubeCoordinateProduct κ x y := by
          rw [factors, factors, diag, mul_one]
          field_simp [gLLive, gRLive]
        _ = _ := by
          rw [show κ = fun j => ε j * κ₀ j from funext phaseSigns, cubeCoordinateProduct_mul, sign]
          simp only [g, div_eq_mul_inv, mul_inv_rev, inv]
          ring
    intro i j
    rw [show appendOne M directedTable fresh = directedTable from appendOne_aux _ _]
    have reads (x y : Cube d) : (cubeCoordinateProduct κ₀ x y * V x y) ^ n = T x y := by
      unfold V T
      rw [cubeCoordinateProduct_pow, cubeCoordinateProduct_mul, cubeCoordinateProduct_weightDistance]
    calc
      _ = (Fintype.card (Fin k₂) : K) * a' i ^ n / a' j ^ n *
          (cubeCoordinateProduct κ₀ (site i) (site j) * V (site i) (site j)) ^ n := by
        simp only [directedTable, directedTwinCrossTable, leftShoreTable, Fin.addCases_left, dephase,
          div_eq_mul_inv, mul_pow, mul_inv_rev, a']
        ring
      _ = _ := by rw [reads]
  · intro x y
    change embed (cubeCoordinateProduct (fun j => (κ₀ j * tK ^ weights j)^n) x y) =
      cubeCoordinateProduct (fun j => embed ((κ₀ j * u ^ weights j)^n) *
        (t : ℂ) ^ (n * weights j)) x y
    unfold cubeCoordinateProduct
    rw [map_prod]
    apply Finset.prod_congr rfl
    intro j _
    by_cases h : x j = y j
    · simp [h]
    · simp only [h, ite_false, tK, map_pow, map_mul, τ, mul_pow, pow_mul]
      ring


end SymPlGH.TwoSorted
