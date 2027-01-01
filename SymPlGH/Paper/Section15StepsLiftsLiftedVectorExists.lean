module

public import SymPlGH.Paper.Section15StepsLiftsRangeRealisationsPlace
public import SymPlGH.Paper.Section15StepsLiftsSecondWayJuxt
public import SymPlGH.Paper.Section15StepsLiftsHostSupplyKeeps

/-!
# Section 15.11, Lemma 15.43 (L2): the lift of a vector that passes the host

Let `Y` be a lift at a place of an object `X` and `v` a vector of `X` that the host passes: the passage of `X`
through the host, read on `M ⊗ H`, carries `v ⊗ ·` to `· ⊗ v` on the cut `ε^* E ε` (`hhost`). Then `v` has a lift
`u : 𝒩 → X^♮` (`IsLiftedVector`). With `α(i, k; j) = ∑_x φ(i, k; x, j) v(x)` the padding of `v ⊗ 1`, the host
passage `D = (1 ⊗ ψ)(φ ⊗ 1)` gives `∑_k ψ(h, x'; k, h₀) α(i, k; j) = v(x') ∑_{a,b} c(a,b) (r(e_a) P)(i,j) (l(e_b) Q)(h,h₀)`
(`c = m^*(𝟙)`); tracing over `i = j` with `tr(P r(e_a)) = m` gives `ψ (d ⊗ 1) = v ⊗ Q` for `d = m⁻¹ ∑_i α(i, ·; i)`.
The vector `d` is central (`ψ (· ⊗ 1)` is injective, `∂^H(ψ^*ψ) = m`), and `u(η) = l(η) d` is the lift: its
two clauses are read off `ψ (· ⊗ 1)` once more.

* `liftRead`, `liftRead_apply`, `liftRead_inj`, `liftRead_left`, `liftRead_right`: the map `d ↦ ψ (d ⊗ 1)`.
* `LegLiftedVector`: the lift of a vector, its two clauses read on the legs.
* `legLiftedVector_exists`: the construction.
* `liftedVector_exists`, `liftedString_unit_exists`: the lift of a vector of an object, and of `𝟙` on a string.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxSize 512

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Fine
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Generic

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts}
  {N : ℕ} {sort : Fin (N + 1) → Bool} {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ}
  {Xo : Type} [Fintype Xo] [DecidableEq Xo]
  {cX : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × Xo)
    (Xo × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ}

local notation "G" => CodeFamily.Tup (shoreFamily M) sort
local notation "Gm" => CodeFamily.Tup (shoreFamily M) sort × strType q [true]
local notation "Gh" => CodeFamily.Tup (shoreFamily M) sort × strType q [false]
local notation "tL" => adjLeft (Y := strType q [false]) (shoreFamily M) sort

/-- **The map `d ↦ ψ (d ⊗ 1)`** from the lift to `H ⊗ X`, with a singleton column. -/
def liftRead (Y : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX) (e : Y.Λ.L → ℂ) :
    Matrix (Gh × Xo) (Unit × Gh) ℂ :=
  Y.Λ.ψ * ((Matrix.of fun (k : Y.Λ.L) (_ : Unit) => e k) ⊗ₖ (1 : Matrix Gh Gh ℂ))

theorem liftRead_apply (Y : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX) (e : Y.Λ.L → ℂ) (h : Gh) (x : Xo)
    (u : Unit) (h₀ : Gh) : liftRead Y e (h, x) (u, h₀) = ∑ k, Y.Λ.ψ (h, x) (k, h₀) * e k := by
  rw [liftRead, Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Matrix.kroneckerMap_apply, Matrix.of_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- **`ψ (· ⊗ 1)` is injective**, at a place. -/
theorem liftRead_inj (hpc : IsPlace M sort pc) (Y : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX)
    {e e' : Y.Λ.L → ℂ} (h : liftRead Y e = liftRead Y e') : e = e' := by
  have k := cancel_psi Y.Λ.ψ (legSize M) (shore_size_ne_zero M) (lift_ptrR_psi hpc Y) h
  funext x
  exact congrFun (congrFun k x) ()

/-- The column of `A e` is `A` times the column of `e`. -/
theorem liftCol_mulVec {L : Type} [Fintype L] (A : Matrix L L ℂ) (e : L → ℂ) :
    (Matrix.of fun (k : L) (_ : Unit) => (A *ᵥ e) k) = A * Matrix.of fun (k : L) (_ : Unit) => e k := by
  ext k u
  simp [Matrix.mulVec, dotProduct, Matrix.mul_apply]

/-- **The left action passes to `H`**: `ψ (l(η) d ⊗ 1) = (l_H(η) ⊗ 1) ψ (d ⊗ 1)`. -/
theorem liftRead_left (Y : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX) (η : G → ℂ) (e : Y.Λ.L → ℂ) :
    liftRead Y (Y.Λ.bim.l η *ᵥ e) = (tL η ⊗ₖ (1 : Matrix Xo Xo ℂ)) * liftRead Y e := by
  unfold liftRead
  have hl : Y.Λ.ψ * (Y.Λ.bim.l η ⊗ₖ (1 : Matrix Gh Gh ℂ)) = (tL η ⊗ₖ (1 : Matrix Xo Xo ℂ)) * Y.Λ.ψ := Y.Λ.ψ_left η
  rw [liftCol_mulVec, show (Y.Λ.bim.l η * Matrix.of fun (k : Y.Λ.L) (_ : Unit) => e k) ⊗ₖ (1 : Matrix Gh Gh ℂ) =
      (Y.Λ.bim.l η ⊗ₖ (1 : Matrix Gh Gh ℂ)) * ((Matrix.of fun (k : Y.Λ.L) (_ : Unit) => e k) ⊗ₖ
        (1 : Matrix Gh Gh ℂ)) by rw [← Matrix.mul_kronecker_mul, Matrix.one_mul],
    ← Matrix.mul_assoc, hl, Matrix.mul_assoc]

/-- **The right action passes to `H` on the other side**: `ψ (r(η) d ⊗ 1) = ψ (d ⊗ 1) (1 ⊗ l_H(η))`, the product over
`𝒩` being absorbed by `ψ`. -/
theorem liftRead_right (hpc : IsPlace M sort pc) (Y : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX)
    (η : G → ℂ) (e : Y.Λ.L → ℂ) :
    liftRead Y (Y.Λ.bim.r η *ᵥ e) = liftRead Y e * ((1 : Matrix Unit Unit ℂ) ⊗ₖ tL η) := by
  unfold liftRead
  set c := Matrix.of fun (k : Y.Λ.L) (_ : Unit) => e k with hc
  have hB := balanceWith_balance (sort := sort) Y.Λ.bim.isRightActionOf
    (isLeftActionOf_adjLeft (sort := sort) (Y := strType q [false])) η
  have hψ := psi_mul_balance hpc Y.Λ
  rw [liftCol_mulVec, ← hc, show (Y.Λ.bim.r η * c) ⊗ₖ (1 : Matrix Gh Gh ℂ) =
      (Y.Λ.bim.r η ⊗ₖ (1 : Matrix Gh Gh ℂ)) * (c ⊗ₖ (1 : Matrix Gh Gh ℂ)) by
      rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]]
  have hk : ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ tL η) * (c ⊗ₖ (1 : Matrix Gh Gh ℂ)) =
      (c ⊗ₖ (1 : Matrix Gh Gh ℂ)) * ((1 : Matrix Unit Unit ℂ) ⊗ₖ tL η) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.mul_one,
      Matrix.one_mul]
  calc Y.Λ.ψ * ((Y.Λ.bim.r η ⊗ₖ (1 : Matrix Gh Gh ℂ)) * (c ⊗ₖ (1 : Matrix Gh Gh ℂ)))
      = Y.Λ.ψ * balanceWith sort Y.Λ.bim.r tL * (Y.Λ.bim.r η ⊗ₖ (1 : Matrix Gh Gh ℂ)) *
          (c ⊗ₖ (1 : Matrix Gh Gh ℂ)) := by rw [hψ]; simp only [Matrix.mul_assoc]
    _ = Y.Λ.ψ * (balanceWith sort Y.Λ.bim.r tL * (Y.Λ.bim.r η ⊗ₖ (1 : Matrix Gh Gh ℂ))) *
          (c ⊗ₖ (1 : Matrix Gh Gh ℂ)) := by simp only [Matrix.mul_assoc]
    _ = Y.Λ.ψ * (balanceWith sort Y.Λ.bim.r tL * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ tL η)) *
          (c ⊗ₖ (1 : Matrix Gh Gh ℂ)) := by rw [hB]
    _ = Y.Λ.ψ * balanceWith sort Y.Λ.bim.r tL * (((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ tL η) *
          (c ⊗ₖ (1 : Matrix Gh Gh ℂ))) := by simp only [Matrix.mul_assoc]
    _ = Y.Λ.ψ * (c ⊗ₖ (1 : Matrix Gh Gh ℂ)) * ((1 : Matrix Unit Unit ℂ) ⊗ₖ tL η) := by
        rw [hψ, hk]; simp only [Matrix.mul_assoc]

/-- **The lift of a vector `v`, read on the legs**: a map `u : 𝒩 → X^♮` of bimodules with
`φ (v ⊗ 1) = (1 ⊗ u) B ι P` and `ψ (u ⊗ 1) B' ι_H = ι_v Q`. -/
def LegLiftedVector (Y : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX) (v : Xo → ℂ) (u : Matrix Y.Λ.L G ℂ) :
    Prop :=
  (∀ η, u * listLeft (shoreFamily M) sort η = Y.Λ.bim.l η * u ∧
    u * listRight (shoreFamily M) sort η = Y.Λ.bim.r η * u) ∧
  Y.Λ.φ * (Matrix.of fun (p : Xo × Gm) (m : Gm) => v p.1 * if p.2 = m then (1 : ℂ) else 0) =
    ((1 : Matrix Gm Gm ℂ) ⊗ₖ u) *
      balanceWith sort (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [true]))
        (listLeft (shoreFamily M) sort) *
      (Matrix.of fun (p : Gm × G) (m : Gm) => if p.1 = m then (1 : ℂ) else 0) * legMs (q := q) sort pc ∧
  Y.Λ.ψ * (u ⊗ₖ (1 : Matrix Gh Gh ℂ)) * balanceWith sort (listRight (shoreFamily M) sort) tL *
      (Matrix.of fun (p : G × Gh) (h : Gh) => if p.2 = h then (1 : ℂ) else 0) =
    (Matrix.of fun (p : Gh × Xo) (h : Gh) => (if p.1 = h then (1 : ℂ) else 0) * v p.2) *
      legHs (shoreKindCharts M) sort pc

/-- Two matrices out of `𝒩` that agree on every vector agree. -/
theorem matrix_eq_of_mulVec {L : Type} [Fintype L] {A B : Matrix L G ℂ} (h : ∀ ζ, A *ᵥ ζ = B *ᵥ ζ) : A = B := by
  ext k g
  have e := congrFun (h (Pi.single g 1)) k
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using e

/-- **The construction of the lift of a vector that passes the host** (Lemma 15.43, (L2)). -/
theorem legLiftedVector_exists (hpc : IsPlace M sort pc) (Y : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX)
    (v : Xo → ℂ)
    (hhost : ∀ (a : Gm × Gh) (x' : Xo) (b : Gm × Gh),
      ∑ x, liftHostPass (M := M) (sort := sort) cX (a, x') (x, b) * v x = v x' * hostCut M sort pc a b) :
    ∃ u, LegLiftedVector Y v u := by
  obtain ⟨hP, hQ, hMtr, -, -⟩ := isPlace_legs hpc
  have hm : (legSize M : ℂ) ≠ 0 := shore_size_ne_zero M
  set Pm := legMs (q := q) sort pc with hPm
  set Qh := legHs (shoreKindCharts M) sort pc with hQh
  set s := adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [true]) with hs
  set cu := coUnit ((shoreFamily M).frameMul sort) ((shoreFamily M).frameUnit sort) with hcu
  set l := Y.Λ.bim.l with hl
  set r := Y.Λ.bim.r with hr
  have hlA : IsLeftActionOf sort l := Y.Λ.bim.isLeftActionOf
  have hrA : IsRightActionOf sort r := Y.Λ.bim.isRightActionOf
  have htA : IsLeftActionOf sort tL := isLeftActionOf_adjLeft (sort := sort)
  -- the padding of `v ⊗ 1`
  set α : Gm → Y.Λ.L → Gm → ℂ := fun i k j => ∑ x, Y.Λ.φ (i, k) (x, j) * v x with hα
  -- (A) the host passage, read on `M ⊗ H`
  have hA : ∀ (i j : Gm) (h : Gh) (x' : Xo) (h₀ : Gh), ∑ k, Y.Λ.ψ (h, x') (k, h₀) * α i k j =
      v x' * ∑ p : G × G, cu p * ((s (Pi.single p.1 1) * Pm) i j * (tL (Pi.single p.2 1) * Qh) h h₀) := by
    intro i j h x' h₀
    have e := hhost (i, h) x' (j, h₀)
    rw [hostCut, hostConcat_nil_apply] at e
    rw [← e]
    simp only [liftHostPass_apply hP Y, hα, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  -- (B) the trace
  set dv : Y.Λ.L → ℂ := fun k => ((legSize M : ℂ))⁻¹ * ∑ i, α i k i with hdv
  have htrace : ∀ a : G, ∑ i, (s (Pi.single a 1) * Pm) i i = legSize M := by
    intro a
    have k := hMtr a
    rw [Matrix.trace_mul_comm] at k
    simpa [Matrix.trace] using k
  have hsumt : ∑ b : G, tL (Pi.single b 1) = 1 := by
    rw [← htA.unit, htA.expand ((shoreFamily M).frameUnit sort)]
    simp [CodeFamily.frameUnit]
  have hB : ∀ (h : Gh) (x' : Xo) (h₀ : Gh), ∑ k, Y.Λ.ψ (h, x') (k, h₀) * dv k = v x' * Qh h h₀ := by
    intro h x' h₀
    have e1 : ∑ k, Y.Λ.ψ (h, x') (k, h₀) * dv k =
        ((legSize M : ℂ))⁻¹ * ∑ i, ∑ k, Y.Λ.ψ (h, x') (k, h₀) * α i k i := by
      simp only [hdv, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [e1]
    simp only [hA]
    have e2 : ∑ i, v x' * ∑ p : G × G, cu p * ((s (Pi.single p.1 1) * Pm) i i * (tL (Pi.single p.2 1) * Qh) h h₀) =
        v x' * ∑ p : G × G, cu p * ((legSize M : ℂ) * (tL (Pi.single p.2 1) * Qh) h h₀) := by
      rw [← Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [← htrace p.1, Finset.sum_mul, Finset.mul_sum]
    rw [e2]
    have e3 : ∑ p : G × G, cu p * ((legSize M : ℂ) * (tL (Pi.single p.2 1) * Qh) h h₀) =
        (legSize M : ℂ) * ∑ b : G, (tL (Pi.single b 1) * Qh) h h₀ := by
      rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      dsimp only
      rw [← Finset.sum_mul, hcu, coUnit_sum_fst, one_mul]
    rw [e3, ← Matrix.sum_apply, ← Finset.sum_mul, hsumt, Matrix.one_mul,
      show ∀ a b c : ℂ, a⁻¹ * (b * (a * c)) = (a⁻¹ * a) * (b * c) from fun a b c => by ring,
      inv_mul_cancel₀ hm, one_mul]
  have hreadB : ∀ (h : Gh) (x : Xo) (u : Unit) (h₀ : Gh), liftRead Y dv (h, x) (u, h₀) = v x * Qh h h₀ :=
    fun h x u h₀ => by rw [liftRead_apply, hB]
  have hRd : liftRead Y dv = Matrix.of fun (p : Gh × Xo) (w : Unit × Gh) => v p.2 * Qh p.1 w.2 := by
    ext ⟨h, x⟩ ⟨w, h₀⟩
    rw [hreadB, Matrix.of_apply]
  have hreadL : ∀ η (h : Gh) (x : Xo) (w : Unit) (h₀ : Gh),
      liftRead Y (l η *ᵥ dv) (h, x) (w, h₀) = v x * (tL η * Qh) h h₀ := by
    intro η h x w h₀
    rw [liftRead_left, hRd]
    generalize tL η = T
    rw [Matrix.mul_apply, Matrix.mul_apply]
    conv_lhs => rw [Fintype.sum_prod_type]
    simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ => ?_
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    ring
  have hreadR : ∀ η (h : Gh) (x : Xo) (w : Unit) (h₀ : Gh),
      liftRead Y (r η *ᵥ dv) (h, x) (w, h₀) = v x * (Qh * tL η) h h₀ := by
    intro η h x w h₀
    rw [liftRead_right hpc, hRd]
    generalize tL η = T
    rw [Matrix.mul_apply, Matrix.mul_apply]
    conv_lhs => rw [Fintype.sum_prod_type]
    simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply, Fintype.sum_unique, ite_true,
      one_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  -- `d` is central
  have hcen : ∀ η, l η *ᵥ dv = r η *ᵥ dv := by
    intro η
    refine liftRead_inj hpc Y ?_
    have hc : tL η * Qh = Qh * tL η :=
      adjLeft_adjRight_comm (shoreFamily M) sort ((shoreKindCharts M).strCarrier [false]) η pc
    ext ⟨h, x⟩ ⟨w, h₀⟩
    rw [hreadL, hreadR, hc]
  -- the lift `u(η) = l(η) d`
  set u : Matrix Y.Λ.L G ℂ := Matrix.of fun k b => (l (Pi.single b 1) *ᵥ dv) k with hu
  have hum : ∀ ζ, u *ᵥ ζ = l ζ *ᵥ dv := by
    intro ζ
    rw [hlA.expand ζ, Matrix.sum_mulVec]
    funext k
    simp only [hu, Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.sum_apply, Matrix.smul_mulVec, Pi.smul_apply,
      smul_eq_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hu1 : u *ᵥ (shoreFamily M).frameUnit sort = dv := by rw [hum, hlA.unit, Matrix.one_mulVec]
  have hmodL : ∀ η, u * listLeft (shoreFamily M) sort η = l η * u := by
    intro η
    refine matrix_eq_of_mulVec fun ζ => ?_
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hum, hum, listLeft_mulVec, hlA.mul, Matrix.mulVec_mulVec]
  have hmodR : ∀ η, u * listRight (shoreFamily M) sort η = r η * u := by
    intro η
    refine matrix_eq_of_mulVec fun ζ => ?_
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hum, hum, ← frameProd_eq_listRight, hlA.mul,
      ← Matrix.mulVec_mulVec, hcen, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Y.Λ.bim.comm]
  refine ⟨u, fun η => ⟨hmodL η, hmodR η⟩, ?_, ?_⟩
  · -- the clause on `M`: both sides, read through `ψ (· ⊗ 1)`, are the right side of (A)
    ext ⟨i, k⟩ j
    have lhs : (Y.Λ.φ * (Matrix.of fun (p : Xo × Gm) (m : Gm) => v p.1 * if p.2 = m then (1 : ℂ) else 0)) (i, k) j =
        α i k j := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      simp only [Matrix.of_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, hα]
    set β : Y.Λ.L → ℂ := fun k => ∑ p : G × G, cu p * ((s (Pi.single p.1 1) * Pm) i j * (l (Pi.single p.2 1) *ᵥ dv) k)
      with hβ
    have rhs : (((1 : Matrix Gm Gm ℂ) ⊗ₖ u) * balanceWith sort s (listLeft (shoreFamily M) sort) *
        (Matrix.of fun (p : Gm × G) (m : Gm) => if p.1 = m then (1 : ℂ) else 0) * Pm) (i, k) j = β k := by
      simp only [balanceWith, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.sum_apply,
        Matrix.smul_apply, smul_eq_mul, hβ]
      refine Finset.sum_congr rfl fun p _ => ?_
      congr 1
      rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_apply]
      have hins : ∀ m : Gm, ((s (Pi.single p.1 1) ⊗ₖ (u * listLeft (shoreFamily M) sort (Pi.single p.2 1))) *
          Matrix.of fun (p : Gm × G) (m : Gm) => if p.1 = m then (1 : ℂ) else 0) (i, k) m =
          s (Pi.single p.1 1) i m * (u *ᵥ (listLeft (shoreFamily M) sort (Pi.single p.2 1) *ᵥ
            (shoreFamily M).frameUnit sort)) k := by
        intro m
        rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.mulVec_mulVec]
        simp only [Matrix.kroneckerMap_apply, Matrix.of_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_irrel,
          Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Matrix.mulVec, dotProduct,
          CodeFamily.frameUnit, Finset.mul_sum]
      simp only [hins]
      rw [hum, listLeft_mulVec, hlA.mul, hlA.unit, Matrix.mul_one, Matrix.mul_apply, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [lhs, rhs]
    have key : (fun k => α i k j) = β := by
      refine liftRead_inj hpc Y ?_
      ext ⟨h, x⟩ ⟨w, h₀⟩
      rw [liftRead_apply, liftRead_apply, hA]
      simp only [hβ, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      have e := hreadL (Pi.single p.2 1) h x w h₀
      rw [liftRead_apply] at e
      have e' : ∑ k, Y.Λ.ψ (h, x) (k, h₀) * (cu p * ((s (Pi.single p.1 1) * Pm) i j * (l (Pi.single p.2 1) *ᵥ dv) k)) =
          cu p * (s (Pi.single p.1 1) * Pm) i j * ∑ k, Y.Λ.ψ (h, x) (k, h₀) * (l (Pi.single p.2 1) *ᵥ dv) k := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      rw [e', e]
      ring
    exact congrFun key k
  · -- the clause on `H`
    have hint : (u ⊗ₖ (1 : Matrix Gh Gh ℂ)) * balanceWith sort (listRight (shoreFamily M) sort) tL =
        balanceWith sort r tL * (u ⊗ₖ (1 : Matrix Gh Gh ℂ)) :=
      balanceWith_intertwine_left _ r tL u (fun g => hmodR (Pi.single g 1))
    rw [Matrix.mul_assoc Y.Λ.ψ, hint, ← Matrix.mul_assoc, psi_mul_balance hpc Y.Λ]
    ext ⟨h, x⟩ h₀
    have e : ((Y.Λ.ψ * (u ⊗ₖ (1 : Matrix Gh Gh ℂ))) *
        Matrix.of fun (p : G × Gh) (h : Gh) => if p.2 = h then (1 : ℂ) else 0) (h, x) h₀ =
        ∑ k, Y.Λ.ψ (h, x) (k, h₀) * (u *ᵥ (shoreFamily M).frameUnit sort) k := by
      rw [Matrix.mul_assoc, Matrix.mul_apply, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_eq_single h₀]
      · rw [Matrix.mul_apply, Fintype.sum_prod_type]
        simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, ite_true, Matrix.mulVec, dotProduct, CodeFamily.frameUnit]
      · intro h₁ _ hne
        rw [Matrix.mul_apply, Fintype.sum_prod_type]
        simp [Matrix.kroneckerMap_apply, Matrix.one_apply, hne, Ne.symm hne]
      · simp
    rw [e, hu1, hB, Matrix.mul_apply]
    simp only [Matrix.of_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    ring

/-- **A vector that every passage through `∅⁺` carries across is passed by the host**, read on `M ⊗ H`: if
`c_{X,∅⁺} (v ⊗ s) = E s ⊗ v` for every `s`, then `∑_x D((a, x'), (x, b)) v(x) = v(x') (ε^* E ε)(a, b)`. -/
theorem liftHostPass_vector_row (v : Xo → ℂ)
    (hp : ∀ s : G × strType q (padded []) → ℂ,
      cX [] *ᵥ (fun p : Xo × (G × strType q (padded [])) => v p.1 * s p.2) =
        fun r => (returning (shoreKindCharts M) sort pc (padded []) *ᵥ s) r.1 * v r.2)
    (a : Gm × Gh) (x' : Xo) (b : Gm × Gh) :
    ∑ x, liftHostPass (M := M) (sort := sort) cX (a, x') (x, b) * v x = v x' * hostCut M sort pc a b := by
  set Cc := strConcatTo (shoreKindCharts M) sort [true] [false] (padded []) rfl with hCc
  set e : Gm × Gh → ℂ := Pi.single b 1 with he
  have h1 : ((1 : Matrix Xo Xo ℂ) ⊗ₖ Cc) *ᵥ (fun p : Xo × (Gm × Gh) => v p.1 * e p.2) =
      fun p => v p.1 * (Cc *ᵥ e) p.2 := by
    rw [kron_mulVec_prodVec, Matrix.one_mulVec]
  have h3 : ((Cc)ᴴ ⊗ₖ (1 : Matrix Xo Xo ℂ)) *ᵥ
      (fun r : (G × strType q (padded [])) × Xo =>
        (returning (shoreKindCharts M) sort pc (padded []) *ᵥ (Cc *ᵥ e)) r.1 * v r.2) =
      fun r => ((Cc)ᴴ *ᵥ (returning (shoreKindCharts M) sort pc (padded []) *ᵥ (Cc *ᵥ e))) r.1 * v r.2 := by
    rw [kron_mulVec_prodVec, Matrix.one_mulVec]
  have key : liftHostPass (M := M) (sort := sort) cX *ᵥ (fun p : Xo × (Gm × Gh) => v p.1 * e p.2) =
      fun r => (hostCut M sort pc *ᵥ e) r.1 * v r.2 := by
    rw [liftHostPass, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← hCc, h1, hp, h3]
    funext r
    simp only [hostCut, ← hCc, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  have k := congrFun key (a, x')
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, he, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_const_zero] at k
  rw [mul_comm (v x'), ← k]

end Generic

section Lifts

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts} {d : FineCodeData M.X charts.right charts.left}
  {N : ℕ} {sort : Fin N → Bool} {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ}

local notation "Gm" => CodeFamily.Tup (shoreFamily M) sort × strType q [true]
local notation "Gh" => CodeFamily.Tup (shoreFamily M) sort × strType q [false]

/-- **Lemma 15.43 (L2): a vector that the host passes has a lift**, at a place: if the passage of `X` through `∅⁺`
carries `v ⊗ s` to `E s ⊗ v` for every `s`, then `v` has a lift `u : 𝒩 → X^♮`. -/
theorem liftedVector_exists (hpc : IsPlace M sort pc) {Xo : Type} [Fintype Xo] [DecidableEq Xo]
    {cX : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × Xo)
      (Xo × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ}
    (Y : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX) (v : Xo → ℂ)
    (hp : ∀ s : CodeFamily.Tup (shoreFamily M) sort × strType q (padded []) → ℂ,
      cX [] *ᵥ (fun p : Xo × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded [])) => v p.1 * s p.2) =
        fun r => (returning (shoreKindCharts M) sort pc (padded []) *ᵥ s) r.1 * v r.2) :
    ∃ u, IsLiftedVector Y v u := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := by
    obtain ⟨lnum, -⟩ := hpc
    exact ⟨N - 1, by have := lnum.isLt; omega⟩
  exact legLiftedVector_exists hpc Y v (liftHostPass_vector_row v hp)

/-- **The lift of `𝟙` on a string of fine classes**, at a place, for the passages of Lemma 15.39. -/
theorem liftedString_unit_exists (hpc : IsPlace M sort pc)
    {FPc : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc T}
    (h39 : FinePasses39 M d sort pc FPc) {L : List FineLetter}
    (Yw : LiftedString (M := M) (d := d) (sort := sort) (pc := pc) (FP := fun T => FPc (padded T)) L) :
    ∃ u, IsLiftedVector Yw (fun _ => 1) u := by
  refine liftedVector_exists hpc Yw _ fun s => ?_
  have h := cutStringThrough_ones h39 L [] s
  simp only [one_mul, mul_one]
  exact h

/-- **The lift of `ι^* 𝟙` on an object of grade zero**, at a place, for the passages of Lemma 15.39. -/
theorem liftedObject_unit_exists {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
    {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
    (xfer : SymPlGH.Evaluation.Odd.Record.FineToLocal D period M.X hl hr)
    (conj : D.presentation.field.K →+* D.presentation.field.K)
    (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
    (hpc : IsPlace M sort pc)
    {FPc : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc T}
    (h39 : FinePasses39 M d sort pc FPc) {X : GradeZeroRange M d sort pc (fun T => FPc (padded T))} (Y : Lifted X) :
    ∃ u, IsLiftedVector Y (X.inclᴴ *ᵥ fun _ => 1) u :=
  liftedVector_exists hpc Y _ fun s => GradeZeroRange.pass_ones h39 X (GradeZeroRange.keepsAll xfer conj keep X) [] s

end Lifts

end SymPlGH.Paper.Section15Steps
