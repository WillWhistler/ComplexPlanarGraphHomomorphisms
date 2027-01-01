module

public import SymPlGH.Structure.Rectangular.ProfileValues
public import SymPlGH.Structure.Fields
public import SymPlGH.Problem.TwoSorted.TwoSortedQuotientRank

@[expose] public section

attribute [local simp] Function.swap

/-!
# Necessity of the profile law

Theorem 20.2, on both shores of a nonhard
specialized zero-free rectangular edge.

* `PolarBlock.rowProfileValue_eq`: the profile value `F_{i,n}(k)` of Theorem 20.2
  is `θ_{rep}^{-n}` times the image of the class sum `V`.
* `PolarBlock.rowProfileLaw`: the profile law of the rows of a paid polar
  block under nonhardness: the unary `W ^ N` of `exists_profileUnary` is
  constant on classes, `paidZeroFreeBlock_classUnary_rootRatio`
  gives root-of-unity ratios, and `rowProfileLaw_of_uniformRatios` (the
  largest-level argument) concludes.
* `profileNecessity`: the proposition `ProfileNecessity` of
  `Structure/Fields`, for the sorted edge in the paid typed language of its
  symmetric block (`crossTypedPublicFieldFiniteQuery`), with the
  rows as row domain for the first conjunct and the columns for the second.
-/

noncomputable section

namespace SymPlGH.Structure.Rectangular

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.Structure.Tools SymPlGH.Structure
open PlanarHom PlanarHom.PrescribedDomains
open scoped BigOperators Classical ComplexConjugate Matrix

variable {K : Type} [Field K] {q l r : ℕ}

/-- A common exponent for the roots of unity of the coefficient field. -/
theorem exists_torsion_exponent (F : ExactFieldPresentation) :
    ∃ N, 0 < N ∧ ∀ z : F.K, IsOfFinOrder z → z ^ N = 1 := by
  have : NumberField F.K := SymPlGH.FiniteType.ExactFieldPresentation.numberField F
  exact ⟨_, boundedTotientCommonExponent_pos _, fun z h => rootOfUnity_pow_commonExponent_eq_one h⟩

namespace PolarBlock

variable {ι : K →+* ℂ} {D : Fin 2 → Set (Fin q)} {s t : Fin 2} {e : Fin l ≃ D s}
  {f : Fin r ≃ D t} {A₀ : Matrix (Fin q) (Fin q) K} (B : PolarBlock ι D s t e f A₀)

/-- The row phase of a row is its phase over the phase of its representative. -/
theorem rowPhase_eq (a : Fin l) :
    rowPhase B.arr a = ι (B.θ (e a)) / ι (B.θ (e (rowRep B.arr a))) := by
  rw [B.θ_value, B.θ_value]
  exact rowPhase_eq_of_polar B.arr (fun a b => B.φ (e a) (f b)) (fun a b => (B.c (e a) (f b) : ℝ))
    (fun a b => B.unit _ _) (fun a b => by exact_mod_cast B.c_pos a b)
    (fun a b => by rw [arr, B.polar]; push_cast; rfl) a ⟨0, B.cols⟩

/-- When all torsion elements have order dividing `N`, the row profile value is the inverse
    representative phase to the `n` times the profile value at `n + N`. -/
theorem rowProfileValue_eq {N : ℕ} (hN : ∀ z : K, IsOfFinOrder z → z ^ N = 1)
    (n k : ℕ) (a : Fin l) :
    rowProfileValue B.arr a n k =
      (ι (B.θ (e (rowRep B.arr a))))⁻¹ ^ n * ι (B.V (n + N) k a) := by
  unfold rowProfileValue V
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a'' _ => ?_
  have iff : RowsProportional B.arr a'' a ↔ RowsProportional B.arr a a'' :=
    ⟨rowsProportional_symm, rowsProportional_symm⟩
  by_cases hp : RowsProportional B.arr a a''
  · have rep : rowRep B.arr a'' = rowRep B.arr a := rowRep_eq_of_proportional (iff.mpr hp)
    have hθ : ι (B.θ (e a'')) ^ N = 1 := by
      rw [← map_pow, hN _ (B.θ_finOrder a''), map_one]
    simp only [iff.mpr hp, hp, ite_true]
    rw [B.rowPhase_eq, rep, map_mul, map_pow, map_pow, B.lv_value, pow_add, hθ, mul_one,
      div_pow, inv_pow]
    ring
  · have hp' : ¬ RowsProportional B.arr a'' a := fun h => hp (iff.mp h)
    simp only [hp, hp', ite_false, map_zero, mul_zero]

/-- Theorem 20.2, on the rows of a paid polar block. -/
theorem rowProfileLaw {hostColours : ℕ} {P : Presentation hostColours}
    {F : ExactFieldPresentation} {D : Fin 2 → Set (Fin q)} {s t : Fin 2} {e : Fin l ≃ D s}
    {f : Fin r ≃ D t} {A₀ : Matrix (Fin q) (Fin q) F.K}
    (B : PolarBlock F.complexEmbedding D s t e f A₀) (L₀ : PaidLabels P F D)
    (hA₀ : L₀.Holds A₀ s t) (notHard : ¬ IsTuringHard P) : RowProfileLaw B.arr := by
  obtain ⟨N, Npos, hN⟩ := exists_torsion_exponent F
  refine rowProfileLaw_of_uniformRatios (fun a b => B.arr_ne a b) B.cols N Npos ?_
  intro n k kpos a₁ a₂ live₁ live₂
  set m := n + N with hm'
  have hm : m ≠ 0 := by omega
  have : Nonempty (D s) := ⟨e a₁⟩
  have : Nonempty (D t) := ⟨f ⟨0, B.cols⟩⟩
  obtain ⟨L, x, mk, hmk, pmk⟩ := exists_profileUnary L₀ hA₀ (conjT A₀ B.c) (sqT B.c)
    (isZeroPreservingSpecialization_of_complexHom F.complexEmbedding
      (starRingEnd ℂ).toMonoidWithZeroHom _ _ fun p => B.conjT_value p.1 p.2)
    (isZeroPreservingSpecialization_of_complexHom _ normSqHom _ _ fun p => B.sqT_value p.1 p.2)
    B.s_range B.Ψ
    (isZeroPreservingSpecialization_of_complexHom _ phaseHom _ _ fun p => B.phaseT_spec p.1 p.2)
    hm kpos.ne' Npos.ne'
  obtain ⟨o, ho, po⟩ := PaidLabels.Holds.mono x hA₀
  have WN (a : Fin l) : unaryW (D s) B.Ψ B.Lv m k (e a) ^ N = B.V m k a ^ N := by
    rw [B.unaryW_value m k hm, mul_pow, ← pow_mul, mul_comm m N, pow_mul, inv_pow,
      hN _ (B.θ_finOrder a), inv_one, one_pow, one_mul]
  have zeroFree : ∀ (x : D s) (y : D t), L.M o x.val y.val ≠ 0 := by
    intro x y
    rw [ho]
    simpa using B.live (e.symm x) (f.symm y)
  have neutral : ∀ x y : D s, SymPlGH.TwoSorted.FlatRowsProportional
      (fun (i : D s) (j : D t) => F.complexEmbedding (L.M o i.val j.val)) x y →
      L.U mk x.val = L.U mk y.val := by
    rintro x y ⟨c, hc, h⟩
    rw [hmk]
    have rp : RowsProportional B.arr (e.symm x) (e.symm y) := ⟨c, hc, fun b => by
      have := h (f b)
      rw [ho] at this
      simpa [arr] using this⟩
    have wx := WN (e.symm x)
    have wy := WN (e.symm y)
    simp only [Equiv.apply_symm_apply] at wx wy
    change unaryW (D s) B.Ψ B.Lv m k x ^ N = unaryW (D s) B.Ψ B.Lv m k y ^ N
    rw [wx, wy, B.v_congr m k rp]
  have Vlive (a : Fin l) (h : rowProfileValue B.arr a n k ≠ 0) : B.V m k a ≠ 0 := by
    intro zero
    apply h
    rw [B.rowProfileValue_eq hN, ← hm', zero, map_zero, mul_zero]
  have Wlive (a : Fin l) (h : rowProfileValue B.arr a n k ≠ 0) : L.U mk (e a).val ≠ 0 := by
    rw [hmk]
    change unaryW (D s) B.Ψ B.Lv m k (e a) ^ N ≠ 0
    rw [WN]
    exact pow_ne_zero _ (Vlive a h)
  obtain ⟨k', hk', hratio⟩ := SymPlGH.TwoSorted.paidZeroFreeBlock_classUnary_rootRatio P F L.M
    L.U D L.Bp L.T o mk s t po pmk zeroFree neutral L.query notHard (e a₁) (e a₂)
    (Wlive a₁ live₁) (Wlive a₂ live₂)
  rw [hmk] at hratio
  change (unaryW (D s) B.Ψ B.Lv m k (e a₁) ^ N / unaryW (D s) B.Ψ B.Lv m k (e a₂) ^ N) ^ k' = 1
    at hratio
  rw [WN, WN, ← div_pow, ← pow_mul] at hratio
  have tor : IsOfFinOrder (B.V m k a₁ / B.V m k a₂) :=
    isOfFinOrder_iff_pow_eq_one.mpr ⟨N * k', Nat.mul_pos Npos hk', hratio⟩
  have VN := hN _ tor
  have hθι (a : Fin l) : F.complexEmbedding (B.θ (e a)) ^ N = 1 := by
    rw [← map_pow, hN _ (B.θ_finOrder a), map_one]
  have key (a : Fin l) : ((F.complexEmbedding (B.θ (e a)))⁻¹ ^ n) ^ N = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, inv_pow, hθι, inv_one, one_pow]
  rw [B.rowProfileValue_eq hN, B.rowProfileValue_eq hN, ← hm', mul_div_mul_comm, mul_pow,
    ← map_div₀, ← map_pow, VN, map_one, mul_one, div_pow, key, key, div_one]

end PolarBlock

section Sorted

open SymPlGH.TwoSorted SymPlGH.Assembly
open PlanarHom.FixedRealRootRestrictions.Bipartite (domains)
open PlanarHom.HomogeneousSourceOrientation (sidePolicies emptyPolicies)

variable {F : ExactFieldPresentation} (Bm : Fin l → Fin r → F.K)

/-- Each symmetric block entry is a root of unity times a nonnegative rational. -/
theorem symmetricBlock_polar
    (specialized : (EdgeProblem.sorted F Bm).Specialized) (x y : Fin (l + r)) :
    ∃ (φ : ℂ) (c : ℚ), IsOfFinOrder φ ∧ 0 ≤ c ∧
      F.complexEmbedding (symmetricBlock Bm x y) = φ * c := by
  have zero : ∃ (φ : ℂ) (c : ℚ), IsOfFinOrder φ ∧ 0 ≤ c ∧
      F.complexEmbedding 0 = φ * c := ⟨1, 0, IsOfFinOrder.one, le_rfl, by simp⟩
  have entry (a : Fin l) (b : Fin r) : ∃ (φ : ℂ) (c : ℚ), IsOfFinOrder φ ∧ 0 ≤ c ∧
      F.complexEmbedding (Bm a b) = φ * c := by
    obtain ⟨φ, c, hφ, hc, h⟩ := specialized a b
    exact ⟨φ, c, hφ, hc.le, h⟩
  refine Fin.addCases (fun a => ?_) (fun b => ?_) x <;>
    refine Fin.addCases (fun a' => ?_) (fun b' => ?_) y
  · rw [symmetricBlock_left_left]; exact zero
  · rw [symmetricBlock_left_right]; exact entry a b'
  · rw [symmetricBlock_right_left]; exact entry a' b
  · rw [symmetricBlock_right_right]; exact zero

/-- Left colours lie in domain zero. -/
theorem mem_blockDomains_left (a : Fin l) (d : Fin 2) :
    Fin.castAdd r a ∈ domains (@colourSide l r) d ↔ d = 0 := by
  simp only [domains, Set.mem_ofPred_eq, colourSide_left]
  fin_cases d <;> simp

/-- Right colours lie in domain one. -/
theorem mem_blockDomains_right (b : Fin r) (d : Fin 2) :
    Fin.natAdd l b ∈ domains (@colourSide l r) d ↔ d = 1 := by
  simp only [domains, Set.mem_ofPred_eq, colourSide_right]
  fin_cases d <;> simp

/-- Every colour lies in one of the two domains. -/
theorem blockDomains_cover (x : Fin (l + r)) (d : Fin 2) :
    x ∈ domains (@colourSide l r) d ∨ x ∈ domains (@colourSide l r) (1 - d) := by
  refine Fin.addCases (fun a => ?_) (fun b => ?_) x <;>
    fin_cases d <;> simp [mem_blockDomains_left, mem_blockDomains_right]

/-- **ProfileNecessity** (Theorem 20.2, necessity of the profile law) on both shores. -/
theorem profileNecessity : ProfileNecessity := by
  intro l r F Bm hl hr zeroFree specialized notHard
  let P₀ := unmarkedPresentation F Bm
  let D := domains (@colourSide l r)
  let M : Fin 1 → Matrix (Fin (l + r)) (Fin (l + r)) F.K := fun _ => symmetricBlock Bm
  let L₀ : PaidLabels P₀.symmetricBlockPresentation F D :=
    ⟨1, M, sidePolicies, 0, Fin.elim0, emptyPolicies, crossTypedPublicFieldFiniteQuery P₀⟩
  have live (a : Fin l) (b : Fin r) : Bm a b ≠ 0 := fun h =>
    zeroFree a b (by simp [EdgeProblem.entry, h])
  have polar := symmetricBlock_polar Bm specialized
  constructor
  · let B : PolarBlock F.complexEmbedding D 0 1 (leftDomainNumbering l r)
        (rightDomainNumbering l r) (symmetricBlock Bm) :=
      { φ := fun x y => Classical.choose (polar x y)
        c := fun x y => Classical.choose (Classical.choose_spec (polar x y))
        finOrder := fun x y => (Classical.choose_spec (Classical.choose_spec (polar x y))).1
        nonneg := fun x y => (Classical.choose_spec (Classical.choose_spec (polar x y))).2.1
        polar := fun x y => (Classical.choose_spec (Classical.choose_spec (polar x y))).2.2
        cover := fun x => blockDomains_cover x 0
        sameShore := by
          intro x y hx hy
          revert hx hy
          refine Fin.addCases (fun a => ?_) (fun b => ?_) x <;>
            refine Fin.addCases (fun a' => ?_) (fun b' => ?_) y <;>
            simp [D, mem_blockDomains_left, mem_blockDomains_right]
        live := fun a b => by
          change symmetricBlock Bm (Fin.castAdd r a) (Fin.natAdd l b) ≠ 0
          rw [symmetricBlock_left_right]
          exact live a b
        cols := hr }
    have law := B.rowProfileLaw L₀ ⟨0, rfl, show (0 : Fin 2) ≠ 1 by decide⟩ notHard
    have arr : B.arr = (EdgeProblem.sorted F Bm).entry := by
      funext a b
      change F.complexEmbedding (symmetricBlock Bm (Fin.castAdd r a) (Fin.natAdd l b)) = _
      rw [symmetricBlock_left_right]
      rfl
    rwa [arr] at law
  · let B : PolarBlock F.complexEmbedding D 1 0 (rightDomainNumbering l r)
        (leftDomainNumbering l r) (symmetricBlock Bm) :=
      { φ := fun x y => Classical.choose (polar x y)
        c := fun x y => Classical.choose (Classical.choose_spec (polar x y))
        finOrder := fun x y => (Classical.choose_spec (Classical.choose_spec (polar x y))).1
        nonneg := fun x y => (Classical.choose_spec (Classical.choose_spec (polar x y))).2.1
        polar := fun x y => (Classical.choose_spec (Classical.choose_spec (polar x y))).2.2
        cover := fun x => blockDomains_cover x 1
        sameShore := by
          intro x y hx hy
          revert hx hy
          refine Fin.addCases (fun a => ?_) (fun b => ?_) x <;>
            refine Fin.addCases (fun a' => ?_) (fun b' => ?_) y <;>
            simp [D, mem_blockDomains_left, mem_blockDomains_right]
        live := fun b a => by
          change symmetricBlock Bm (Fin.natAdd l b) (Fin.castAdd r a) ≠ 0
          rw [symmetricBlock_right_left]
          exact live a b
        cols := hl }
    have law := B.rowProfileLaw L₀ ⟨0, rfl, show (1 : Fin 2) ≠ 0 by decide⟩ notHard
    have arr : B.arr = transposeTable (EdgeProblem.sorted F Bm).entry := by
      funext b a
      change F.complexEmbedding (symmetricBlock Bm (Fin.natAdd l b) (Fin.castAdd r a)) = _
      rw [symmetricBlock_right_left]
      rfl
    rwa [arr] at law

end Sorted

end SymPlGH.Structure.Rectangular
