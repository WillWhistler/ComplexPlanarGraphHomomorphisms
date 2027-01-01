module

public import SymPlGH.Hardness.Ordinary.GradedLines
public import SymPlGH.FiniteType.ReturnOrdinary

/-!
# The class matrix of an actual pump is singular

Corollary 31.5 (an invertible class matrix `X` of an even pump
would have two proportional positive powers, so every positive eigenvalue would have the same `m`th
power, contrary to the pump condition), for the actual pumps of `HasActualPump`.

An exact-degree table is an even actual binary (`exactTable_mem_lib`).
If its class matrix were invertible, its powers would be invertible even
class matrices, hence on finitely many lines; a power would be scalar,
so `N^{m+1}` would be a multiple of `N` and the positive eigenvalues of
the pump would coincide.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Ordinary

open SymPlGH.Assembly SymPlGH.FiniteType PlanarCounting.Statement SymPlGH.GHStatement SymPlGH
  PlanarHom SymPlGH.TwoSorted
open scoped BigOperators Matrix ComplexOrder

variable {q : ℕ} {P : Presentation q} {L : OrdLift P}

attribute [local instance] field_charZero

/-- An exact-degree table at the period is an even actual binary. -/
theorem exactTable_mem_lib {t : Matrix (Fin q) (Fin q) P.field.K}
    (ht : t ∈ ordinaryExactTables (edge P) L.period) : t ∈ Lib P L 0 0 := by
  have tw := ordinary_exact_twinConstant (M := edge P) L ht
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨V, E, _, _, G, ⟨D⟩, -, -, rfl⟩ := ht
    let A := Gad.ofOrdered G D
    refine ⟨A.I, A.E, inferInstance, inferInstance, A.G, A.plane, fun _ => edge P,
      fun _ => rfl, 1, ?_⟩
    ext x y
    rw [Units.val_one, one_smul, TwoTerminal.coloredSignature_const]
    exact (Gad.ofOrdered_sig G D (edge P) x y).symm
  · intro x x' z hx
    have := tw x x' z z hx rfl
    simpa using this
  · intro z y y' hy
    have := tw z z y y' rfl hy
    simpa using this

/-- Every positive power of an even library binary lies in the even library. -/
theorem pow_mem_lib {T : Matrix (Fin q) (Fin q) P.field.K} (hT : T ∈ Lib P L 0 0) :
    ∀ n : ℕ, T ^ (n + 1) ∈ Lib P L 0 0
  | 0 => by simpa using hT
  | n + 1 => by rw [pow_succ]; exact lib_mul (pow_mem_lib hT n) hT

/-- The class matrix of `T ^ (n + 1)` is `r ^ n` times the `(n + 1)`-st power of the class matrix
    of `T`, where `r` is the row-class size. -/
theorem res_pow {T : Matrix (Fin q) (Fin q) P.field.K} (hT : T ∈ Lib P L 0 0) :
    ∀ n : ℕ, res P L (T ^ (n + 1)) = ((L.rowSize : P.field.K) ^ n) • res P L T ^ (n + 1)
  | 0 => by simp
  | n + 1 => by
    rw [pow_succ, res_mul (b := 0) (c := 0) (by simp) (pow_mem_lib hT n).2.2 hT.2.1, res_pow hT n,
      Matrix.smul_mul, smul_smul, ← pow_succ, ← pow_succ']

/-- A real symmetric matrix `N` with `(N : ℂ)^{m+1} = e N` has `λ^m = e` at
every nonzero eigenvalue. -/
theorem eigen_pow_of_pow_succ {X : Type} [Fintype X] [DecidableEq X] {N : Matrix X X ℝ}
    (hN : N.IsHermitian) {m : ℕ} {e : ℂ}
    (h : (N.map Complex.ofRealHom) ^ (m + 1) = e • N.map Complex.ofRealHom) (i : X)
    (hi : hN.eigenvalues i ≠ 0) : ((hN.eigenvalues i : ℝ) : ℂ) ^ m = e := by
  let v : X → ℝ := ⇑(hN.eigenvectorBasis i)
  have hv : N *ᵥ v = hN.eigenvalues i • v := hN.mulVec_eigenvectorBasis i
  let w : X → ℂ := Complex.ofRealHom ∘ v
  have hw : (N.map Complex.ofRealHom) *ᵥ w = ((hN.eigenvalues i : ℝ) : ℂ) • w := by
    funext x
    rw [← RingHom.map_mulVec, hv]
    simp [w]
  have hwp : ∀ n : ℕ, ((N.map Complex.ofRealHom) ^ n) *ᵥ w = ((hN.eigenvalues i : ℝ) : ℂ) ^ n • w := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hw, smul_smul, pow_succ]
  have hvne : v ≠ 0 := by
    intro h0
    apply (hN.eigenvectorBasis).orthonormal.ne_zero i
    ext x
    exact congrFun h0 x
  obtain ⟨x, hx⟩ := Function.ne_iff.mp hvne
  have hwx : w x ≠ 0 := by simpa [w] using hx
  have e1 := congrFun (hwp (m + 1)) x
  rw [h, Matrix.smul_mulVec, hw] at e1
  simp only [Pi.smul_apply, smul_eq_mul] at e1
  have hl : ((hN.eigenvalues i : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hi
  have e2 : ((hN.eigenvalues i : ℝ) : ℂ) ^ m * (((hN.eigenvalues i : ℝ) : ℂ) * w x) =
      e * (((hN.eigenvalues i : ℝ) : ℂ) * w x) := by
    rw [← mul_assoc, ← pow_succ]
    linear_combination -e1
  exact mul_right_cancel₀ (mul_ne_zero hl hwx) e2

/-- **(Corollary 31.5)**: the class matrix of an actual pump at the period
is singular, given that the even class matrices lie in a `J`-flat set
Corollary 31.5. -/
theorem res_not_isUnit_of_pump (hdiag : ∀ a, L.core a a = 1) {Z} (hZ : EvenInFlat (L := L) Z)
    {t : Matrix (Fin q) (Fin q) P.field.K} (ht : t ∈ ordinaryExactTables (edge P) L.period)
    {N : Matrix (Fin q) (Fin q) ℝ} {c : ℂ} (hc : c ≠ 0) (hN : IsPump N)
    (htN : t.map P.field.complexEmbedding = c • N.map Complex.ofRealHom) :
    ¬ IsUnit (res P L t) := by
  intro hunit
  have htl := exactTable_mem_lib ht
  have ht0 : (L.rowSize : P.field.K) ≠ 0 :=
    Nat.cast_ne_zero.mpr L.rowSize_pos.ne'
  obtain ⟨F, hF⟩ := evenMonoid_finite_lines hdiag hZ
  have hpow : ∀ k : ℕ, ∃ G ∈ F, res P L t ^ (k + 1) ∈ scalarLine G := by
    intro k
    apply hF
    · refine ⟨t ^ (k + 1), pow_mem_lib htl k, ((L.rowSize : P.field.K) ^ k)⁻¹, ?_⟩
      rw [res_pow htl k, smul_smul, inv_mul_cancel₀ (pow_ne_zero _ ht0), one_smul]
    · exact hunit.pow _
  obtain ⟨m, hm, d, hd⟩ := exists_pow_eq_smul_one hunit F hpow
  -- `t^{m+1} = t^m d t` on physical colours
  have hres : res P L (t ^ (m + 1)) = ((L.rowSize : P.field.K) ^ m * d) • res P L t := by
    rw [res_pow htl m, pow_succ, hd, Matrix.smul_mul, Matrix.one_mul, smul_smul]
  have hphys : t ^ (m + 1) = ((L.rowSize : P.field.K) ^ m * d) • t := by
    have hp := pow_mem_lib htl m
    ext x y
    rw [eq_res_of_even hp.2.1 hp.2.2 x y, hres, Matrix.smul_apply, Matrix.smul_apply,
      ← eq_res_of_even htl.2.1 htl.2.2 x y]
  -- transfer to the pump
  obtain ⟨-, psd, i, j, hi, hj, hij⟩ := hN
  set k : P.field.K := (L.rowSize : P.field.K) ^ m * d
  have h1 : (t.map P.field.complexEmbedding) ^ (m + 1) =
      P.field.complexEmbedding k • t.map P.field.complexEmbedding := by
    rw [← Matrix.map_pow, hphys]
    ext a b
    simp
  rw [htN, smul_pow] at h1
  have hcm : c ^ (m + 1) ≠ 0 := pow_ne_zero _ hc
  have hNe : (N.map Complex.ofRealHom) ^ (m + 1) =
      (P.field.complexEmbedding k / c ^ m) • N.map Complex.ofRealHom := by
    calc (N.map Complex.ofRealHom) ^ (m + 1)
        = (c ^ (m + 1))⁻¹ • (c ^ (m + 1) • (N.map Complex.ofRealHom) ^ (m + 1)) := by
          rw [smul_smul, inv_mul_cancel₀ hcm, one_smul]
      _ = (c ^ (m + 1))⁻¹ • (P.field.complexEmbedding k • c • N.map Complex.ofRealHom) := by
          rw [h1]
      _ = _ := by
          rw [smul_smul, smul_smul]
          first | refine congrArg (fun t => t • _) ?_ | congr 1
          field_simp
          ring
  have ei := eigen_pow_of_pow_succ psd.isHermitian hNe i hi.ne'
  have ej := eigen_pow_of_pow_succ psd.isHermitian hNe j hj.ne'
  have e' : (psd.isHermitian.eigenvalues i) ^ m = (psd.isHermitian.eigenvalues j) ^ m := by
    exact_mod_cast ei.trans ej.symm
  exact hij ((pow_left_inj₀ hi.le hj.le hm.ne').mp e')

end SymPlGH.Hardness.Ordinary
