module

public import SymPlGH.Hardness.Sorted.CutValue

/-!
# Every plane class has cut binaries

Section 27, for the networks of the Ising #CSP theorem: in a plane network over the
members of a plane class, the binary left by cutting a link pairs with a Walsh kernel only
if its Walsh diagonal is a tied product (`CutBinaries C`).

The route: the cut table is the value of the cut map in Walsh coordinates
(`PlaneNet.bval_cut`), so by `SymPlGH.Geometry.boundaryValue_mem` and the Walsh term class
(`walsh_term_class`) it is the Walsh transform of a member `f ∈ C.mem 2`. Its series with the
tied edge of eigenvalues `z` (`walshMem_diag`) is a member `f'` with trace
`2^{-e} Σ_α T(α, α) ∏_i z_{g_i}^{α_i}`. A nonzero pairing at some complex `z` gives one at a
point `z` of the coefficient field with all `z_g ≠ 0` (a nonzero polynomial does not vanish on
the grid of an infinite set). Absorption (`PlaneClass.absorbTrace`) makes the Walsh diagonal
of `f'` a tied product, and dividing by the nonzero weights `∏_i z_{g_i}^{α_i}` gives the tied
product for the cut table.

* `sum_walshL_diag`: `Σ_γ walshL [γ, γ] g = 2^e Σ_x g [x, x]`.
* `exists_grid_pairing`: the grid point.
* `cut_binaries`: **every plane class has cut binaries.**
-/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

noncomputable section

namespace SymPlGH.Hardness.Sorted.Cycles

open PlanarHom
open PlanarHom.Boolean (Cube)
open SymPlGH.IsingProbes SymPlGH.TwoSorted MvPolynomial
open scoped Classical
open PlaneClass

variable {e : ℕ} {G : Type} {group : Fin e → G}

/-- The diagonal sum of the Walsh transform of a binary is `2 ^ e` times its trace. -/
theorem sum_walshL_diag (g : Tensor e) :
    ∑ γ : Cube e, walshL [γ, γ] g = (2 : ℂ) ^ e * ∑ x : Cube e, g [x, x] := by
  simp only [walshL_pair]
  rw [← sum_comm3]
  have h : ∀ x y : Cube e, ∑ γ : Cube e, chr γ x * chr γ y * g [x, y] =
      (if x = y then (2 : ℂ) ^ e else 0) * g [x, y] := fun x y => by
    rw [← sum_chr_mul_chr' x y, Finset.sum_mul]
  simp only [h]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_eq_single x (fun y _ hy => by simp [Ne.symm hy]) (by simp)]
  simp

/-- With nonzero group weights, every tied weight is nonzero. -/
theorem tw_ne_zero (z : G → ℂ) (hz : ∀ i, z (group i) ≠ 0) (α : Cube e) : tw group z α ≠ 0 := by
  refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
  split_ifs
  · exact hz i
  · exact one_ne_zero

/-- A nonzero pairing at a complex point gives one at a point of an infinite set with
nonzero coordinates. -/
theorem exists_grid_pairing (T : Cube e → ℂ) (S : Set ℂ) (hS : S.Infinite) {z₀ : G → ℂ}
    (h₀ : ∑ α, T α * tw group z₀ α ≠ 0) :
    ∃ z : G → ℂ, (∀ g, z g ∈ S) ∧ (∀ i, z (group i) ≠ 0) ∧ ∑ α, T α * tw group z α ≠ 0 := by
  let Pz : MvPolynomial G ℂ := ∑ α, MvPolynomial.C (T α) * ∏ i, (if α i then X (group i) else 1)
  have hev : ∀ z, eval z Pz = ∑ α, T α * tw group z α := fun z => by
    simp only [Pz, map_sum, map_mul, eval_C, map_prod, tw]
    refine Finset.sum_congr rfl fun α _ => ?_
    first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    split_ifs <;> simp
  let Q : MvPolynomial G ℂ := Pz * ∏ i, X (group i)
  have hQ : Q ≠ 0 := by
    refine mul_ne_zero (fun h => h₀ ?_) (Finset.prod_ne_zero_iff.mpr fun i _ => X_ne_zero _)
    rw [← hev, h, map_zero]
  by_contra hno
  push Not at hno
  apply hQ
  refine MvPolynomial.funext_set (fun _ => S) (fun _ => hS) fun z hz => ?_
  have hzS : ∀ g, z g ∈ S := fun g => hz g (Set.mem_univ g)
  simp only [Q, map_mul, map_prod, eval_X, map_zero, hev]
  by_cases hp : ∀ i, z (group i) ≠ 0
  · rw [hno z hzS hp, zero_mul]
  · push Not at hp
    obtain ⟨i, hi⟩ := hp
    rw [Finset.prod_eq_zero (Finset.mem_univ i) hi, mul_zero]

variable {Lk Cn V : Type} [Fintype Lk] [Fintype Cn] [Fintype V] [DecidableEq Lk]

/-- **Every plane class has cut binaries.** -/
theorem cut_binaries (C : PlaneClass group) : CutBinaries C := by
  intro Lk Cn V _ _ _ _ N P A hQ a s hs hz
  obtain ⟨z₀, hz₀⟩ := hz
  set M := Matrix.of (N.cutWalsh group A a s) with hM
  have hpair : ∀ z, walshPairing group (binaryFourier M) z = ∑ α, M α α * tw group z α := by
    intro z
    simp only [walshPairing, binaryFourier_involution, tw]
  have hinf : (C.coeff : Set ℂ).Infinite :=
    Set.infinite_of_injective_forall_mem (f := fun n : ℕ => (n : ℂ)) Nat.cast_injective
      fun n => natCast_mem C.coeff n
  obtain ⟨z, hzS, hz0, hzp⟩ := exists_grid_pairing (group := group) (fun α => M α α) _ hinf
    (z₀ := z₀) (by rw [← hpair]; exact hz₀)
  have cls := walsh_term_class C
  -- the cut table is the transform of a member
  have rows : SymPlGH.Source.Rows.VertexRows (P.cutCode a).rotation
      (P.bRow a :: (P.cutInterior a hQ s).map Prod.fst) := by
    have h := P.cutRows a
    simp only [PlaneNet.cutInterior, List.map_map]
    exact h
  have hW := SymPlGH.Geometry.boundaryValue_mem cls (P.cutCode_isPlanar a) (P.bRow a)
    (P.cutInterior a hQ s) rows (P.cutInterior_mem a hQ s hs)
  have J := cls.juxt hW (walshMem_diag C z hzS)
  have K := cls.contract (m := 1) (k := 1) J
  obtain ⟨f', hf', hF'⟩ := K
  have hbl : (P.bRow a).length = 2 := rfl
  have val : ∀ u v : Cube e, walshL [u, v] f' = N.cutWalsh group A a s v u * tw group z v := by
    intro u v
    rw [← hF' [u, v] rfl]
    simp only [hbl, List.take, List.drop, List.cons_append, List.nil_append]
    rw [Finset.sum_eq_single v]
    · simp only [diagW, List.getD_cons_zero, List.getD_cons_succ, ↓reduceIte]
      rw [PlaneNet.bval_cut]
    · intro γ _ hγ
      simp [diagW, hγ]
    · simp
  -- the trace is the pairing
  have htrace : (binaryOf f').trace =
      ((2 : ℂ) ^ e)⁻¹ * ∑ α, N.cutWalsh group A a s α α * tw group z α := by
    have h := sum_walshL_diag f'
    simp only [val] at h
    rw [h, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ two_ne_zero), one_mul]
    rfl
  have hT := C.absorbTrace hf' (by
    rw [htrace]
    exact mul_ne_zero (inv_ne_zero (pow_ne_zero _ two_ne_zero)) hzp)
  obtain ⟨κ, w, hdiag⟩ := hT
  have entry : ∀ u v : Cube e, ((2 : ℂ) ^ e)⁻¹ * (N.cutWalsh group A a s v u * tw group z v) =
      Matrix.diagonal (fun x => κ * ∏ i, w (group i) (x i)) u v := by
    intro u v
    rw [← hdiag, ← val, walshL_pair_eq_binaryFourier, ← mul_assoc,
      inv_mul_cancel₀ (pow_ne_zero _ two_ne_zero), one_mul]
  refine ⟨(2 : ℂ) ^ e * κ, fun g b => w g b / (if b then z g else 1), ?_⟩
  ext p r
  have h := entry r p
  by_cases hpr : p = r
  · subst hpr
    rw [Matrix.diagonal_apply_eq] at h ⊢
    have htw := tw_ne_zero z hz0 p
    have hq : (2 : ℂ) ^ e ≠ 0 := pow_ne_zero _ two_ne_zero
    have hM' : N.cutWalsh group A a s p p =
        (2 : ℂ) ^ e * κ * (∏ i, w (group i) (p i)) / tw group z p := by
      field_simp
      field_simp at h
      linear_combination h
    rw [hM, Matrix.of_apply, hM', tw, Finset.prod_div_distrib, mul_div_assoc]
  · rw [Matrix.diagonal_apply_ne _ (Ne.symm hpr)] at h
    rw [Matrix.diagonal_apply_ne _ hpr]
    have htw := tw_ne_zero z hz0 p
    rw [hM, Matrix.of_apply]
    have : N.cutWalsh group A a s p r * tw group z p = 0 := by
      have hq : ((2 : ℂ) ^ e)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero _ two_ne_zero)
      exact (mul_eq_zero.mp h).resolve_left hq
    exact (mul_eq_zero.mp this).resolve_right htw

end SymPlGH.Hardness.Sorted.Cycles
