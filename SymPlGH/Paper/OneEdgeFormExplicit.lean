module

public import SymPlGH.Hardness.Sorted.PolynomialsCycle

/-!
# The one-edge form of a network polynomial, explicitly (Lemma 27.7(i))

Lemma 27.7(i) of the paper: for an edge `a` of a plane network whose constraints are in general
position, the network polynomial `Z` satisfies

  `C ^ (e - 1) * Z = ∏_g (C + D_g z_{a g}) ^ (e_g)`,

where `C` is `Z` with the parameters of `a` set to zero, `D_g` is `1 / e_g` times the partial
derivative of `Z` in `z_{a g}` with the parameters of `a` set to zero, `e_g` is the number of
bits in the group `g` and `e` the number of bits. The library proves the one-edge form with an
unnamed denominator (`Cycles.Net.oneEdgeForm`); here the denominator and the factors are the
explicit polynomials above.

* `zeroAt a`: setting the parameters of the edge `a` to zero.
* `edgeSlope group a Z g`: the polynomial `D_g`.
* `pow_mul_eq_prod_of_pointwise`: the identity from its pointwise shape (at every point of an
  infinite set of values, `Z` restricted to the parameters of `a` is a constant times a product
  of factors of degree one, one for each bit), when `C ≠ 0`.
* `oneEdge_explicit`: the identity for the polynomial of every plane network over a
  class with cut binaries, whose constraints are normalized.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.OneEdgeExplicit

open MvPolynomial SymPlGH.Hardness.Sorted

section Pointwise

variable {d : ℕ} {G : Type} (group : Fin d → G) {E : Type} [DecidableEq E] [Fintype G]
  [DecidableEq G]

/-- Setting the parameters of the edge `a` to zero. -/
def zeroAt (a : E) : MvPolynomial (E × G) ℂ →ₐ[ℂ] MvPolynomial (E × G) ℂ :=
  aeval fun v => if v.1 = a then 0 else X v

/-- The coefficient `D_g = (1 / e_g) ∂Z/∂z_{a g} |_{z_a = 0}` of Lemma 27.7(i). -/
def edgeSlope (a : E) (Z : MvPolynomial (E × G) ℂ) (g : G) : MvPolynomial (E × G) ℂ :=
  MvPolynomial.C ((fiberCount group g : ℂ)⁻¹) * zeroAt a (pderiv (a, g) Z)

omit [Fintype G] [DecidableEq G] in
theorem eval_zeroAt (a : E) (y : E × G → ℂ) (p : MvPolynomial (E × G) ℂ) :
    eval y (zeroAt a p) = eval (fun v => if v.1 = a then 0 else y v) p := by
  rw [zeroAt, eval_aeval_general]
  exact congrArg (fun f => eval f p) (funext fun v => by by_cases h : v.1 = a <;> simp [h])

omit [Fintype G] in
theorem fiberCount_ne_zero (i : Fin d) : (fiberCount group (group i) : ℂ) ≠ 0 := by
  have : 0 < fiberCount group (group i) :=
    Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  exact_mod_cast this.ne'

/-- **The explicit one-edge form from its pointwise shape.** If at every point with coordinates
in an infinite set the restriction of `Z` to the parameters of `a` is a constant times a
product `∏_i (w₀(g_i) + w₁(g_i) z_{a g_i})`, and `C = Z |_{z_a = 0}` is not zero, then
`C ^ (d - 1) Z = ∏_g (C + D_g z_{a g}) ^ (e_g)`. -/
theorem pow_mul_eq_prod_of_pointwise (hd : 0 < d) (Z : MvPolynomial (E × G) ℂ) (a : E)
    (hC : zeroAt a Z ≠ 0) (T : Set ℂ) (hT : T.Infinite)
    (point : ∀ x : E × G → ℂ, (∀ v, x v ∈ T) → ∃ (κ : ℂ) (w₀ w₁ : G → ℂ), restrictAt a x Z =
      MvPolynomial.C κ * ∏ i, (MvPolynomial.C (w₀ (group i)) +
        MvPolynomial.C (w₁ (group i)) * X (a, group i))) :
    zeroAt a Z ^ (d - 1) * Z =
      ∏ g, (zeroAt a Z + edgeSlope group a Z g * X (a, g)) ^ fiberCount group g := by
  apply mul_left_cancel₀ hC
  apply MvPolynomial.funext_set (fun _ => T) (fun _ => hT)
  intro y hyT
  obtain ⟨κ, w₀, w₁, hy⟩ := point y fun v => hyT v (Set.mem_univ v)
  let y₀ : E × G → ℂ := fun v => if v.1 = a then 0 else y v
  have readAt (u : E × G → ℂ) (hu : ∀ v, v.1 ≠ a → u v = y v) :
      eval u Z = κ * ∏ i, (w₀ (group i) + w₁ (group i) * u (a, group i)) := by
    have := congrArg (eval u) hy
    rw [eval_restrictAt] at this
    have hfun : (fun v : E × G => if v.1 = a then u v else y v) = u :=
      funext fun v => by by_cases h : v.1 = a <;> simp [h, hu v]
    rw [hfun] at this
    rw [this]
    simp
  have evZ : eval y Z = κ * ∏ i, (w₀ (group i) + w₁ (group i) * y (a, group i)) :=
    readAt y fun _ _ => rfl
  have evC : eval y (zeroAt a Z) = κ * ∏ i, w₀ (group i) := by
    rw [eval_zeroAt, readAt y₀ fun v hv => by simp [y₀, hv]]
    simp [y₀]
  have evD (g : G) : eval y (zeroAt a (pderiv (a, g) Z)) =
      κ * ∑ i, (if group i = g then w₁ g else 0) *
        ∏ j ∈ Finset.univ.erase i, w₀ (group j) := by
    rw [eval_zeroAt]
    have h1 := congrArg (eval y₀) (congrArg (pderiv (a, g)) hy)
    rw [← restrictAt_pderiv, eval_restrictAt] at h1
    have hfun : (fun v : E × G => if v.1 = a then y₀ v else y v) = y₀ :=
      funext fun v => by by_cases h : v.1 = a <;> simp [y₀, h]
    rw [hfun] at h1
    rw [show (fun v : E × G => if v.1 = a then 0 else y v) = y₀ from rfl, h1, pderiv_C_mul,
      map_mul, eval_C, eval_pderiv_prod]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    · rw [Derivation.map_add, pderiv_C, zero_add, pderiv_C_mul, pderiv_X, map_mul, eval_C]
      by_cases hg : group i = g
      · subst hg; simp
      · have : (a, group i) ≠ (a, g) := fun h => hg (Prod.ext_iff.mp h).2
        simp [this, hg]
    · refine Finset.prod_congr rfl fun j _ => ?_
      simp [y₀]
  rw [map_mul, map_mul, map_mul, map_pow, map_prod, evC]
  by_cases hc0 : κ * ∏ i, w₀ (group i) = 0
  · rw [hc0, zero_mul, zero_mul]
  -- the constant and every `w₀` are nonzero
  have hκ : κ ≠ 0 := fun h => hc0 (by rw [h, zero_mul])
  have hP : ∏ i, w₀ (group i) ≠ 0 := fun h => hc0 (by rw [h, mul_zero])
  have hw (i : Fin d) : w₀ (group i) ≠ 0 :=
    (Finset.prod_ne_zero_iff.mp hP) i (Finset.mem_univ i)
  have factor (i : Fin d) :
      eval y (zeroAt a Z + edgeSlope group a Z (group i) * X (a, group i)) =
        (κ * ∏ j, w₀ (group j)) / w₀ (group i) *
          (w₀ (group i) + w₁ (group i) * y (a, group i)) := by
    have hsum : ∑ i', (if group i' = group i then w₁ (group i) else 0) *
        ∏ j ∈ Finset.univ.erase i', w₀ (group j) =
        (fiberCount group (group i) : ℂ) * w₁ (group i) *
          ((∏ j, w₀ (group j)) / w₀ (group i)) := by
      rw [Finset.sum_congr rfl fun i' _ => show (if group i' = group i then w₁ (group i) else 0) *
          ∏ j ∈ Finset.univ.erase i', w₀ (group j) = if group i' = group i then
            w₁ (group i) * ((∏ j, w₀ (group j)) / w₀ (group i)) else 0 by
        split_ifs with hgi
        · congr 1
          rw [eq_div_iff (hw i), ← hgi, mul_comm]
          exact Finset.mul_prod_erase Finset.univ (fun j => w₀ (group j)) (Finset.mem_univ i')
        · exact zero_mul _]
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
        ← mul_assoc]
      rfl
    simp only [edgeSlope, map_add, map_mul, eval_C, eval_X, evD, hsum, evC]
    have hm := fiberCount_ne_zero group i
    have hwi := hw i
    field_simp
  simp_rw [map_pow]
  rw [prod_pow_fiberCount group
    (fun g => eval y (zeroAt a Z + edgeSlope group a Z g * X (a, g)))]
  simp_rw [factor]
  rw [Finset.prod_mul_distrib, evZ, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  field_simp
  ring

end Pointwise

section Network

open PlanarHom.Boolean SymPlGH.IsingProbes SymPlGH.TwoSorted SymPlGH.Hardness.Sorted.Cycles
open scoped BigOperators Classical

variable {e : ℕ} {G : Type} {group : Fin e → G}
variable {Lk Cn V : Type} [Fintype Lk] [Fintype Cn] [Fintype V]
variable (N : Net Lk Cn V) [DecidableEq Lk]

/-- **Lemma 27.7(i), explicit form.** Let `Z` be the polynomial of a plane network over a class
with cut binaries, whose constraints are normalized Walsh transforms of members of the class, and
let `a` be an edge. With `C = Z |_{z_a = 0}` and `D_g = (1 / e_g) ∂Z/∂z_{a g} |_{z_a = 0}`,

  `C ^ (e - 1) * Z = ∏_g (C + D_g z_{a g}) ^ (e_g)`,

and `C ≠ 0`, its constant term being `1`. -/
theorem oneEdge_explicit [Fintype G] {K : PlaneClass group} (P : PlaneNet N)
    (A : (c : Cn) → (Fin (N.ar c) → Cube e) → ℂ)
    (hQ : ∀ c, ∃ Q ∈ K.mem (N.ar c), A c = fun α => walshL (List.ofFn α) Q)
    (hA : ∀ c, NormalFn group (N.ar c) (A c)) (hcut : CutBinaries K) (he : 0 < e) (a : Lk) :
    constantCoeff (zeroAt a (N.Z group A)) = 1 ∧
      zeroAt a (N.Z group A) ^ (e - 1) * N.Z group A =
        ∏ g, (zeroAt a (N.Z group A) + edgeSlope group a (N.Z group A) g * X (a, g)) ^
          fiberCount group g := by
  have h1 : constantCoeff (N.Z group A) = 1 := N.constantCoeff_Z hA
  have hC1 : constantCoeff (zeroAt a (N.Z group A)) = 1 := by
    rw [← eval_zero, eval_zeroAt, ← h1, ← eval_zero]
    exact congrArg (fun f => eval f (N.Z group A)) (funext fun v => by
      by_cases h : v.1 = a <;> simp [h])
  refine ⟨hC1, ?_⟩
  have hC : zeroAt a (N.Z group A) ≠ 0 := fun h => by
    rw [h, map_zero] at hC1
    exact zero_ne_one hC1
  have hinf : (K.coeff : Set ℂ).Infinite :=
    Set.infinite_of_injective_forall_mem (f := fun n : ℕ => (n : ℂ)) Nat.cast_injective
      fun n => natCast_mem K.coeff n
  refine pow_mul_eq_prod_of_pointwise group he _ a hC _ hinf fun x hxS => ?_
  by_cases hz : ∀ z, walshPairing group (binaryFourier (Matrix.of (N.cutWalsh group A a x))) z = 0
  · refine ⟨0, 0, 0, MvPolynomial.funext fun y => ?_⟩
    rw [N.eval_restrictAt_Z, hz]
    simp
  · push Not at hz
    obtain ⟨κ, w, hw⟩ := hcut N P A hQ a x hxS hz
    rw [← binaryFourier_involution (Matrix.of (N.cutWalsh group A a x))] at hw
    refine ⟨κ, fun g => w g false, fun g => w g true, MvPolynomial.funext fun y => ?_⟩
    rw [N.eval_restrictAt_Z, walshPairing_of_tied group hw]
    simp [map_prod]

end Network

end SymPlGH.Paper.OneEdgeExplicit
