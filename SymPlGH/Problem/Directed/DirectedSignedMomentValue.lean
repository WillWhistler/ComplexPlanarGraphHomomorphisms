module

public import SymPlGH.Problem.Directed.DirectedTwinPathFiniteQuery

/-!
# Signed twin moments on opposite directed powers

A pair of positive directed powers has one internal twin sum. Its
degree is the second power minus the first. On the diagonal the
symmetric kernel uses their sum while the endpoint phase uses the
opposite signed degree.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarHom
open PlanarHom.PrescribedDomains
open PlanarHom.FixedRealRootRestrictions
open PlanarHom.Boolean (Cube)
open SymPlGH.TypedIncidence
open scoped BigOperators Classical

variable {d l r : ℕ} {A Y K : Type} [Fintype A] [Fintype Y] [Field K]

/-- Sum the effective twin phases in a fixed cube fibre at an integer
degree. Negative degrees use exact inverses in the field. -/
def signedTwinMoment (left : Fin l ≃ Cube d × A) (a : Fin l → K)
    (degree : ℤ) (x : Cube d) : K :=
  ∑ b : A, a (left.symm (x, b)) ^ degree

/-- The negated signed twin moment is the conjugate. -/
theorem signedTwinMoment_neg_eq_conj
    (left : Fin l ≃ Cube d × A) (a : Fin l → K)
    (conj : K →+* K) (inverse : ∀ i, conj (a i) = (a i)⁻¹)
    (degree : ℤ) (x : Cube d) :
    signedTwinMoment left a (-degree) x = conj (signedTwinMoment left a degree x) := by
  unfold signedTwinMoment
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [map_zpow₀, inverse, inv_zpow, zpow_neg]

omit [Fintype A] in
private theorem directedTwinCrossTable_gauge
    (left : Fin l ≃ Cube d × A) (a : Fin l → K) (g : Cube d → K)
    (Ψ V H : Cube d → Cube d → K)
    (dephased : ∀ x y, Ψ x y / Ψ y y = g x / g y * H x y)
    (m : ℕ) (i j : Fin l) :
    let a' := fun i => a i * g (left i).1
    directedTwinCrossTable (r := r) (Y := Y) (fun i => (left i).1) a Ψ V m
        (Fin.castAdd r i) (Fin.castAdd r j) =
      (Fintype.card Y : K) * (a' i ^ m) * (a' j ^ m)⁻¹ *
        (H (left i).1 (left j).1 * V (left i).1 (left j).1) ^ m := by
  dsimp only
  simp only [directedTwinCrossTable, leftShoreTable, Fin.addCases_left, dephased,
    div_eq_mul_inv, mul_pow, mul_inv_rev, inv_pow]
  ring

/-- The two directed labels evaluate to the signed effective moment
with the indicated private and endpoint colour roles. -/
theorem directedTwinCrossPath_signedMoment
    (left : Fin l ≃ Cube d × A) (a : Fin l → K) (g : Cube d → K)
    (aLive : ∀ i, a i ≠ 0) (gLive : ∀ x, g x ≠ 0)
    (Ψ V H : Cube d → Cube d → K)
    (dephased : ∀ x y, Ψ x y / Ψ y y = g x / g y * H x y)
    (m n : ℕ) (i j : Fin l) :
    let a' := fun i => a i * g (left i).1
    let F := fun m => directedTwinCrossTable (r := r) (Y := Y) (fun i => (left i).1) a Ψ V m
    let K₀ := fun x y => H x y * V x y
    restrictedPoweredPathTable (F m) (F n) (crossDomains l r 0) 1 1
        (Fin.castAdd r i) (Fin.castAdd r j) =
      (Fintype.card Y : K)^2 * (a' i ^ m) * (a' j ^ n)⁻¹ *
        ∑ x : Cube d, signedTwinMoment left a' ((n : ℤ) - m) x *
          (K₀ (left i).1 x ^ m * K₀ x (left j).1 ^ n) := by
  let a' := fun i => a i * g (left i).1
  let F := fun k => directedTwinCrossTable (r := r) (Y := Y) (fun i => (left i).1) a Ψ V k
  let K₀ := fun x y => H x y * V x y
  let summand := fun v : Fin (l + r) =>
    indicator (crossDomains l r 0) v * (F m (Fin.castAdd r i) v * F n v (Fin.castAdd r j))
  let prefactor := (Fintype.card Y : K)^2 * (a' i ^ m) * (a' j ^ n)⁻¹
  simp only [restrictedPoweredPathTable, pow_one]
  change (∑ v, summand v) = prefactor * ∑ x : Cube d,
    signedTwinMoment left a' ((n : ℤ) - m) x * (K₀ (left i).1 x ^ m * K₀ x (left j).1 ^ n)
  rw [Fintype.sum_equiv (finSumFinEquiv (m := l) (n := r)).symm
    summand (summand ∘ finSumFinEquiv) (by simp), Fintype.sum_sum_type]
  let inner (v : Fin l) :=
    a' v ^ ((n : ℤ) - m) * (K₀ (left i).1 (left v).1 ^ m * K₀ (left v).1 (left j).1 ^ n)
  have rightZero : (∑ v : Fin r, (summand ∘ finSumFinEquiv) (Sum.inr v)) = 0 := by
    simp [summand, crossDomains, Bipartite.domains, indicator]
  rw [rightZero, add_zero]
  calc
    _ = ∑ v : Fin l, prefactor * inner v := by
      apply Finset.sum_congr rfl
      intro v _
      change summand (Fin.castAdd r v) = _
      have av : a' v ≠ 0 := mul_ne_zero (aLive v) (gLive (left v).1)
      have leftTag : indicator (crossDomains l r 0) (Fin.castAdd r v) = (1 : K) := by
        simp [indicator, crossDomains, Bipartite.domains]
      simp only [summand, leftTag, one_mul]
      change F m (Fin.castAdd r i) (Fin.castAdd r v) *
        F n (Fin.castAdd r v) (Fin.castAdd r j) = _
      unfold F
      rw [directedTwinCrossTable_gauge (r := r) (Y := Y) left a g Ψ V H dephased m i v,
        directedTwinCrossTable_gauge (r := r) (Y := Y) left a g Ψ V H dephased n v j]
      dsimp [inner, prefactor]
      rw [zpow_natCast_sub_natCast₀ av]
      simp only [div_eq_mul_inv, K₀, a']
      ring
    _ = _ := by
      rw [← Finset.mul_sum]
      first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | refine congrArg (fun t => t * _) ?_ | congr 1
      rw [Fintype.sum_equiv left _ (fun p => inner (left.symm p)) (by simp), Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro x _
      simp [inner, signedTwinMoment, Finset.sum_mul]

end SymPlGH.TwoSorted
