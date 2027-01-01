module

public import SymPlGH.Problem.StrictLaurentFunctional
public import SymPlGH.Problem.CrossGeneratorPhase
public import SymPlGH.Problem.GridSignNormalization

/-!
# Laurent coordinates of a strict Gram cube

The diagonal is one common amplitude. A zero-to-unit edge divided
by that diagonal supplies each free coordinate. The discrepancy
between these generators and the physical gauges has finite order
and stays in the coordinate phases.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH.GHStatement
open PlanarHom.Boolean (Cube unitBit)
open scoped Classical BigOperators

variable {q k d : ℕ} {J : Type} [Fintype J]

/-- A coefficient homomorphism maps every Ising factor in the tensor. -/
theorem map_cubeCoordinateProduct {G U : Type} [CommMonoid G] [CommMonoid U]
    (f : G →* U) (a : Fin d → G) (x y : Cube d) :
    f (cubeCoordinateProduct a x y) = cubeCoordinateProduct (fun j => f (a j)) x y := by
  unfold cubeCoordinateProduct
  rw [map_prod]
  exact Finset.prod_congr rfl (fun j _ => by split_ifs <;> simp)

private theorem cubeProduct_diagonal {K : Type} [CommMonoid K]
    (a : Fin d → K) (x : Cube d) : cubeCoordinateProduct a x x = 1 := by
  simp [cubeCoordinateProduct]

/-- The Ising tensor at a single changed bit reads its factor. -/
theorem cubeProduct_unitBit {K : Type} [CommMonoid K]
    (a : Fin d → K) (j : Fin d) : cubeCoordinateProduct a (fun _ => false) (unitBit j) = a j := by
  unfold cubeCoordinateProduct
  rw [Finset.prod_eq_single j]
  · simp [unitBit]
  · intro i _ different
    simp [unitBit,different]
  · simp

private theorem cubeProduct_root {K : Type} [CommMonoid K]
    (a : Fin d → K) (p : ℕ) (root : ∀ j, a j ^ p = 1) (x y : Cube d) :
    cubeCoordinateProduct a x y ^ p = 1 := by
  unfold cubeCoordinateProduct
  rw [← Finset.prod_pow]
  exact Finset.prod_eq_one (fun j _ => by split_ifs <;> simp [root])

set_option backward.isDefEq.respectTransparency false in
/-- Laurent coordinates derived directly from a strict pure tensor
Gram. The left finite phase in the conclusion is the supplied
physical gauge. A constant torsion phase is absorbed on the right. -/
theorem strict_gram_laurent_chart
    (P : Presentation q q) (live : ∀ x y, P.block x y ≠ 0)
    (data : CrossGeneratorData P J) (coord : Fin q ≃ Fin k × Cube d) (index : Fin k)
    (gauge : Fin q → P.field.Kˣ) (ρ : Fin d → P.field.Kˣ) (scale : P.field.Kˣ)
    (period : ℕ) (periodPos : 0 < period) (gaugeRoot : ∀ x, gauge x ^ period = 1)
    (contracts : ∀ j, ‖P.field.complexEmbedding (ρ j : P.field.K)‖ < 1)
    (reads : ∀ x y, P.block x y =
      ((gauge x / gauge y * scale * cubeCoordinateProduct ρ (coord x).2 (coord y).2 : P.field.Kˣ) : P.field.K)) :
    ∃ (a₀ : J → Multiplicative ℤ) (β : Fin d → J → Multiplicative ℤ) (ℓ : J → ℤ)
      (c₀ : P.field.Kˣ) (κ : Fin d → P.field.Kˣ),
      (∀ j, 0 < laurentAlongWeight ℓ (β j)) ∧ IsOfFinOrder c₀ ∧ (∀ j, IsOfFinOrder (κ j)) ∧
      (∀ x y, data.exponent (crossEntryGroup P live x y) =
        a₀ * cubeCoordinateProduct β (coord x).2 (coord y).2) ∧
      ∀ x y, crossGeneratorPhase P live data x y =
        ((gauge x * (c₀ / gauge y) * cubeCoordinateProduct κ (coord x).2 (coord y).2 : P.field.Kˣ) : P.field.K) := by
  let entry := crossEntryGroup P live
  let V := ghBinaryValueGroup P.symmetricBlockPresentation
  let val : V →* P.field.Kˣ := Subgroup.subtype _
  let phase : V →* P.field.Kˣ := data.phase
  let gen : J → P.field.Kˣ := data.generator
  have factorization (g : V) : val g = phase g * ∏ j, gen j ^ (data.exponent g j).toAdd :=
    data.factorization g
  let basePoint : Fin q := coord.symm (index, fun _ => false)
  let unitPoint (j : Fin d) := coord.symm (index, unitBit j)
  let base := entry basePoint basePoint
  let step (j : Fin d) := entry basePoint (unitPoint j) / base
  let phaseStep (j : Fin d) := gauge basePoint / gauge (unitPoint j)
  have entryVal (x y : Fin q) :
      val (entry x y) = gauge x / gauge y * scale * cubeCoordinateProduct ρ (coord x).2 (coord y).2 :=
    Units.ext ((crossEntryGroup_val P live x y).trans (reads x y))
  have baseCoord : (coord basePoint).2 = fun _ => false := by simp [basePoint]
  have unitCoord (j : Fin d) : (coord (unitPoint j)).2 = unitBit j := by simp [unitPoint]
  have baseVal : val base = scale := by
    simp only [base,entryVal,div_self',one_mul,cubeProduct_diagonal,mul_one]
  have stepVal (j : Fin d) : val (step j) = phaseStep j * ρ j := by
    dsimp only [step]
    rw [map_div,entryVal,baseVal,baseCoord,unitCoord,cubeProduct_unitBit]
    unfold phaseStep
    rw [mul_right_comm _ scale, mul_div_cancel_right]
  have phaseStepRoot (j : Fin d) : phaseStep j ^ period = 1 := by
    simp [phaseStep,div_pow,gaugeRoot]
  let kernel (x y : Fin q) := base * cubeCoordinateProduct step (coord x).2 (coord y).2
  let ratio (x y : Fin q) := entry x y / kernel x y
  let ratioGauge (x y : Fin q) := gauge x / gauge y / cubeCoordinateProduct phaseStep (coord x).2 (coord y).2
  have normalized (x y : Fin q) : val (ratio x y) = ratioGauge x y := by
    simp only [ratio,kernel,ratioGauge,map_div,map_mul,map_cubeCoordinateProduct,entryVal,baseVal,stepVal]
    have factor :
        cubeCoordinateProduct (fun j => phaseStep j * ρ j) (coord x).2 (coord y).2 =
          cubeCoordinateProduct phaseStep (coord x).2 (coord y).2 *
            cubeCoordinateProduct ρ (coord x).2 (coord y).2 := by
      unfold cubeCoordinateProduct
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl (fun j _ => by split_ifs <;> simp)
    rw [factor, ← mul_assoc scale, mul_div_mul_right_eq_div, mul_comm (gauge x / gauge y) scale,mul_div_mul_left_eq_div]
  have ratioTorsion (x y : Fin q) : IsOfFinOrder (ratio x y) := by
    refine isOfFinOrder_iff_pow_eq_one.mpr ⟨period,periodPos,?_⟩
    apply Subtype.ext
    change val (ratio x y ^ period) = val 1
    rw [map_pow,normalized,map_one]
    simp [ratioGauge,div_pow,gaugeRoot,cubeProduct_root _ _ phaseStepRoot]
  have expRatio (x y : Fin q) : data.exponent (ratio x y) = 1 := by
    funext j
    exact ((data.exponent.isOfFinOrder (ratioTorsion x y)).apply j).eq_one'
  have phaseRatio (x y : Fin q) : phase (ratio x y) = ratioGauge x y := by
    have h := factorization (ratio x y)
    rw [expRatio,normalized] at h
    have exponentOne : (1 : Multiplicative ℤ).toAdd = 0 := rfl
    simpa only [Pi.one_apply,exponentOne,zpow_zero,Finset.prod_const_one,mul_one] using h.symm
  let β (j : Fin d) := data.exponent (step j)
  let κ (j : Fin d) : P.field.Kˣ := phase (step j) / phaseStep j
  have low (j : Fin d) : ‖P.field.complexEmbedding (laurentValue data.generator (β j))‖ < 1 := by
    let embed := P.field.complexEmbedding
    have unitNorm (w : P.field.Kˣ) (t : IsOfFinOrder w) :
        ‖embed (w : P.field.K)‖ = 1 := by
      obtain ⟨n,np,npow⟩ := isOfFinOrder_iff_pow_eq_one.mp t
      exact Complex.norm_eq_one_of_pow_eq_one (by
        rw [← map_pow,← Units.val_pow_eq_pow_val,npow,Units.val_one,map_one]) np.ne'
    have h := congrArg (fun (w : P.field.Kˣ) => ‖embed (w : P.field.K)‖) (factorization (step j))
    simp only [stepVal,Units.val_mul,map_mul,norm_mul,Units.coe_prod,Units.val_zpow_eq_zpow_val] at h
    have r : IsOfFinOrder (phaseStep j) :=
      isOfFinOrder_iff_pow_eq_one.mpr ⟨period,periodPos,phaseStepRoot j⟩
    rw [unitNorm _ r,one_mul,unitNorm (phase (step j)) (data.phase_finiteOrder (step j)),one_mul] at h
    have exactNorm : ‖embed (ρ j : P.field.K)‖ = ‖embed (laurentValue gen (β j))‖ := h
    exact exactNorm ▸ contracts j
  obtain ⟨ℓ,positive⟩ := exists_intLaurentFunctional_of_strictNorms P.field.complexEmbedding
    data.generator β low
  refine ⟨data.exponent base,β,ℓ,data.phase base,κ,positive,data.phase_finiteOrder base,?_,?_,?_⟩
  · intro j
    have t : IsOfFinOrder (phase (step j)) := data.phase_finiteOrder (step j)
    obtain ⟨n,np,nroot⟩ := isOfFinOrder_iff_pow_eq_one.mp t
    refine isOfFinOrder_iff_pow_eq_one.mpr ⟨n*period,Nat.mul_pos np periodPos,?_⟩
    dsimp only [κ]
    rw [div_pow, pow_mul, nroot,one_pow,Nat.mul_comm n period,pow_mul,phaseStepRoot,one_pow,div_self']
  · intro x y
    have h := expRatio x y
    simp only [ratio,kernel,map_div,map_mul,map_cubeCoordinateProduct] at h
    exact div_eq_one.mp h
  · intro x y
    have reconstruct : entry x y = ratio x y * kernel x y := by simp [ratio]
    change ((phase (entry x y) : P.field.Kˣ) : P.field.K) = _
    rw [reconstruct]
    simp only [kernel,map_mul,map_cubeCoordinateProduct,phaseRatio,ratioGauge]
    have factor :
        cubeCoordinateProduct κ (coord x).2 (coord y).2 =
          cubeCoordinateProduct (fun i => phase (step i)) (coord x).2 (coord y).2 /
            cubeCoordinateProduct phaseStep (coord x).2 (coord y).2 := by
      unfold cubeCoordinateProduct
      rw [← Finset.prod_div_distrib]
      exact Finset.prod_congr rfl (fun j _ => by split_ifs <;> simp [κ])
    rw [factor]
    apply congrArg Units.val
    simp only [div_eq_mul_inv]
    ac_rfl

end SymPlGH.TwoSorted
