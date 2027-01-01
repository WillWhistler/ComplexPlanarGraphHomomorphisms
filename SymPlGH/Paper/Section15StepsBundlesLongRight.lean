module

public import SymPlGH.Paper.Section15StepsBundlesTailRight
public import SymPlGH.Paper.Section15StepsLiftsBalance

/-!
# Section 15.11, group D10: the further lists act on the lift over the longer lists from the right by their product

Lemma 15.56: on the lift over `𝒩' = 𝒩 ⊗ ℛ`, constructed on the range of `i' = J (i ⊗ 1)` (`longLift`, `J = longEmbed`),
an element of `ℛ` acts from the right by its product on the factor `ℛ`.

* `frameMul_adjoint_listRight`: the coproduct of the list algebra is a map of right modules, `(1 ⊗ R_ρ) m^* = m^* R_ρ`.
* `longEmbed_right`: `J` carries `1 ⊗ R_ρ` on `X^♮ ⊗ ℛ` to the right action of `1 ⊗ ρ` on `M'`.
* `longLift_r_tail`: **`r(1 ⊗ ρ) = 1 ⊗ R_ρ`** on `X^♮ × ℛ`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Opened
  SymPlGH.Evaluation.Odd.Structure
open scoped Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Coproduct

variable (F : CodeFamily Bool) {P : ℕ} (t : Fin P → Bool)

/-- **The coproduct of the list algebra is a map of right modules**: `m^* R_ρ = (1 ⊗ R_ρ) m^*`. -/
theorem frameMul_adjoint_listRight (ρ : F.Tup t → ℂ) :
    ((1 : Matrix (F.Tup t) (F.Tup t) ℂ) ⊗ₖ listRight F t ρ) * (F.frameMul t)ᴴ =
      (F.frameMul t)ᴴ * listRight F t ρ := by
  ext ⟨a, b⟩ c
  have key : ∀ y, ∑ b', F.frameMul t b (b', y) * star (F.frameMul t c (a, b')) =
      ∑ c', star (F.frameMul t c' (a, b)) * F.frameMul t c' (c, y) := by
    intro y
    have e := congrArg star (frameMul_frobenius F t c y a b)
    simp only [star_sum, star_mul', star_star] at e
    refine (Finset.sum_congr rfl fun b' _ => mul_comm _ _).trans (e.trans ?_)
    exact Finset.sum_congr rfl fun c' _ => mul_comm _ _
  have lhs : (((1 : Matrix (F.Tup t) (F.Tup t) ℂ) ⊗ₖ listRight F t ρ) * (F.frameMul t)ᴴ) (a, b) c =
      ∑ y, (∑ b', F.frameMul t b (b', y) * star (F.frameMul t c (a, b'))) * ρ y := by
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply, conjTranspose_apply, listRight,
      rightMulM, of_apply, ite_mul, one_mul, zero_mul]
    simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun b' _ => by ring
  have rhs : ((F.frameMul t)ᴴ * listRight F t ρ) (a, b) c =
      ∑ y, (∑ c', star (F.frameMul t c' (a, b)) * F.frameMul t c' (c, y)) * ρ y := by
    simp only [Matrix.mul_apply, conjTranspose_apply, listRight, rightMulM, of_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun c' _ => by ring
  rw [lhs, rhs]
  exact Finset.sum_congr rfl fun y _ => by rw [key]

end Coproduct

section EmbedRight

variable (F : CodeFamily Bool) {P : ℕ} (t : Fin P → Bool)
  {Xo Hh Mm Hh' Mm' : Type} [Fintype Xo] [DecidableEq Xo] [Fintype Hh] [DecidableEq Hh] [Fintype Mm] [DecidableEq Mm]
  [Fintype Hh'] [DecidableEq Hh'] [Fintype Mm'] [DecidableEq Mm']

/-- **`J` carries the product of `ℛ` from the right on `X^♮ ⊗ ℛ` to its right action on `M'`.** -/
theorem longEmbed_right (qXM : Matrix (F.Tup t × (Xo × Mm)) ((Xo × Mm) × F.Tup t) ℂ)
    (Γh : Matrix (Hh × F.Tup t) Hh' ℂ) (Γm : Matrix (Mm × F.Tup t) Mm' ℂ) (Rm : Matrix Mm' Mm' ℂ) (ρ : F.Tup t → ℂ)
    (hm : Γm * Rm = ((1 : Matrix Mm Mm ℂ) ⊗ₖ listRight F t ρ) * Γm) (hmu : Γmᴴ * Γm = 1) (hmu' : Γm * Γmᴴ = 1) :
    ((1 : Matrix Xo Xo ℂ) ⊗ₖ ((1 : Matrix Hh' Hh' ℂ) ⊗ₖ Rm)) * longEmbed F t qXM Γh Γm =
      longEmbed F t qXM Γh Γm * ((1 : Matrix (Xo × (Hh × Mm)) (Xo × (Hh × Mm)) ℂ) ⊗ₖ listRight F t ρ) := by
  have hm' : Rm * Γmᴴ = Γmᴴ * ((1 : Matrix Mm Mm ℂ) ⊗ₖ listRight F t ρ) := by
    calc Rm * Γmᴴ = Γmᴴ * (Γm * Rm) * Γmᴴ := by rw [← Matrix.mul_assoc, hmu, Matrix.one_mul]
      _ = Γmᴴ * ((1 : Matrix Mm Mm ℂ) ⊗ₖ listRight F t ρ) := by
          rw [hm, Matrix.mul_assoc, Matrix.mul_assoc, hmu', Matrix.mul_one]
  set Rx : Matrix (Xo × ((Hh × F.Tup t) × (Mm × F.Tup t))) (Xo × ((Hh × F.Tup t) × (Mm × F.Tup t))) ℂ :=
    (1 : Matrix Xo Xo ℂ) ⊗ₖ ((1 : Matrix (Hh × F.Tup t) (Hh × F.Tup t) ℂ) ⊗ₖ
      ((1 : Matrix Mm Mm ℂ) ⊗ₖ listRight F t ρ)) with hRx
  have hA : ((1 : Matrix Xo Xo ℂ) ⊗ₖ ((1 : Matrix Hh' Hh' ℂ) ⊗ₖ Rm)) * ((1 : Matrix Xo Xo ℂ) ⊗ₖ (Γhᴴ ⊗ₖ Γmᴴ)) =
      ((1 : Matrix Xo Xo ℂ) ⊗ₖ (Γhᴴ ⊗ₖ Γmᴴ)) * Rx := by
    rw [hRx]
    simp only [← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, hm']
  have hB : Rx * ((1 : Matrix Hh Hh ℂ) ⊗ₖ (qXM ⊗ₖ (1 : Matrix (F.Tup t) (F.Tup t) ℂ))).submatrix
      (longEmbedEquivOut Xo Hh Mm (F.Tup t)) (longEmbedEquivIn Xo Hh Mm (F.Tup t)) =
      ((1 : Matrix Hh Hh ℂ) ⊗ₖ (qXM ⊗ₖ (1 : Matrix (F.Tup t) (F.Tup t) ℂ))).submatrix
        (longEmbedEquivOut Xo Hh Mm (F.Tup t)) (longEmbedEquivIn Xo Hh Mm (F.Tup t)) *
      ((1 : Matrix (Xo × (Hh × Mm)) (Xo × (Hh × Mm)) ℂ) ⊗ₖ
        ((1 : Matrix (F.Tup t) (F.Tup t) ℂ) ⊗ₖ listRight F t ρ)) := by
    ext ⟨x0, ⟨h0, r0⟩, ⟨m0, r1⟩⟩ ⟨⟨x1, h1, m1⟩, r2, r3⟩
    simp only [hRx, Matrix.mul_apply, submatrix_apply, kroneckerMap_apply, Matrix.one_apply, longEmbedEquivOut,
      longEmbedEquivIn, Equiv.coe_fn_mk, Fintype.sum_prod_type, Prod.mk.injEq]
    simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, ite_and, Finset.sum_ite_irrel,
      Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    by_cases hh : h0 = h1 <;> simp [hh, mul_comm]
  have hC : ((1 : Matrix (Xo × (Hh × Mm)) (Xo × (Hh × Mm)) ℂ) ⊗ₖ
        ((1 : Matrix (F.Tup t) (F.Tup t) ℂ) ⊗ₖ listRight F t ρ)) *
      ((1 : Matrix (Xo × (Hh × Mm)) (Xo × (Hh × Mm)) ℂ) ⊗ₖ (F.frameMul t)ᴴ) =
      ((1 : Matrix (Xo × (Hh × Mm)) (Xo × (Hh × Mm)) ℂ) ⊗ₖ (F.frameMul t)ᴴ) *
      ((1 : Matrix (Xo × (Hh × Mm)) (Xo × (Hh × Mm)) ℂ) ⊗ₖ listRight F t ρ) := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, frameMul_adjoint_listRight]
  unfold longEmbed
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hA, Matrix.mul_assoc _ Rx, hB, Matrix.mul_assoc, Matrix.mul_assoc,
    hC, ← Matrix.mul_assoc, ← Matrix.mul_assoc]

end EmbedRight

section LiftRight

open SymPlGH.Evaluation.Odd SymPlGH.TwoSorted

variable {q : ℕ} {Pq : Presentation q q} {R₀ : ResiduePalette Pq} {D : FramedProductData Pq R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts} {n P : ℕ} {s : Fin (n + 2) → Bool} {t : Fin P → Bool}
  {pc : (shoreFamily M).Tup s → ℂ} {c : ℝ} {Xo : Type} [Fintype Xo] [DecidableEq Xo]
  {sX : Matrix (((shoreFamily M).Tup s × strType q (padded [])) × Xo) (Xo × ((shoreFamily M).Tup s × strType q (padded []))) ℂ}
  {sX' : Matrix (((shoreFamily M).Tup (CodeFamily.appendSort t s) × strType q (padded [])) × Xo)
    (Xo × ((shoreFamily M).Tup (CodeFamily.appendSort t s) × strType q (padded []))) ℂ}
  {L : Type} [Fintype L] [DecidableEq L]
  {i : Matrix (Xo × (((shoreFamily M).Tup s × strType q [false]) × ((shoreFamily M).Tup s × strType q [true]))) L ℂ}

/-- **Lemma 15.56: `ℛ` acts on the lift over the longer lists from the right by its product.** The lift on the range
of `i' = J (i ⊗ 1)`, `J = longEmbed`, has the right action `r(1 ⊗ ρ) = 1 ⊗ R_ρ` on `X^♮ × ℛ`. -/
theorem longLift_r_tail (H' : HostHyps (M := M) (n := P + n) ((shoreFamily M).appendedConst t s pc) c sX')
    (qXM : Matrix ((shoreFamily M).Tup t × (Xo × ((shoreFamily M).Tup s × strType q [true])))
      ((Xo × ((shoreFamily M).Tup s × strType q [true])) × (shoreFamily M).Tup t) ℂ) (hq : qXMᴴ * qXM = 1)
    (hi : iᴴ * i = 1) (hii : i * iᴴ = hostPiFull pc c sX)
    (hcore : longEmbed (shoreFamily M) t qXM (longOut (shoreFamily M) s t ((shoreKindCharts M).strCarrier [false]))
        (longOut (shoreFamily M) s t ((shoreKindCharts M).strCarrier [true])) *
        (hostPiFull pc c sX ⊗ₖ (1 : Matrix ((shoreFamily M).Tup t) ((shoreFamily M).Tup t) ℂ)) *
        (longEmbed (shoreFamily M) t qXM (longOut (shoreFamily M) s t ((shoreKindCharts M).strCarrier [false]))
          (longOut (shoreFamily M) s t ((shoreKindCharts M).strCarrier [true])))ᴴ =
      hostPiFull (M := M) (n := P + n) ((shoreFamily M).appendedConst t s pc) c sX')
    (cX' : ∀ T : List Bool, Matrix (((shoreFamily M).Tup (CodeFamily.appendSort t s) × strType q (padded T)) × Xo)
      (Xo × ((shoreFamily M).Tup (CodeFamily.appendSort t s) × strType q (padded T))) ℂ) (hcX : cX' [] = sX')
    (ρ : (shoreFamily M).Tup t → ℂ) :
    (longLift H' (longEmbed_isometry (shoreFamily M) t qXM _ _ hq (longOut_unitary _ s t _).1
      (longOut_unitary _ s t _).1) hi hii hcore cX' hcX).bim.r (tailVec (shoreFamily M) s t ρ) =
      (1 : Matrix L L ℂ) ⊗ₖ listRight (shoreFamily M) t ρ := by
  set J := longEmbed (shoreFamily M) t qXM (longOut (shoreFamily M) s t ((shoreKindCharts M).strCarrier [false]))
    (longOut (shoreFamily M) s t ((shoreKindCharts M).strCarrier [true])) with hJdef
  have hJ : Jᴴ * J = 1 := longEmbed_isometry (shoreFamily M) t qXM _ _ hq (longOut_unitary _ s t _).1
    (longOut_unitary _ s t _).1
  have hJr := longEmbed_right (shoreFamily M) t qXM
    (longOut (shoreFamily M) s t ((shoreKindCharts M).strCarrier [false]))
    (longOut (shoreFamily M) s t ((shoreKindCharts M).strCarrier [true]))
    (adjRight (shoreFamily M) (CodeFamily.appendSort t s) ((shoreKindCharts M).strCarrier [true])
      (tailVec (shoreFamily M) s t ρ)) ρ
    (longOut_adjRight_tail (shoreFamily M) s t _ ρ) (longOut_unitary _ s t _).2 (longOut_unitary _ s t _).1
  change (longLiftIso J i)ᴴ * ractY (tailVec (shoreFamily M) s t ρ) * longLiftIso J i = _
  unfold longLiftIso ractY
  rw [← hJdef] at hJr
  calc (J * (i ⊗ₖ (1 : Matrix ((shoreFamily M).Tup t) ((shoreFamily M).Tup t) ℂ)))ᴴ *
        ((1 : Matrix Xo Xo ℂ) ⊗ₖ ((1 : Matrix _ _ ℂ) ⊗ₖ adjRight (shoreFamily M) (CodeFamily.appendSort t s)
          ((shoreKindCharts M).strCarrier [true]) (tailVec (shoreFamily M) s t ρ))) *
        (J * (i ⊗ₖ (1 : Matrix ((shoreFamily M).Tup t) ((shoreFamily M).Tup t) ℂ)))
      = (i ⊗ₖ (1 : Matrix ((shoreFamily M).Tup t) ((shoreFamily M).Tup t) ℂ))ᴴ * (Jᴴ * J) *
          (((1 : Matrix _ _ ℂ) ⊗ₖ listRight (shoreFamily M) t ρ) *
            (i ⊗ₖ (1 : Matrix ((shoreFamily M).Tup t) ((shoreFamily M).Tup t) ℂ))) := by
        rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ J, hJr]
        simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [hJ, Matrix.mul_one, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, conjTranspose_kronecker,
          conjTranspose_one, ← mul_kronecker_mul, hi, Matrix.one_mul]

end LiftRight

end SymPlGH.Paper.Section15Steps
