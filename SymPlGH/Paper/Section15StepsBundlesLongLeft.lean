module

public import SymPlGH.Paper.Section15StepsBundlesLongRight

/-!
# Section 15.11, group D10: the list algebra acts on the lift over the longer lists as on the lift over it

Lemma 15.56: on the lift over `𝒩' = 𝒩 ⊗ ℛ`, constructed on the range of `i' = J (i ⊗ 1)` (`longLift`, `J = longEmbed`),
an element `η ⊗ 1` of `𝒩` acts from the left as `η` acts on the lift over `𝒩` (on the range of `i`), beside the
identity of `ℛ`.

* `longEmbed_left`: `J` carries an operator on `H` beside `ℛ` to the corresponding operator on `H'`.
* `longLift_l_app`: **`l(η ⊗ 1) = (i^* l(η) i) ⊗ 1`**.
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

section EmbedLeft

variable (F : CodeFamily Bool) {P : ℕ} (t : Fin P → Bool)
  {Xo Hh Mm Hh' Mm' : Type} [Fintype Xo] [DecidableEq Xo] [Fintype Hh] [DecidableEq Hh] [Fintype Mm] [DecidableEq Mm]
  [Fintype Hh'] [DecidableEq Hh'] [Fintype Mm'] [DecidableEq Mm']

/-- **`J` carries an operator on `H` beside `ℛ` to the corresponding operator on `H'`.** -/
theorem longEmbed_left (qXM : Matrix (F.Tup t × (Xo × Mm)) ((Xo × Mm) × F.Tup t) ℂ)
    (Γh : Matrix (Hh × F.Tup t) Hh' ℂ) (Γm : Matrix (Mm × F.Tup t) Mm' ℂ) (Lh : Matrix Hh' Hh' ℂ)
    (Lh₀ : Matrix Hh Hh ℂ) (hh : Γh * Lh = (Lh₀ ⊗ₖ (1 : Matrix (F.Tup t) (F.Tup t) ℂ)) * Γh) (hhu : Γhᴴ * Γh = 1)
    (hhu' : Γh * Γhᴴ = 1) :
    ((1 : Matrix Xo Xo ℂ) ⊗ₖ (Lh ⊗ₖ (1 : Matrix Mm' Mm' ℂ))) * longEmbed F t qXM Γh Γm =
      longEmbed F t qXM Γh Γm *
        (((1 : Matrix Xo Xo ℂ) ⊗ₖ (Lh₀ ⊗ₖ (1 : Matrix Mm Mm ℂ))) ⊗ₖ (1 : Matrix (F.Tup t) (F.Tup t) ℂ)) := by
  have hh' : Lh * Γhᴴ = Γhᴴ * (Lh₀ ⊗ₖ (1 : Matrix (F.Tup t) (F.Tup t) ℂ)) := by
    calc Lh * Γhᴴ = Γhᴴ * (Γh * Lh) * Γhᴴ := by rw [← Matrix.mul_assoc, hhu, Matrix.one_mul]
      _ = Γhᴴ * (Lh₀ ⊗ₖ (1 : Matrix (F.Tup t) (F.Tup t) ℂ)) := by
          rw [hh, Matrix.mul_assoc, Matrix.mul_assoc, hhu', Matrix.mul_one]
  set Lx : Matrix (Xo × ((Hh × F.Tup t) × (Mm × F.Tup t))) (Xo × ((Hh × F.Tup t) × (Mm × F.Tup t))) ℂ :=
    (1 : Matrix Xo Xo ℂ) ⊗ₖ ((Lh₀ ⊗ₖ (1 : Matrix (F.Tup t) (F.Tup t) ℂ)) ⊗ₖ (1 : Matrix (Mm × F.Tup t) _ ℂ)) with hLx
  have hA : ((1 : Matrix Xo Xo ℂ) ⊗ₖ (Lh ⊗ₖ (1 : Matrix Mm' Mm' ℂ))) * ((1 : Matrix Xo Xo ℂ) ⊗ₖ (Γhᴴ ⊗ₖ Γmᴴ)) =
      ((1 : Matrix Xo Xo ℂ) ⊗ₖ (Γhᴴ ⊗ₖ Γmᴴ)) * Lx := by
    rw [hLx]
    simp only [← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, hh']
  have hB : Lx * ((1 : Matrix Hh Hh ℂ) ⊗ₖ (qXM ⊗ₖ (1 : Matrix (F.Tup t) (F.Tup t) ℂ))).submatrix
      (longEmbedEquivOut Xo Hh Mm (F.Tup t)) (longEmbedEquivIn Xo Hh Mm (F.Tup t)) =
      ((1 : Matrix Hh Hh ℂ) ⊗ₖ (qXM ⊗ₖ (1 : Matrix (F.Tup t) (F.Tup t) ℂ))).submatrix
        (longEmbedEquivOut Xo Hh Mm (F.Tup t)) (longEmbedEquivIn Xo Hh Mm (F.Tup t)) *
      (((1 : Matrix Xo Xo ℂ) ⊗ₖ (Lh₀ ⊗ₖ (1 : Matrix Mm Mm ℂ))) ⊗ₖ (1 : Matrix (F.Tup t × F.Tup t) _ ℂ)) := by
    ext ⟨x0, ⟨h0, r0⟩, ⟨m0, r1⟩⟩ ⟨⟨x1, h1, m1⟩, r2, r3⟩
    simp only [hLx, Matrix.mul_apply, submatrix_apply, kroneckerMap_apply, Matrix.one_apply, longEmbedEquivOut,
      longEmbedEquivIn, Equiv.coe_fn_mk, Fintype.sum_prod_type, Prod.mk.injEq]
    simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, ite_and, Finset.sum_ite_irrel,
      Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    simp [mul_comm]
  have hC : (((1 : Matrix Xo Xo ℂ) ⊗ₖ (Lh₀ ⊗ₖ (1 : Matrix Mm Mm ℂ))) ⊗ₖ (1 : Matrix (F.Tup t × F.Tup t) _ ℂ)) *
      ((1 : Matrix (Xo × (Hh × Mm)) (Xo × (Hh × Mm)) ℂ) ⊗ₖ (F.frameMul t)ᴴ) =
      ((1 : Matrix (Xo × (Hh × Mm)) (Xo × (Hh × Mm)) ℂ) ⊗ₖ (F.frameMul t)ᴴ) *
      (((1 : Matrix Xo Xo ℂ) ⊗ₖ (Lh₀ ⊗ₖ (1 : Matrix Mm Mm ℂ))) ⊗ₖ (1 : Matrix (F.Tup t) (F.Tup t) ℂ)) := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one]
  unfold longEmbed
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hA, Matrix.mul_assoc _ Lx, hB, Matrix.mul_assoc, Matrix.mul_assoc,
    hC, ← Matrix.mul_assoc, ← Matrix.mul_assoc]

end EmbedLeft

section LiftLeft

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

/-- **Lemma 15.56: an element of `𝒩` acts on the lift over the longer lists from the left as on the lift over `𝒩`,
beside `ℛ`.** On the range of `i' = J (i ⊗ 1)`: `l(η ⊗ 1) = (i^* l_Y(η) i) ⊗ 1`, the left action of the lift over `𝒩` on
the range of `i` beside the identity of `ℛ`. -/
theorem longLift_l_app (H' : HostHyps (M := M) (n := P + n) ((shoreFamily M).appendedConst t s pc) c sX')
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
    (η : (shoreFamily M).Tup s → ℂ) :
    (longLift H' (longEmbed_isometry (shoreFamily M) t qXM _ _ hq (longOut_unitary _ s t _).1
      (longOut_unitary _ s t _).1) hi hii hcore cX' hcX).bim.l ((shoreFamily M).appendedConst t s η) =
      (iᴴ * lactY (M := M) (sort := s) (Xo := Xo) η * i) ⊗ₖ (1 : Matrix ((shoreFamily M).Tup t) ((shoreFamily M).Tup t) ℂ) := by
  set J := longEmbed (shoreFamily M) t qXM (longOut (shoreFamily M) s t ((shoreKindCharts M).strCarrier [false]))
    (longOut (shoreFamily M) s t ((shoreKindCharts M).strCarrier [true])) with hJdef
  have hJ : Jᴴ * J = 1 := longEmbed_isometry (shoreFamily M) t qXM _ _ hq (longOut_unitary _ s t _).1
    (longOut_unitary _ s t _).1
  have hJl := longEmbed_left (shoreFamily M) t qXM
    (longOut (shoreFamily M) s t ((shoreKindCharts M).strCarrier [false]))
    (longOut (shoreFamily M) s t ((shoreKindCharts M).strCarrier [true]))
    (adjLeft (Y := strType q [false]) (shoreFamily M) (CodeFamily.appendSort t s) ((shoreFamily M).appendedConst t s η))
    (adjLeft (Y := strType q [false]) (shoreFamily M) s η)
    (longOut_adjLeft (shoreFamily M) s t _ η) (longOut_unitary _ s t _).2 (longOut_unitary _ s t _).1
  change (longLiftIso J i)ᴴ * lactY ((shoreFamily M).appendedConst t s η) * longLiftIso J i = _
  unfold longLiftIso
  rw [← hJdef] at hJl
  unfold lactY
  calc (J * (i ⊗ₖ (1 : Matrix ((shoreFamily M).Tup t) ((shoreFamily M).Tup t) ℂ)))ᴴ *
        ((1 : Matrix Xo Xo ℂ) ⊗ₖ (adjLeft (Y := strType q [false]) (shoreFamily M) (CodeFamily.appendSort t s)
          ((shoreFamily M).appendedConst t s η) ⊗ₖ (1 : Matrix _ _ ℂ))) *
        (J * (i ⊗ₖ (1 : Matrix ((shoreFamily M).Tup t) ((shoreFamily M).Tup t) ℂ)))
      = (i ⊗ₖ (1 : Matrix ((shoreFamily M).Tup t) ((shoreFamily M).Tup t) ℂ))ᴴ * (Jᴴ * J) *
          ((((1 : Matrix Xo Xo ℂ) ⊗ₖ (adjLeft (Y := strType q [false]) (shoreFamily M) s η ⊗ₖ (1 : Matrix _ _ ℂ))) ⊗ₖ
            (1 : Matrix ((shoreFamily M).Tup t) ((shoreFamily M).Tup t) ℂ)) *
            (i ⊗ₖ (1 : Matrix ((shoreFamily M).Tup t) ((shoreFamily M).Tup t) ℂ))) := by
        rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ J, hJl]
        simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [hJ, Matrix.mul_one, conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul,
          ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]

end LiftLeft

end SymPlGH.Paper.Section15Steps
