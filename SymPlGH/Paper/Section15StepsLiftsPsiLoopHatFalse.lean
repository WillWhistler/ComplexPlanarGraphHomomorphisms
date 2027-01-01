module

public import SymPlGH.Paper.Section15StepsLiftsPsiLoopHat
public import SymPlGH.Paper.Section15LoopsSwapCross
public import SymPlGH.Evaluation.Odd.Structure.FineHostCentre

/-!
# Lemma 15.68: the loops act on `H` through `ψ`, in the order `F_L F_R` of the doubled wire

The two orders `𝖢 = F_R F_L` and `𝖢′ = F_L F_R` of the doubled wire are exchanged by the passage `U = c_{R,L}`
(`loopSwap`). The two charts are related by the same passage (Lemma 15.61): `K = J W`, `W = c_{R,L}*` the four-cycle of
the fine classes, so `P_φ Q_ψ = ∑_t U*(t, (φ, ψ)) ŵ_t` (`loopHat_false_swap`). The passage of an object through the
two orders is conjugate by `U`: `c_{X,𝖢′} = (U ⊗ 1) c_{X,𝖢} (1 ⊗ U*)` (`GradeZeroRange.loopCross_false_eq`). With the
first order (`psi_loopHat_forward`) this gives

  `ψ_a (1 ⊗ Q ρ(ŵ) Q) = ∑_{k, w'} c_{X,𝖢′}((w', a), (k, w)) Q ρ(ŵ') Q ψ_k`

for the coordinates `w` of `𝖢′` (`psi_loopHat_forward_false`), and so for both orders (`psi_loopHat_forward_all`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Record
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Hat

variable {q : ℕ} {Hc : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette Hc S T}
  {CR : MaskedHadamardClassNumbering Hc S} {CL : MaskedHadamardClassNumbering Hcᵀ T} (d : FineCodeData X CR CL)
  {G : Type} [Fintype G] [DecidableEq G]

/-- **The two orders of the doubled wire have the same matrices, up to the passage** (Lemma 15.61):
`P_φ Q_ψ = ∑_t c_{R,L}*(t, (φ, ψ)) ŵ_t`, the chart `K` of `F_L F_R` being `J W` for the chart `J` of `F_R F_L` and the
four-cycle `W` of the fine classes. -/
theorem loopHat_false_swap (F : MaskedDoubleHadamardForm CR) (G : MaskedDoubleHadamardForm CL)
    (z : stringWire d (loopWord false)) :
    loopHat d false z = ∑ t, (loopSwap d)ᴴ t z • loopHat d true t := by
  have had : Hc.IsHadamard := X.core ▸ X.hadamard
  have h := (fineHostProductCharts F G had (fineHostRoot S T) (fineHostRoot_sq S T)).2.2.2
  have hs := fineHostRoot_ne_zero CR CL had
  have tw : finePass d false true = (doubleFineFourCycle CR CL).map (starRingEnd ℂ) := d.twist
  have back : (finePass d true false)ᴴ = finePass d false true := finePass_adjoint_of_ne d (by decide)
  ext i j
  have e := congrFun (congrFun h (j, i)) (z.1, z.2.1)
  simp only [projectionProductChart, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type, Matrix.vec] at e
  rw [Matrix.sum_apply, ← Equiv.sum_comp (loopPair d true).symm, Fintype.sum_prod_type]
  have e2 : ∀ (ψ : fineWire d true) (φ : fineWire d false),
      ((loopSwap d)ᴴ ((loopPair d true).symm (ψ, φ)) z • loopHat d true ((loopPair d true).symm (ψ, φ))) i j =
        (fineColumnCorner CL ψ * fineRowCorner CR φ) i j * (doubleFineFourCycle CR CL).map (starRingEnd ℂ) (ψ, φ)
          (z.1, z.2.1) := by
    intro ψ φ
    rw [← tw, ← back, Matrix.smul_apply, smul_eq_mul, Matrix.conjTranspose_apply, Matrix.conjTranspose_apply,
      loopSwap_apply, mul_comm]
    rfl
  simp only [e2]
  have e3 : loopHat d false z i j = (fineRowCorner CR z.1 * fineColumnCorner CL z.2.1) i j := rfl
  rw [e3]
  apply mul_left_cancel₀ hs
  rw [Matrix.mul_apply, ← e, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ψ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun φ _ => ?_
  rw [Matrix.mul_apply]
  ring

/-- **The right action on `Vᵛ` is linear.** -/
theorem vdualAct_sum_smul {ι : Type} (s : Finset ι) (c : ι → ℂ) (A : ι → Matrix (Fin q) (Fin q) ℂ) :
    vdualAct (G := G) (∑ t ∈ s, c t • A t) = ∑ t ∈ s, c t • vdualAct (G := G) (A t) := by
  ext o i
  simp only [vdualAct, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> simp

end Hat

/-- **The blocks of a passage conjugated on its cable.** -/
theorem passageBlock_conj_cable {Y U U' : Type} [Fintype Y] [DecidableEq Y] [Fintype U] [DecidableEq U] [Fintype U']
    [DecidableEq U'] (V : Matrix U' U ℂ) (W : Matrix U U' ℂ) (P : Matrix (U × Y) (Y × U) ℂ) (a k : Y) :
    passageBlock ((V ⊗ₖ (1 : Matrix Y Y ℂ)) * P * ((1 : Matrix Y Y ℂ) ⊗ₖ W)) a k =
      V * passageBlock P a k * W := by
  ext w' w
  simp only [passageBlock, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
    mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, Finset.sum_mul]
  rw [Finset.sum_eq_single k (fun x _ hx => Finset.sum_eq_zero fun _ _ => by simp [hx])
    (fun h => absurd (Finset.mem_univ k) h)]
  simp only [ite_true]

section Lift

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (positive : 0 < q) (d : FineCodeData M.X S.charts.right S.charts.left)
  {n : ℕ} {sort : Fin (n + 2) → Bool} {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ} {c : ℝ}

local notation "Qh" => legHs (shoreKindCharts M) sort pc

variable {M d} in
/-- **The passage of an object through the two orders of the doubled wire is conjugate by `c_{R,L}`**:
`c_{X,𝖢′} = (U ⊗ 1) c_{X,𝖢} (1 ⊗ U*)`. -/
theorem GradeZeroRange.loopCross_false_eq
    {FP : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc (padded T)}
    (X : GradeZeroRange M d sort pc FP) :
    X.loopCross false = (loopSwap d ⊗ₖ (1 : Matrix X.Xo X.Xo ℂ)) * X.loopCross true *
      ((1 : Matrix X.Xo X.Xo ℂ) ⊗ₖ (loopSwap d)ᴴ) := by
  have h := loopSwap_cross_right d X.word
  have hU : loopSwap d * (loopSwap d)ᴴ = 1 := loopSwap_coiso d
  have hC : stringCross d X.word (loopWord false) =
      (loopSwap d ⊗ₖ (1 : Matrix (stringWire d X.word) (stringWire d X.word) ℂ)) *
        stringCross d X.word (loopWord true) *
        ((1 : Matrix (stringWire d X.word) (stringWire d X.word) ℂ) ⊗ₖ (loopSwap d)ᴴ) := by
    rw [h, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, hU, Matrix.one_kronecker_one,
      Matrix.mul_one]
  unfold GradeZeroRange.loopCross
  rw [hC]
  have s1 : ((1 : Matrix (stringWire d (loopWord false)) (stringWire d (loopWord false)) ℂ) ⊗ₖ X.inclᴴ) *
      (loopSwap d ⊗ₖ (1 : Matrix (stringWire d X.word) (stringWire d X.word) ℂ)) =
      (loopSwap d ⊗ₖ (1 : Matrix X.Xo X.Xo ℂ)) *
        ((1 : Matrix (stringWire d (loopWord true)) (stringWire d (loopWord true)) ℂ) ⊗ₖ X.inclᴴ) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.mul_one,
      Matrix.one_mul]
  have s2 : ((1 : Matrix (stringWire d X.word) (stringWire d X.word) ℂ) ⊗ₖ (loopSwap d)ᴴ) *
      (X.incl ⊗ₖ (1 : Matrix (stringWire d (loopWord false)) (stringWire d (loopWord false)) ℂ)) =
      (X.incl ⊗ₖ (1 : Matrix (stringWire d (loopWord true)) (stringWire d (loopWord true)) ℂ)) *
        ((1 : Matrix X.Xo X.Xo ℂ) ⊗ₖ (loopSwap d)ᴴ) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.mul_one,
      Matrix.one_mul]
  simp only [← Matrix.mul_assoc]
  rw [s1]
  simp only [Matrix.mul_assoc]
  rw [s2]

include xfer roots conj keep positive in
/-- **The loops act on `H` through `ψ`, letting the loop pass the object, in the order `F_L F_R`** (Lemma 15.68):
for an object `X` of grade zero at the place, its lift `Y` and a coordinate `w` of the doubled wire `𝖢′ = F_L F_R`,

  `ψ_a (1 ⊗ Q ρ(ŵ) Q) = ∑_{k, w'} c_{X,𝖢′}((w', a), (k, w)) Q ρ(ŵ') Q ψ_k`,

`ρ(ŵ)` the right action of `ŵ = f^{-1/2} χ(e_w)` on the letter `Vᵛ` of `H` (`loopHatH`), `Q = r(p_c)` the cut of `H`. -/
theorem psi_loopHat_forward_false (lxfer : LocalToFine D period M.X hl hr) (hpc : IsPlace M sort pc)
    (X : GradeZeroRange M d sort pc (fun T => Corner.bothSidesFP M xfer roots conj keep positive d sort hpc (padded T)))
    (Y : Lifted X) (H : HostHyps pc c (X.pass [])) (w : stringWire d (loopWord false)) (a : X.Xo) :
    psiRow Y a * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ (Qh * loopHatH d false w * Qh)) =
      ∑ k, ∑ w', passageBlock (X.loopCross false) a k w' w • (Qh * loopHatH d false w' * Qh * psiRow Y k) := by
  set U := loopSwap d with hU
  set B : X.Xo → X.Xo → Matrix (stringWire d (loopWord true)) (stringWire d (loopWord true)) ℂ :=
    fun a k => passageBlock (X.loopCross true) a k with hB
  set R : X.Xo → stringWire d (loopWord true) → Matrix _ _ ℂ :=
    fun k t => Qh * loopHatH d true t * Qh * psiRow Y k with hR
  have hT : ∀ z, Qh * loopHatH d false z * Qh = ∑ t, Uᴴ t z • (Qh * loopHatH d true t * Qh) := by
    intro z
    show Qh * vdualAct (loopHat d false z) * Qh = _
    rw [loopHat_false_swap d S.charts.rightForm S.charts.leftForm z, vdualAct_sum_smul, Matrix.mul_sum,
      Matrix.sum_mul]
    simp only [Matrix.mul_smul, Matrix.smul_mul]
    rfl
  have hfw : ∀ t, psiRow Y a * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ (Qh * loopHatH d true t * Qh)) =
      ∑ k, ∑ t', B a k t' t • R k t' :=
    fun t => psi_loopHat_forward M xfer roots conj keep positive d lxfer hpc X Y H t a
  have hBF : ∀ k, passageBlock (X.loopCross false) a k = U * B a k * Uᴴ := by
    intro k
    rw [X.loopCross_false_eq, passageBlock_conj_cable]
  -- the left side, through the first order
  have hL : psiRow Y a * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ (Qh * loopHatH d false w * Qh)) =
      ∑ k, ∑ t', (∑ t, Uᴴ t w * B a k t' t) • R k t' := by
    rw [hT, one_kron_sum_smul, Matrix.mul_sum]
    simp only [Matrix.mul_smul, hfw, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t' _ => ?_
    rw [Finset.sum_smul]
  -- the right side
  have hRt : ∑ k, ∑ w', passageBlock (X.loopCross false) a k w' w • (Qh * loopHatH d false w' * Qh * psiRow Y k) =
      ∑ k, ∑ t', (∑ w', (U * B a k * Uᴴ) w' w * Uᴴ t' w') • R k t' := by
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [hBF, hT, Matrix.sum_mul, Matrix.smul_mul, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t' _ => ?_
    rw [Finset.sum_smul]
  rw [hL, hRt]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun t' _ => ?_
  congr 1
  have e1 : ∑ w', (U * B a k * Uᴴ) w' w * Uᴴ t' w' = (Uᴴ * (U * B a k * Uᴴ)) t' w := by
    rw [Matrix.mul_apply]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have e2 : Uᴴ * (U * B a k * Uᴴ) = B a k * Uᴴ := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, loopSwap_iso d, Matrix.one_mul]
  rw [e1, e2, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

include xfer roots conj keep positive in
/-- **The loops act on `H` through `ψ`, letting the loop pass the object, in both orders of the doubled wire**
(Lemma 15.68): for `b = true` the wire `𝖢 = F_R F_L`, for `b = false` the wire `𝖢′ = F_L F_R`. -/
theorem psi_loopHat_forward_all (lxfer : LocalToFine D period M.X hl hr) (hpc : IsPlace M sort pc)
    (X : GradeZeroRange M d sort pc (fun T => Corner.bothSidesFP M xfer roots conj keep positive d sort hpc (padded T)))
    (Y : Lifted X) (H : HostHyps pc c (X.pass [])) (b : Bool) (w : stringWire d (loopWord b)) (a : X.Xo) :
    psiRow Y a * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ (Qh * loopHatH d b w * Qh)) =
      ∑ k, ∑ w', passageBlock (X.loopCross b) a k w' w • (Qh * loopHatH d b w' * Qh * psiRow Y k) := by
  cases b with
  | false => exact psi_loopHat_forward_false M xfer roots conj keep positive d lxfer hpc X Y H w a
  | true => exact psi_loopHat_forward M xfer roots conj keep positive d lxfer hpc X Y H w a

end Lift

end SymPlGH.Paper.Section15Steps
