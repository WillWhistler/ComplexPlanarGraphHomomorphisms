module

public import SymPlGH.Paper.Section15StepsLiftsPsiLoopHatFalse
public import SymPlGH.Paper.Section15StepsLiftsPsiLoopHatGen

/-!
# Lemma 15.68: the loops act on `H` through `ψ`, in the order `F_L F_R` of the doubled wire, for charts with either leg

The statements of `Section15StepsLiftsPsiLoopHatFalse`, for charts `K` of the shore with the laws of the legs at the
place (`LegPlaceLaws K sort pc`) and a lift `Λ` at the place. The two orders `𝖢 = F_R F_L` and `𝖢′ = F_L F_R` of the
doubled wire are exchanged by the passage `U = c_{R,L}` (`loopSwap`), and the passages of an object through them are
conjugate by `U` (`GradeZeroRangeGen.crossGen_false_eq`); with the first order (`psi_loopHat_forwardGen`) this gives
the second (`psi_loopHat_forward_falseGen`), and so both (`psi_loopHat_forward_allGen`). Each name carries the suffix
`Gen`.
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

section Lift

open SymPlGH.Evaluation.Odd.Typed WordChart

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] {M : pair.ShoreMatrices C finite S.charts}
  {K : KindCharts (FramedCyclicPresentation.localPalette D period) (shoreFamily M) q}
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  {d : FineCodeData M.X S.charts.right S.charts.left}
  {n : ℕ} {sort : Fin (n + 2) → Bool} {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ} {c : ℝ}

local notation "Qh" => legHs K sort pc

/-- **The passage of an object through the two orders of the doubled wire is conjugate by `c_{R,L}`**:
`c_{X,𝖢′} = (U ⊗ 1) c_{X,𝖢} (1 ⊗ U*)`. -/
theorem GradeZeroRangeGen.crossGen_false_eq
    {FP : ∀ T : List Bool, FinePasses K sort (shoreFineWires M d) pc (padded T)}
    (X : GradeZeroRangeGen M K d sort pc FP) :
    X.crossGen (loopWord false) = (loopSwap d ⊗ₖ (1 : Matrix X.Xo X.Xo ℂ)) * X.crossGen (loopWord true) *
      ((1 : Matrix X.Xo X.Xo ℂ) ⊗ₖ (loopSwap d)ᴴ) := by
  have h := loopSwap_cross_right d X.word
  have hU : loopSwap d * (loopSwap d)ᴴ = 1 := loopSwap_coiso d
  have hC : stringCross d X.word (loopWord false) =
      (loopSwap d ⊗ₖ (1 : Matrix (stringWire d X.word) (stringWire d X.word) ℂ)) *
        stringCross d X.word (loopWord true) *
        ((1 : Matrix (stringWire d X.word) (stringWire d X.word) ℂ) ⊗ₖ (loopSwap d)ᴴ) := by
    rw [h, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, hU, Matrix.one_kronecker_one,
      Matrix.mul_one]
  unfold GradeZeroRangeGen.crossGen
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

/-- **From the order `F_R F_L` to the order `F_L F_R`**: for a lift `Λ` at the place and a passage `c` through the
doubled wire `𝖢 = F_R F_L` for which the rows of `ψ` satisfy the identity of Lemma 15.68 in the order `𝖢`, the same
holds in the order `𝖢′ = F_L F_R` with the passage `(U ⊗ 1) c (1 ⊗ U*)`, `U = c_{R,L}`. -/
theorem psi_loopHat_forward_false_ofTrueGen {Xo : Type} [Fintype Xo] [DecidableEq Xo]
    {cX : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × Xo)
      (Xo × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ}
    (Λ : LiftAt K sort pc Xo cX)
    (cross : Matrix (stringWire d (loopWord true) × Xo) (Xo × stringWire d (loopWord true)) ℂ) (a : Xo)
    (hfw : ∀ t, psiRowAtGen Λ a * ((1 : Matrix Λ.L Λ.L ℂ) ⊗ₖ (Qh * loopHatH d true t * Qh)) =
      ∑ k, ∑ t', passageBlock cross a k t' t • (Qh * loopHatH d true t' * Qh * psiRowAtGen Λ k))
    (w : stringWire d (loopWord false)) :
    psiRowAtGen Λ a * ((1 : Matrix Λ.L Λ.L ℂ) ⊗ₖ (Qh * loopHatH d false w * Qh)) =
      ∑ k, ∑ w', passageBlock ((loopSwap d ⊗ₖ (1 : Matrix Xo Xo ℂ)) * cross * ((1 : Matrix Xo Xo ℂ) ⊗ₖ (loopSwap d)ᴴ))
        a k w' w • (Qh * loopHatH d false w' * Qh * psiRowAtGen Λ k) := by
  set U := loopSwap d with hU
  set B : Xo → Xo → Matrix (stringWire d (loopWord true)) (stringWire d (loopWord true)) ℂ :=
    fun a k => passageBlock cross a k with hB
  set R : Xo → stringWire d (loopWord true) → Matrix _ _ ℂ :=
    fun k t => Qh * loopHatH d true t * Qh * psiRowAtGen Λ k with hR
  have hT : ∀ z, Qh * loopHatH d false z * Qh = ∑ t, Uᴴ t z • (Qh * loopHatH d true t * Qh) := by
    intro z
    show Qh * vdualAct (loopHat d false z) * Qh = _
    rw [loopHat_false_swap d S.charts.rightForm S.charts.leftForm z, vdualAct_sum_smul, Matrix.mul_sum,
      Matrix.sum_mul]
    simp only [Matrix.mul_smul, Matrix.smul_mul]
    rfl
  have hBF : ∀ k, passageBlock ((U ⊗ₖ (1 : Matrix Xo Xo ℂ)) * cross * ((1 : Matrix Xo Xo ℂ) ⊗ₖ Uᴴ)) a k =
      U * B a k * Uᴴ := by
    intro k
    rw [passageBlock_conj_cable]
  have hL : psiRowAtGen Λ a * ((1 : Matrix Λ.L Λ.L ℂ) ⊗ₖ (Qh * loopHatH d false w * Qh)) =
      ∑ k, ∑ t', (∑ t, Uᴴ t w * B a k t' t) • R k t' := by
    rw [hT, one_kron_sum_smul, Matrix.mul_sum]
    simp only [Matrix.mul_smul, hfw, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t' _ => ?_
    rw [Finset.sum_smul]
  have hRt : ∑ k, ∑ w', passageBlock ((U ⊗ₖ (1 : Matrix Xo Xo ℂ)) * cross * ((1 : Matrix Xo Xo ℂ) ⊗ₖ Uᴴ)) a k w' w •
      (Qh * loopHatH d false w' * Qh * psiRowAtGen Λ k) =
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

/-- **The loops act on `H` through `ψ`, in the order `F_L F_R`** (Lemma 15.68), for charts `K` with the laws of the
legs, from a chart `χ` of the order `F_R F_L` as in `psi_loopHat_forwardGen`:
`ψ_a (1 ⊗ Q ρ(ŵ) Q) = ∑_{k, w'} c_{X,𝖢′}((w', a), (k, w)) Q ρ(ŵ') Q ψ_k` for the coordinates `w` of `𝖢′`. -/
theorem psi_loopHat_forward_falseGen (lxfer : LocalToFine D period M.X hl hr) (xfer : FineToLocal D period M.X hl hr)
    (hpc : IsPlace M sort pc) (L : LegPlaceLaws K sort pc)
    {FP : ∀ T : List Bool, FinePasses K sort (shoreFineWires M d) pc (padded T)}
    (htr : ∀ b, Transparent (finePassOfGen (FP []) b) (hostUnitGen M K sort pc))
    (X : GradeZeroRangeGen M K d sort pc FP) (Λ : LiftAt K sort pc X.Xo X.pass) (H : HostHypsGen K pc c (X.pass []))
    {χ : Matrix (strType q (padded [])) (stringWire d (loopWord true)) ℂ}
    (hχr : (stringWC M (d := d) (loopWord true)).Realisable (K.legString (padded [])) χ) {κ : ℂ} (hκ : κ ≠ 0)
    (hχ1 : ∀ t, ∑ x, χ t x = κ * if (paddedEquiv [] t).1 = (paddedEquiv [] t).2.2 then 1 else 0)
    (hχ : ∀ w, chartMatGen χ w = κ • loopHat d true w)
    (w : stringWire d (loopWord false)) (a : X.Xo) :
    psiRowAtGen Λ a * ((1 : Matrix Λ.L Λ.L ℂ) ⊗ₖ (Qh * loopHatH d false w * Qh)) =
      ∑ k, ∑ w', passageBlock (X.crossGen (loopWord false)) a k w' w •
        (Qh * loopHatH d false w' * Qh * psiRowAtGen Λ k) := by
  rw [X.crossGen_false_eq]
  exact psi_loopHat_forward_false_ofTrueGen Λ (X.crossGen (loopWord true)) a
    (fun t => psi_loopHat_forwardGen lxfer xfer hpc L htr X Λ H hχr hκ hχ1 hχ t a) w

/-- **The loops act on `H` through `ψ`, in both orders of the doubled wire** (Lemma 15.68), for charts `K` with the
laws of the legs, from a chart `χ` of the order `F_R F_L`: for `b = true` the wire `𝖢 = F_R F_L`, for `b = false` the
wire `𝖢′ = F_L F_R`. -/
theorem psi_loopHat_forward_allGen (lxfer : LocalToFine D period M.X hl hr) (xfer : FineToLocal D period M.X hl hr)
    (hpc : IsPlace M sort pc) (L : LegPlaceLaws K sort pc)
    {FP : ∀ T : List Bool, FinePasses K sort (shoreFineWires M d) pc (padded T)}
    (htr : ∀ b, Transparent (finePassOfGen (FP []) b) (hostUnitGen M K sort pc))
    (X : GradeZeroRangeGen M K d sort pc FP) (Λ : LiftAt K sort pc X.Xo X.pass) (H : HostHypsGen K pc c (X.pass []))
    {χ : Matrix (strType q (padded [])) (stringWire d (loopWord true)) ℂ}
    (hχr : (stringWC M (d := d) (loopWord true)).Realisable (K.legString (padded [])) χ) {κ : ℂ} (hκ : κ ≠ 0)
    (hχ1 : ∀ t, ∑ x, χ t x = κ * if (paddedEquiv [] t).1 = (paddedEquiv [] t).2.2 then 1 else 0)
    (hχ : ∀ w, chartMatGen χ w = κ • loopHat d true w)
    (b : Bool) (w : stringWire d (loopWord b)) (a : X.Xo) :
    psiRowAtGen Λ a * ((1 : Matrix Λ.L Λ.L ℂ) ⊗ₖ (Qh * loopHatH d b w * Qh)) =
      ∑ k, ∑ w', passageBlock (X.crossGen (loopWord b)) a k w' w • (Qh * loopHatH d b w' * Qh * psiRowAtGen Λ k) := by
  cases b with
  | false => exact psi_loopHat_forward_falseGen lxfer xfer hpc L htr X Λ H hχr hκ hχ1 hχ w a
  | true => exact psi_loopHat_forwardGen lxfer xfer hpc L htr X Λ H hχr hκ hχ1 hχ w a

end Lift

end SymPlGH.Paper.Section15Steps
