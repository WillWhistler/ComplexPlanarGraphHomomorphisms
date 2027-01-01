module

public import SymPlGH.Paper.Section15StepsLiftsLoopHatComm
public import SymPlGH.Paper.Section15StepsLiftsPsiLoopHatFalseGen

/-!
# Lemma 15.68 without the cuts, for charts with either leg

The rows of `ψ` of a lift `Λ` at the place land in `H` and are cut on `H` (`legHs_mul_psiRowAtGen`,
`psiRowAt_mul_legHsGen`), for charts `K` with the laws of the legs. When the right action `ρ(ŵ)` of the coordinates of
the doubled wire on the letter `Vᵛ` commutes with the cut `Q = r(p_c)` of `H` (for the charts of the shore, Lemma 15.61,
`loopHatH_comm_legHs`), the identity of Lemma 15.68 holds without the cuts (`psi_loopHat_forward_uncutGen`,
`psi_loopHat_forward_uncut_allGen`). Each name carries the suffix `Gen`.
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

section Rows

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts}
  {K : KindCharts (FramedCyclicPresentation.localPalette D period) (shoreFamily M) q}
  {N : ℕ} {sort : Fin (N + 1) → Bool} {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ}
  {Xo : Type} [Fintype Xo] [DecidableEq Xo]
  {cX : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × Xo)
    (Xo × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ}

local notation "Qh" => legHs K sort pc

/-- **The rows of `ψ` land in `H`**, for a lift at the place: `Q ψ_k = ψ_k`. -/
theorem legHs_mul_psiRowAtGen (L : LegPlaceLaws K sort pc) (Λ : LiftAt K sort pc Xo cX) (k : Xo) :
    Qh * psiRowAtGen Λ k = psiRowAtGen Λ k := by
  have h := Λ.psi_cut_left L.legHs_herm L.legHs_idem
  ext h' p
  have e := congrFun (congrFun h (h', k)) p
  rw [Matrix.mul_apply, Fintype.sum_prod_type] at e
  simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true] at e
  simp only [psiRowAtGen, psiRowOf, Matrix.mul_apply, Matrix.of_apply]
  exact e

/-- **The rows of `ψ` are cut on `H`**, for a lift at the place: `ψ_a (1 ⊗ Q) = ψ_a`. -/
theorem psiRowAt_mul_legHsGen (L : LegPlaceLaws K sort pc) (Λ : LiftAt K sort pc Xo cX) (a : Xo) :
    psiRowAtGen Λ a * ((1 : Matrix Λ.L Λ.L ℂ) ⊗ₖ Qh) = psiRowAtGen Λ a := by
  have h := Λ.psi_cut_right L.legHs_herm L.legHs_idem
  ext h' p
  have e := congrFun (congrFun h (h', a)) p
  simp only [psiRowAtGen, psiRowOf, Matrix.mul_apply, Matrix.of_apply] at e ⊢
  exact e

/-- **Dropping the cuts**: when a matrix `B` of `H` commutes with the cut `Q`, the rows of `ψ` satisfy
`ψ_a (1 ⊗ B) = ψ_a (1 ⊗ Q B Q)`, and `Q B Q ψ_k = B ψ_k`. -/
theorem psiRowAt_uncutGen (L : LegPlaceLaws K sort pc) (Λ : LiftAt K sort pc Xo cX)
    (B : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q [false])
      (CodeFamily.Tup (shoreFamily M) sort × strType q [false]) ℂ) (hB : Qh * B = B * Qh) (a : Xo) :
    psiRowAtGen Λ a * ((1 : Matrix Λ.L Λ.L ℂ) ⊗ₖ B) = psiRowAtGen Λ a * ((1 : Matrix Λ.L Λ.L ℂ) ⊗ₖ (Qh * B * Qh)) ∧
      Qh * B * Qh * psiRowAtGen Λ a = B * psiRowAtGen Λ a := by
  have hcut : Qh * B * Qh = B * Qh := by rw [hB, Matrix.mul_assoc, L.legHs_idem]
  constructor
  · rw [hcut, ← hB]
    conv_lhs => rw [← psiRowAt_mul_legHsGen L Λ a]
    rw [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  · rw [hcut, Matrix.mul_assoc, legHs_mul_psiRowAtGen L Λ a]

end Rows

section Uncut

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

/-- **The loops act on `H` through `ψ`, letting the loop pass the object, without the cuts** (Lemma 15.68), for
charts `K` with the laws of the legs, a chart `χ` of the doubled wire in the order `b` as in `psi_loopHat_forwardGen`,
when the right action of its coordinates on `Vᵛ` commutes with the cut of `H`:

  `ψ_a (1 ⊗ ρ(ŵ)) = ∑_{k, w'} c_{X,𝖢_b}((w', a), (k, w)) ρ(ŵ') ψ_k`. -/
theorem psi_loopHat_forward_uncutGen (lxfer : LocalToFine D period M.X hl hr) (xfer : FineToLocal D period M.X hl hr)
    (hpc : IsPlace M sort pc) (L : LegPlaceLaws K sort pc)
    {FP : ∀ T : List Bool, FinePasses K sort (shoreFineWires M d) pc (padded T)}
    (htr : ∀ b, Transparent (finePassOfGen (FP []) b) (hostUnitGen M K sort pc))
    (X : GradeZeroRangeGen M K d sort pc FP) (Λ : LiftAt K sort pc X.Xo X.pass) (H : HostHypsGen K pc c (X.pass []))
    {b : Bool} {χ : Matrix (strType q (padded [])) (stringWire d (loopWord b)) ℂ}
    (hχr : (stringWC M (d := d) (loopWord b)).Realisable (K.legString (padded [])) χ) {κ : ℂ} (hκ : κ ≠ 0)
    (hχ1 : ∀ t, ∑ x, χ t x = κ * if (paddedEquiv [] t).1 = (paddedEquiv [] t).2.2 then 1 else 0)
    (hχ : ∀ w, chartMatGen χ w = κ • loopHat d b w)
    (hcomm : ∀ w : stringWire d (loopWord b), Qh * loopHatH d b w = loopHatH d b w * Qh)
    (w : stringWire d (loopWord b)) (a : X.Xo) :
    psiRowAtGen Λ a * ((1 : Matrix Λ.L Λ.L ℂ) ⊗ₖ loopHatH d b w) =
      ∑ k, ∑ w', passageBlock (X.crossGen (loopWord b)) a k w' w • (loopHatH d b w' * psiRowAtGen Λ k) := by
  rw [(psiRowAt_uncutGen L Λ _ (hcomm w) a).1, psi_loopHat_forwardGen lxfer xfer hpc L htr X Λ H hχr hκ hχ1 hχ w a]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun w' _ => ?_
  rw [(psiRowAt_uncutGen L Λ _ (hcomm w') k).2]

/-- **The loops act on `H` through `ψ` without the cuts, in both orders of the doubled wire** (Lemma 15.68), from a
chart `χ` of the order `F_R F_L` as in `psi_loopHat_forward_allGen`, when the right actions of the coordinates of both
orders on `Vᵛ` commute with the cut of `H`. -/
theorem psi_loopHat_forward_uncut_allGen (lxfer : LocalToFine D period M.X hl hr)
    (xfer : FineToLocal D period M.X hl hr) (hpc : IsPlace M sort pc) (L : LegPlaceLaws K sort pc)
    {FP : ∀ T : List Bool, FinePasses K sort (shoreFineWires M d) pc (padded T)}
    (htr : ∀ b, Transparent (finePassOfGen (FP []) b) (hostUnitGen M K sort pc))
    (X : GradeZeroRangeGen M K d sort pc FP) (Λ : LiftAt K sort pc X.Xo X.pass) (H : HostHypsGen K pc c (X.pass []))
    {χ : Matrix (strType q (padded [])) (stringWire d (loopWord true)) ℂ}
    (hχr : (stringWC M (d := d) (loopWord true)).Realisable (K.legString (padded [])) χ) {κ : ℂ} (hκ : κ ≠ 0)
    (hχ1 : ∀ t, ∑ x, χ t x = κ * if (paddedEquiv [] t).1 = (paddedEquiv [] t).2.2 then 1 else 0)
    (hχ : ∀ w, chartMatGen χ w = κ • loopHat d true w)
    (hcomm : ∀ (b : Bool) (w : stringWire d (loopWord b)), Qh * loopHatH d b w = loopHatH d b w * Qh)
    (b : Bool) (w : stringWire d (loopWord b)) (a : X.Xo) :
    psiRowAtGen Λ a * ((1 : Matrix Λ.L Λ.L ℂ) ⊗ₖ loopHatH d b w) =
      ∑ k, ∑ w', passageBlock (X.crossGen (loopWord b)) a k w' w • (loopHatH d b w' * psiRowAtGen Λ k) := by
  rw [(psiRowAt_uncutGen L Λ _ (hcomm b w) a).1,
    psi_loopHat_forward_allGen lxfer xfer hpc L htr X Λ H hχr hκ hχ1 hχ b w a]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun w' _ => ?_
  rw [(psiRowAt_uncutGen L Λ _ (hcomm b w') k).2]

end Uncut

end SymPlGH.Paper.Section15Steps
