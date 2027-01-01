module

public import SymPlGH.Paper.Section15CentreBundleStepTwo

/-!
# Lemma 15.69, the first count: the passage of the vector of a dual-leg matrix, read on the chart

For a matrix `K` of the dual leg `Vᵛ` the vector `z₀ = p_c ⊗ vec(Kᵀ)` of the host need not return to the place, but
the passage of the host through an object of grade zero ends with the cut `1 ⊗ E` to the place, and
`E z₀ = F (χ^* vec(Kᵀ))`, `F = E (𝟙 ⊗ χ)` the chart in the host (`returning_mulVec_dualLegHostVec`). The passage
of the object through the host read on the chart (Lemma 15.61) carries the block `s_{a a'}` of the passage through
the host to the block of the passage through the doubled wire, and the matrix of a vector `F v` read on the lists is
`Σ_w v(w) χ(e_w)` (`hostLegMat_chartHost`). With `χ(e_w) = √f ŵ`:

  `N_{s_{a a'} z₀} = Σ_w (c_{X,𝖢})_{a a'} v₀ (w) ŵ`,  `v₀(w) = f Σ_{i, j} conj(ŵ(i, j)) K(i, j)`

(`hostLegMat_block_dualLeg`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Record
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Glue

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
  {pc : CodeFamily.Tup (shoreFamily M) bundleSort → ℂ}

local notation "G" => CodeFamily.Tup (shoreFamily M) bundleSort
local notation "Eh" => CodeFamily.Tup (shoreFamily M) bundleSort × strType q (padded [])
local notation "E" => returning (shoreKindCharts M) bundleSort pc (padded [])
local notation "rtf" => ((Real.sqrt (fnum pair.rightSupport pair.leftSupport) : ℝ) : ℂ)

variable {M d}

/-- **The cut of `z₀ = p_c ⊗ vec(Kᵀ)` to the place is a vector of the chart**: `E z₀ = F (χ^* vec(Kᵀ))`. -/
theorem returning_mulVec_dualLegHostVec (hpc : IsPlace M bundleSort pc) (K : Matrix (Fin q) (Fin q) ℂ) :
    E *ᵥ dualLegHostVec (M := M) pc K =
      chartHost M d bundleSort pc *ᵥ ((chartLegs M d)ᴴ *ᵥ fun t : strType q (padded []) => K t.2.1 t.1) := by
  have hp := (isPlace_letterFacts M bundleSort pc hpc).1
  have hR : returning (shoreKindCharts M) bundleSort pc (padded []) =
      listLeft (shoreFamily M) bundleSort pc ⊗ₖ (chartLegs M d * (chartLegs M d)ᴴ) :=
    returning_chart (M := M) (d := d) hpc
  have hz : dualLegHostVec (M := M) pc K = fun p : Eh => pc p.1 * (fun t : strType q (padded []) => K t.2.1 t.1) p.2 :=
    rfl
  rw [hR, hz]
  refine (kron_mulVec_prodVec (listLeft (shoreFamily M) bundleSort pc) (chartLegs M d * (chartLegs M d)ᴴ) pc
    (fun t : strType q [true, false] => K t.2.1 t.1)).trans ?_
  rw [listLeft_mulVec, hp, ← Matrix.mulVec_mulVec]
  funext p
  simp only [Matrix.mulVec, dotProduct, chartHost_apply hpc, mul_assoc, ← Finset.mul_sum]

/-- **The matrix of a vector of the chart read on the lists**: `N_{F v} = Σ_w v(w) χ(e_w)`. -/
theorem hostLegMat_chartHost (hpc : IsPlace M bundleSort pc) (v : stringWire d chartWord → ℂ) :
    hostLegMat (M := M) (chartHost M d bundleSort pc *ᵥ v) = ∑ w, v w • chartMat (M := M) w := by
  ext i j
  simp only [hostLegMat, Matrix.of_apply, Matrix.mulVec, dotProduct, chartHost_apply hpc, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, chartMat, mul_assoc, ← Finset.mul_sum]
  rw [← Finset.sum_mul, sum_place_bundle hpc, one_mul]
  exact Finset.sum_congr rfl fun w _ => mul_comm _ _

/-- The vector `χ^* vec(Kᵀ)` of the doubled wire, scaled by `√f`: `f Σ_{i, j} conj(ŵ(i, j)) K(i, j)`. -/
theorem sqrt_mul_chartLegs_conjTranspose (K : Matrix (Fin q) (Fin q) ℂ) (w : stringWire d chartWord) :
    rtf * ((chartLegs M d)ᴴ *ᵥ fun t : strType q (padded []) => K t.2.1 t.1) w =
      (fnum pair.rightSupport pair.leftSupport : ℂ) * ∑ i, ∑ j, star (loopHat d true w i j) * Kᵀ i j := by
  have hff : rtf * rtf = (fnum pair.rightSupport pair.leftSupport : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (fnum_pos S.charts.right S.charts.left).le]
  have hs : star rtf = rtf := Complex.conj_ofReal _
  have hχ : ∀ i j : Fin q, chartLegs M d (i, (j, ())) w = rtf * loopHat d true w i j := fun i j => by
    have := congrFun (congrFun (chartMat_eq (M := M) w) i) j
    simpa only [chartMat, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul] using this
  simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply]
  rw [sum_strCons]
  simp only [sum_strCons, sum_strNil, hχ, star_mul', hs, Matrix.transpose_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← hff]
  ring

include xfer roots conj keep positive in
/-- **The passage of the vector of a dual-leg matrix, read on the doubled wire** (Lemma 15.69, the first count): with `z₀ = p_c ⊗ vec(Kᵀ)` and the blocks
`s_{a a'}` of the passage of the host through an object `X` of grade zero,
`N_{s_{a a'} z₀} = Σ_w ((c_{X,𝖢})_{a a'} v₀)(w) ŵ`, `v₀(w) = f Σ_{i, j} conj(ŵ(i, j)) K(i, j)`,
`c_{X,𝖢}` the passage of `X` through the doubled wire and `ŵ = f^{-1/2} χ(e_w)`. -/
theorem hostLegMat_block_dualLeg (lxfer : LocalToFine D period M.X hl hr) (hpc : IsPlace M bundleSort pc)
    (X : GradeZeroRange M d bundleSort pc
      (fun T => Corner.bothSidesFP M xfer roots conj keep positive d bundleSort hpc (padded T)))
    (K : Matrix (strType q [false]) (strType q [false]) ℂ) (a a' : X.Xo) :
    hostLegMat (M := M) (passageBlock (X.pass []) a a' *ᵥ dualLegHostVec (M := M) pc (vdMat K)) =
      ∑ w, (passageBlock (X.loopCross true) a a' *ᵥ
        (fun w : stringWire d chartWord => (fnum pair.rightSupport pair.leftSupport : ℂ) *
          ∑ i, ∑ j, star (loopHat d true w i j) * (vdMat K)ᵀ i j)) w • loopHat d true w := by
  have hp := (isPlace_letterFacts M bundleSort pc hpc).1
  have hEE : E * E = E := returning_idem (shoreKindCharts M) bundleSort pc (padded []) hp
  set F := chartHost M d bundleSort pc with hF
  set SP := stringPass d (finePassOf (Corner.bothSidesFP M xfer roots conj keep positive d bundleSort hpc (padded [])))
    X.word with hSP
  have hpass : X.pass [] = (((1 : Matrix Eh Eh ℂ) ⊗ₖ X.inclᴴ) * SP * (X.incl ⊗ₖ (1 : Matrix Eh Eh ℂ))) *
      ((1 : Matrix X.Xo X.Xo ℂ) ⊗ₖ E) := rfl
  have hblk : ∀ (Q : Matrix (Eh × X.Xo) (X.Xo × Eh) ℂ) (o i : X.Xo),
      passageBlock (Q * ((1 : Matrix X.Xo X.Xo ℂ) ⊗ₖ E)) o i = passageBlock Q o i * E := by
    intro Q o i
    ext y y'
    show (Q * ((1 : Matrix X.Xo X.Xo ℂ) ⊗ₖ E)) (y, o) (i, y') = ∑ y'', Q (y, o) (i, y'') * E y'' y'
    simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply]
  have hcut : passageBlock (X.pass []) a a' = passageBlock (X.pass []) a a' * E := by
    rw [hpass, hblk, Matrix.mul_assoc (passageBlock _ a a'), hEE]
  have hK := X.passHost_chartHost xfer roots conj keep positive lxfer hpc
  have hB := block_intertwine _ _ F hK a a'
  set u := (chartLegs M d)ᴴ *ᵥ fun t : strType q (padded []) => (vdMat K) t.2.1 t.1 with hu
  have hv : (fun w : stringWire d chartWord => (fnum pair.rightSupport pair.leftSupport : ℂ) *
      ∑ i, ∑ j, star (loopHat d true w i j) * (vdMat K)ᵀ i j) = rtf • u := by
    funext w
    rw [Pi.smul_apply, smul_eq_mul, hu, sqrt_mul_chartLegs_conjTranspose]
  rw [hcut, ← Matrix.mulVec_mulVec, returning_mulVec_dualLegHostVec hpc, ← hu, Matrix.mulVec_mulVec, hB,
    ← Matrix.mulVec_mulVec, hostLegMat_chartHost hpc, hv, Matrix.mulVec_smul]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [chartMat_eq, smul_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
  rfl

end Glue

end SymPlGH.Paper.Section15Steps
