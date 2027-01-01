module

public import SymPlGH.Paper.Section15BundlesLabelsActUnit
public import SymPlGH.Paper.Section15CentreBundleChannel
public import SymPlGH.Paper.Section15CentreCountKraus
public import SymPlGH.Paper.Section15StepsLiftsPsiHostAction

/-!
# Lemma 15.69, the first count: the slices of the labels of a lift on the dual leg

A label `t` of the lift `X^♮` of an object at the place acts on the dual leg `Vᵛ` through `ψ` and the free reading
of the lists (`liftPastDual`), the object acting at the junction by matrices `x̂` read on `Vᵛ` (transposed): the slice
`σ_t(i, j) = α Σ_{g, c, x} liftPastDual((g, c), x; t, j) x̂(c, i)` (`liftDualSlices`). For the bundle of the centre with
`x̂` the matrices of the centre on `V` and `α` the scale of (CA3) these are the slices of Lemma 15.69 (on `Vᵛ`, with the
same traces as their transposes on `V`).

* `freeR_kron_comm`: the free reading carries `1 ⊗ K` on the leg to `1 ⊗ (1 ⊗ K)`;
* `liftDualSlices_channel`: **the map of the slices without the free reading**:
  `Σ_t σ_t K σ_t^* = |α|² Z ψ (1 ⊗ (1 ⊗ K)) ψ^* Z^*`, `Z((g, c), x) = x̂(c, ·)`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Free

variable {F : CodeFamily Bool} {L Y : Type} [Fintype L] [DecidableEq L] [Fintype Y] [DecidableEq Y]

/-- **The free reading carries a matrix of the leg past the lists**: `freeR (1 ⊗ K) = (1 ⊗ (1 ⊗ K)) freeR`. -/
theorem freeR_kron_comm (r : (F.Tup bundleSort → ℂ) → Matrix L L ℂ) (K : Matrix Y Y ℂ) :
    freeR Y r * ((1 : Matrix L L ℂ) ⊗ₖ K) =
      ((1 : Matrix L L ℂ) ⊗ₖ ((1 : Matrix (F.Tup bundleSort) (F.Tup bundleSort) ℂ) ⊗ₖ K)) * freeR Y r := by
  have hins : ∀ g, insH (F := F) Y g * K = ((1 : Matrix (F.Tup bundleSort) (F.Tup bundleSort) ℂ) ⊗ₖ K) * insH Y g := by
    intro g
    ext ⟨g', y⟩ y'
    have l : (insH (F := F) Y g * K) (g', y) y' = if g' = g then K y y' else 0 := by
      rw [Matrix.mul_apply, Finset.sum_eq_single y (fun u _ hu => by simp [insH, Ne.symm hu]) (by simp)]
      by_cases hg : g' = g <;> simp [insH, hg]
    have r : (((1 : Matrix (F.Tup bundleSort) (F.Tup bundleSort) ℂ) ⊗ₖ K) * insH Y g) (g', y) y' =
        if g' = g then K y y' else 0 := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single g
        (fun x _ hx => Finset.sum_eq_zero fun x1 _ => by simp [insH, hx]) (by simp),
        Finset.sum_eq_single y' (fun x1 _ hx => by simp [insH, hx]) (by simp)]
      by_cases hg : g' = g <;> simp [insH, Matrix.kroneckerMap_apply, hg]
    rw [l, r]
  simp only [freeR, Matrix.sum_mul, Matrix.mul_sum, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, hins]

end Free

section Lift

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : SymPlGH.Evaluation.Odd.Record.ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period}
  {finite : C.HasFiniteRawType} [Nonempty pair.rightSupport] [Nonempty pair.leftSupport]
  {M : pair.ShoreMatrices C finite S.charts} {pc : CodeFamily.Tup (shoreFamily M) bundleSort → ℂ}
  {Xo : Type} [Fintype Xo] [DecidableEq Xo]
  {cX : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) bundleSort × strType q (padded T)) × Xo)
    (Xo × (CodeFamily.Tup (shoreFamily M) bundleSort × strType q (padded T))) ℂ}

local notation "G" => CodeFamily.Tup (shoreFamily M) bundleSort
local notation "Vd" => strType q [false]

/-- **The matrices `x̂` of the object read at the junction on the dual leg**:
`Z(i; (g, c), x) = x̂(c, i)`, the same at every list `g`. -/
def junctionRead (hat : Xo → Matrix (Fin q) (Fin q) ℂ) : Matrix Vd ((G × Vd) × Xo) ℂ :=
  Matrix.of fun i p => hat p.2 p.1.2.1 i.1

/-- **The slices of the labels of a lift on the dual leg**: `σ_t(i, j) = α Σ_{g, c, x} liftPastDual((g, c), x; t, j)
x̂(c, i)`. -/
def liftDualSlices (Y : PlaceLift (M := M) (sort := bundleSort) (pc := pc) Xo cX) (α : ℂ)
    (hat : Xo → Matrix (Fin q) (Fin q) ℂ) (t : Y.Λ.L) : Matrix Vd Vd ℂ :=
  actSlices (α • (junctionRead hat * liftPastDual Y)) t

/-- **The map of the slices of a lift on the dual leg, without the free reading** (Lemma 15.69):
`Σ_t σ_t K σ_t^* = |α|² Z ψ (1 ⊗ (1 ⊗ K)) ψ^* Z^*`. -/
theorem liftDualSlices_channel (hpc : IsPlace M bundleSort pc)
    (Y : PlaceLift (M := M) (sort := bundleSort) (pc := pc) Xo cX) (α : ℂ) (hat : Xo → Matrix (Fin q) (Fin q) ℂ)
    (K : Matrix Vd Vd ℂ) :
    ∑ t, liftDualSlices Y α hat t * K * (liftDualSlices Y α hat t)ᴴ =
      (α * star α) • (junctionRead (M := M) hat * (Y.Λ.ψ * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ
        ((1 : Matrix G G ℂ) ⊗ₖ K)) * Y.Λ.ψᴴ) * (junctionRead (M := M) hat)ᴴ) := by
  have hM := shoreFamily_mixedLiteral (M := M)
  have hfree := free_sandwich Y.Λ.ψ (freeR Vd Y.Λ.bim.r)
    (freeR Vd Y.Λ.bim.r * (freeR Vd Y.Λ.bim.r)ᴴ) K ((1 : Matrix G G ℂ) ⊗ₖ K)
    (freeR_kron_comm Y.Λ.bim.r K) rfl (by rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose])
    (by rw [freeR_range hM Y.Λ.bim.isRightActionOf (bimod_r_point_herm hM Y.Λ.bim)]; exact psi_balance hpc Y)
  unfold liftDualSlices
  rw [actSlices_channel, liftPastDual]
  simp only [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.conjTranspose_mul]
  rw [← hfree]
  congr 1
  · ring
  · simp only [Matrix.mul_assoc]

/-- **`ψ` is cut at the place on its input**: `ψ (1 ⊗ Q) = ψ`, `Q` the cut of the leg `H`. -/
theorem psi_legHs_cut (hpc : IsPlace M bundleSort pc) (Y : PlaceLift (M := M) (sort := bundleSort) (pc := pc) Xo cX) :
    Y.Λ.ψ * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ legHs (shoreKindCharts M) bundleSort pc) = Y.Λ.ψ := by
  have hQ := (isPlace_legs hpc).2.1
  set P := legHs (shoreKindCharts M) bundleSort pc ⊗ₖ (1 : Matrix Xo Xo ℂ) with hP
  have hPP : P * P = P := by rw [hP, ← Matrix.mul_kronecker_mul, hQ, Matrix.one_mul]
  have hPh : Pᴴ = P := by
    have := congrArg Matrix.conjTranspose Y.Λ.ψ_range
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] at this
    rw [← this, Y.Λ.ψ_range]
  have hPψ : P * Y.Λ.ψ = Y.Λ.ψ := by
    have h0 : (Y.Λ.ψ - P * Y.Λ.ψ) * (Y.Λ.ψ - P * Y.Λ.ψ)ᴴ = 0 := by
      have e1 : Y.Λ.ψ * (P * Y.Λ.ψ)ᴴ = P := by
        rw [Matrix.conjTranspose_mul, hPh, ← Matrix.mul_assoc, Y.Λ.ψ_range, hPP]
      have e2 : P * Y.Λ.ψ * Y.Λ.ψᴴ = P := by rw [Matrix.mul_assoc, Y.Λ.ψ_range, hPP]
      have e3 : P * Y.Λ.ψ * (P * Y.Λ.ψ)ᴴ = P := by
        rw [Matrix.conjTranspose_mul, hPh, ← Matrix.mul_assoc, e2, hPP]
      rw [Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Y.Λ.ψ_range, e1, e2, e3]
      rw [← hP]
      abel
    have h1 := (Matrix.conjTranspose_mul_self_eq_zero (A := (Y.Λ.ψ - P * Y.Λ.ψ)ᴴ)).1
      (by rw [Matrix.conjTranspose_conjTranspose]; exact h0)
    have h2 := congrArg Matrix.conjTranspose h1
    rw [Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_zero, sub_eq_zero] at h2
    exact h2.symm
  calc Y.Λ.ψ * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ legHs (shoreKindCharts M) bundleSort pc)
      = Y.Λ.ψ * (balanceWith bundleSort Y.Λ.bim.r (adjLeft (Y := strType q [false]) (shoreFamily M) bundleSort) *
          ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ legHs (shoreKindCharts M) bundleSort pc)) := by
        rw [← Matrix.mul_assoc, psi_balance hpc Y]
    _ = P * Y.Λ.ψ := by rw [← Y.Λ.ψ_source, ← Matrix.mul_assoc, Y.Λ.ψ_range]
    _ = Y.Λ.ψ := hPψ

/-- **The map of the slices on the dual leg, read on the host** (Lemma 15.69): when the cut of `1 ⊗ K` is
`√c` times the contraction `B_z` with a vector `z` of the host, the map of the slices is
`|α|² √c Z [B_{s_{a a'} z}] Z^*`, `s` the blocks of the passage of the host through the object. -/
theorem liftDualSlices_channel_host (hpc : IsPlace M bundleSort pc)
    (Y : PlaceLift (M := M) (sort := bundleSort) (pc := pc) Xo cX) {c : ℝ} (H : HostHyps pc c (cX []))
    (α : ℂ) (hat : Xo → Matrix (Fin q) (Fin q) ℂ) (K : Matrix Vd Vd ℂ)
    (z : CodeFamily.Tup (shoreFamily M) bundleSort × strType q (padded []) → ℂ)
    (hz : legHs (shoreKindCharts M) bundleSort pc * ((1 : Matrix G G ℂ) ⊗ₖ K) *
      legHs (shoreKindCharts M) bundleSort pc = ((Real.sqrt c : ℝ) : ℂ) • hostActH M bundleSort pc c z) :
    ∑ t, liftDualSlices Y α hat t * K * (liftDualSlices Y α hat t)ᴴ =
      (α * star α * ((Real.sqrt c : ℝ) : ℂ)) • (junctionRead (M := M) hat *
        (Matrix.of fun p p' => hostActH M bundleSort pc c (passageBlock (cX []) p.2 p'.2 *ᵥ z) p.1 p'.1) *
        (junctionRead (M := M) hat)ᴴ) := by
  rw [liftDualSlices_channel hpc Y α hat K,
    psi_cut_sandwich Y.Λ.ψ _ _ _ _ H.hQh (psi_legHs_cut hpc Y) hz,
    psi_hostAct_sandwich Y.Λ.ψ (legHs (shoreKindCharts M) bundleSort pc) (hostActH M bundleSort pc c)
      (fun a k => passageBlock (cX []) a k) (fun a z => psi_host_forward Y H z a) Y.Λ.ψ_range
      (fun z => hostActH_Qcut H.hQi H.hPi z) z]
  rw [Matrix.mul_smul, Matrix.smul_mul, smul_smul]

/-- **A matrix of the dual leg as a vector of the host** (Lemma 15.69): `z₀ = p_c ⊗ vec(Kᵀ)`, the leg indices in the
order `[true, false]` of the host string, `z₀(g, (a, b)) = p_c(g) K(b, a)`. -/
def dualLegHostVec (pc : G → ℂ) (K : Matrix (Fin q) (Fin q) ℂ) :
    CodeFamily.Tup (shoreFamily M) bundleSort × strType q (padded []) → ℂ :=
  fun p => pc p.1 * K p.2.2.1 p.2.1
