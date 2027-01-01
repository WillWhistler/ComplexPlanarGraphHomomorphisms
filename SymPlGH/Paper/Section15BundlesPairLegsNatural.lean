module

public import SymPlGH.Paper.Section15BundlesPairLegsFirst

/-!
# Section 15.11, Lemma 15.57: the bundle passing the coarse numbers and a string of legs is natural for the anchored
maps

For a map `f : 𝒪 ⊗ T → 𝒪 ⊗ T'`, its extension `f̂ = 1 ⊗ f` to `(𝒪 ⊗ 𝒪) ⊗ T` (the identity at the first numbers,
`pairHat`) carries the insertion `D = 𝟙 ⊗ ·` of `𝒪 ⊗ T` at the second numbers: `f̂ D_T = D_{T'} f` and
`D_{T'}^* f̂ = f D_T^*`. So if the lift at the first numbers carries `f̂` (the anchor rule), the compressed passage
`(D ⊗ I)^* R_{X_1,T} (I ⊗ D)` of `bundleFirst_compress_pairLegs` is natural for `f` (`compress_natural_of_anchor`,
`bundlePairLegs_natural`): the passage of the bundle through the coarse numbers and then the string,
`((1 ⊗ τ_X)(c ⊗ 1))^* (R̲_{X,T} ⊗ 1)(1 ⊗ c)`, commutes with `f`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Generic

variable {W W' V V' U L : Type} [Fintype W] [DecidableEq W] [Fintype W'] [DecidableEq W'] [Fintype V]
  [DecidableEq V] [Fintype V'] [DecidableEq V'] [Fintype U] [DecidableEq U] [Fintype L] [DecidableEq L]

/-- **A compressed passage is natural for a map carried by the compressions** when the passage is natural for its
extension: from `A' (1 ⊗ f̂) = (f̂ ⊗ 1) A`, `f̂ D = D' f` and `D'^* f̂ = f D^*`,
`(D' ⊗ I)^* A' (I ⊗ D') (1 ⊗ f) = (f ⊗ 1) (D ⊗ I)^* A (I ⊗ D)`. -/
theorem compress_natural_of_anchor (A : Matrix (W × U) (U × W) ℂ) (A' : Matrix (W' × U) (U × W') ℂ)
    (Dm : Matrix W V ℂ) (Dm' : Matrix W' V' ℂ) (ins : Matrix U L ℂ) (f : Matrix V' V ℂ) (fh : Matrix W' W ℂ)
    (hA : A' * ((1 : Matrix U U ℂ) ⊗ₖ fh) = (fh ⊗ₖ (1 : Matrix U U ℂ)) * A)
    (h1 : fh * Dm = Dm' * f) (h2 : Dm'ᴴ * fh = f * Dmᴴ) :
    (Dm' ⊗ₖ ins)ᴴ * A' * (ins ⊗ₖ Dm') * ((1 : Matrix L L ℂ) ⊗ₖ f) =
      (f ⊗ₖ (1 : Matrix L L ℂ)) * ((Dm ⊗ₖ ins)ᴴ * A * (ins ⊗ₖ Dm)) := by
  have e1 : (ins ⊗ₖ Dm') * ((1 : Matrix L L ℂ) ⊗ₖ f) = ((1 : Matrix U U ℂ) ⊗ₖ fh) * (ins ⊗ₖ Dm) := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, h1]
  have e2 : (Dm' ⊗ₖ ins)ᴴ * (fh ⊗ₖ (1 : Matrix U U ℂ)) = (f ⊗ₖ (1 : Matrix L L ℂ)) * (Dm ⊗ₖ ins)ᴴ := by
    rw [conjTranspose_kronecker, conjTranspose_kronecker, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one,
      Matrix.one_mul, h2]
  rw [Matrix.mul_assoc, e1, ← Matrix.mul_assoc, Matrix.mul_assoc _ A', hA, ← Matrix.mul_assoc, e2]
  simp only [Matrix.mul_assoc]

end Generic

section Hat

variable {F : CodeFamily Bool} {n : ℕ} (σ : Fin n → Bool) {Y Y' : Type} [Fintype Y] [DecidableEq Y] [Fintype Y']
  [DecidableEq Y']

/-- **`f̂ = 1 ⊗ f`**: a map of `𝒪 ⊗ T` extended to `(𝒪 ⊗ 𝒪) ⊗ T` by the identity at the first numbers. -/
def pairHat (f : Matrix (F.Tup σ × Y') (F.Tup σ × Y) ℂ) :
    Matrix (F.Tup (CodeFamily.appendSort σ σ) × Y') (F.Tup (CodeFamily.appendSort σ σ) × Y) ℂ :=
  Matrix.of fun p p' => if (F.tupSplit σ σ p.1).1 = (F.tupSplit σ σ p'.1).1 then
    f ((F.tupSplit σ σ p.1).2, p.2) ((F.tupSplit σ σ p'.1).2, p'.2) else 0

/-- `𝒪 ⊗ T` at the second numbers, constant at the first. -/
def secondIns (Y : Type) [Fintype Y] [DecidableEq Y] :
    Matrix (F.Tup (CodeFamily.appendSort σ σ) × Y) (F.Tup σ × Y) ℂ :=
  Matrix.of fun p q => if (F.tupSplit σ σ p.1).2 = q.1 ∧ p.2 = q.2 then (1 : ℂ) else 0

theorem pairHat_secondIns (f : Matrix (F.Tup σ × Y') (F.Tup σ × Y) ℂ) :
    pairHat σ f * secondIns σ Y = secondIns σ Y' * f := by
  ext ⟨p, y'⟩ ⟨o, y⟩
  rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type, F.sum_tupJoin σ σ]
  simp only [pairHat, secondIns, Matrix.of_apply, F.tupSplit_tupJoin]
  rw [Finset.sum_eq_single (F.tupSplit σ σ p).1 (fun a _ ha => by simp [Ne.symm ha]) (by simp)]
  rw [Finset.sum_eq_single o (fun b _ hb => Finset.sum_eq_zero fun y'' _ => by simp [hb]) (by simp)]
  rw [Finset.sum_eq_single (F.tupSplit σ σ p).2 (fun b _ hb => Finset.sum_eq_zero fun y'' _ => by
    simp [Ne.symm hb]) (by simp)]
  simp

theorem secondIns_adj_pairHat (f : Matrix (F.Tup σ × Y') (F.Tup σ × Y) ℂ) :
    (secondIns σ Y')ᴴ * pairHat σ f = f * (secondIns σ Y)ᴴ := by
  ext ⟨o, y'⟩ ⟨p, y⟩
  rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type, F.sum_tupJoin σ σ]
  simp only [pairHat, secondIns, Matrix.of_apply, Matrix.conjTranspose_apply, F.tupSplit_tupJoin]
  rw [Finset.sum_eq_single (F.tupSplit σ σ p).1 (fun a _ ha => by simp [ha]) (by simp)]
  rw [Finset.sum_eq_single o (fun b _ hb => Finset.sum_eq_zero fun y'' _ => by
    split_ifs with h1 <;> simp_all) (by simp)]
  rw [Finset.sum_eq_single (F.tupSplit σ σ p).2 (fun b _ hb => Finset.sum_eq_zero fun y'' _ => by
    split_ifs <;> simp_all) (by simp)]
  simp

end Hat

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
  {pc : (shoreFamily M).Tup bundleSort → ℂ} {hpc : IsPlace M bundleSort pc}
  (B : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive)
    (d := d) hpc)

/-- `D` is `𝒪 ⊗ T` at the second numbers. -/
theorem pairLegsIns_eq (T : List Bool) : pairLegsIns M T = secondIns bundleSort (strType q T) :=
  blockBraid_longOut_adj_mul_ones bundleSort ((shoreKindCharts M).strCarrier T)

/-- **The passage of the bundle through the coarse numbers and then a string of legs**:
`((1 ⊗ τ_X)(c ⊗ 1))^* (R̲_{X,T} ⊗ 1)(1 ⊗ c) : X̲ ⊗ (𝒪 ⊗ T) → (𝒪 ⊗ T) ⊗ X̲`. -/
abbrev bundlePairLegsPass (T : List Bool) :
    Matrix (((shoreFamily M).Tup bundleSort × strType q T) × B.L) (B.L × ((shoreFamily M).Tup bundleSort × strType q T))
      ℂ :=
  (((1 : Matrix (strType q T) (strType q T) ℂ) ⊗ₖ bundleTauPair M xfer roots conj keep positive d B) *
    ((shoreFamily M).framePassage ((shoreKindCharts M).strCarrier T) bundleSort ⊗ₖ
      (1 : Matrix B.L B.L ℂ)).submatrix
      (Equiv.prodAssoc (strType q T) ((shoreFamily M).Tup bundleSort) B.L).symm id)ᴴ *
  ((bundlePassB M xfer roots conj keep positive d B T ⊗ₖ
      (1 : Matrix ((shoreFamily M).Tup bundleSort) ((shoreFamily M).Tup bundleSort) ℂ)).submatrix
      (Equiv.prodAssoc (strType q T) B.L ((shoreFamily M).Tup bundleSort)).symm
      (Equiv.prodAssoc B.L (strType q T) ((shoreFamily M).Tup bundleSort)).symm *
    ((1 : Matrix B.L B.L ℂ) ⊗ₖ (shoreFamily M).framePassage ((shoreKindCharts M).strCarrier T) bundleSort))

/-- **Lemma 15.57, the passage of a bundle through the coarse numbers and a string of legs is natural for every map
`f : 𝒪 ⊗ T → 𝒪 ⊗ T'` whose extension `1 ⊗ f` the lift at the first numbers carries.** -/
theorem bundlePairLegs_natural {T T' : List Bool}
    (f : Matrix ((shoreFamily M).Tup bundleSort × strType q T') ((shoreFamily M).Tup bundleSort × strType q T) ℂ)
    (ha : anchorRule (BundleData.first M xfer roots conj keep positive d B) T T' (pairHat bundleSort f)) :
    bundlePairLegsPass M xfer roots conj keep positive d B T' * ((1 : Matrix B.L B.L ℂ) ⊗ₖ f) =
      (f ⊗ₖ (1 : Matrix B.L B.L ℂ)) * bundlePairLegsPass M xfer roots conj keep positive d B T := by
  rw [bundlePairLegsPass, bundlePairLegsPass, ← bundleFirst_compress_pairLegs, ← bundleFirst_compress_pairLegs]
  refine compress_natural_of_anchor _ _ _ _ _ f (pairHat bundleSort f) ha ?_ ?_
  · rw [pairLegsIns_eq, pairLegsIns_eq]; exact pairHat_secondIns bundleSort f
  · rw [pairLegsIns_eq, pairLegsIns_eq]; exact secondIns_adj_pairHat bundleSort f

end SymPlGH.Paper.Section15Steps
