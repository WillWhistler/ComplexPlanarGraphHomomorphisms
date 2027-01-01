module

public import SymPlGH.Paper.Section15Lemma1567
public import SymPlGH.Paper.Section15StepsPiecesScalar
public import SymPlGH.Paper.Section15CutsNumberingAlgebra
public import SymPlGH.Paper.Section13StepsBimoduleMaps

@[expose] public section

/-!
# Lemma 15.70 (Step 7: the scalar law) at the algebra of numberings of the family of (5c)

The algebra `𝒩` of numberings of a family of codes, in the coordinates of a resolution `R` of its regular frame
(`frobRegAlg R`), with the adjoint `η^* = l(η)^* 1`, is an algebra in coordinates with its laws
(`frobNumberingAlgebra`, `frobNumberingAlgebra_laws`): associative and unital, and the adjoint of a left
multiplication is the left multiplication by the adjoint, since `𝒩` is a special dagger Frobenius algebra.

* `lemma_15_70_printed`: **Lemma 15.70** at the algebra of numberings of the family of (5c) (`jointFamily` of the
  bundles `partCFamily` with `𝒞_L` and `𝒞_R`, Lemma 15.67), for every numbering of the family.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Codes
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

/-! ### The algebra of numberings of a family as an algebra in coordinates -/

section Bridge

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : FrobCodeFamily σ} {C : F.Coords} {n : ℕ}
  (R : C.FrameResolution n)

/-- **The algebra `𝒩` of numberings of a family** in coordinates: the product and the unit of `frobRegAlg R`, and the
adjoint `η^* = l(η)^* 1`. -/
def frobNumberingAlgebra : NumberingAlgebra (Fin n) where
  mul := (frobRegAlg R).mul
  unit := (frobRegAlg R).unit
  star := regAlgStar (frobRegAlg R)

theorem frobNumberingAlgebra_nlmul (x : Fin n → ℂ) :
    (frobNumberingAlgebra R).nlmul x = leftMulR (frobRegAlg R) x := rfl

theorem frobNumberingAlgebra_nrmul (x : Fin n → ℂ) :
    (frobNumberingAlgebra R).nrmul x = rightMulR (frobRegAlg R) x := rfl

theorem frobNumberingAlgebra_nprod (x y : Fin n → ℂ) :
    (frobNumberingAlgebra R).nprod x y = regAlgProd (frobRegAlg R) x y := by
  funext i
  simp only [NumberingAlgebra.nprod, regAlgProd, Fintype.sum_prod_type]
  rfl

/-- The adjoint of a left multiplication of `𝒩` is the left multiplication by the adjoint. -/
theorem frobRegAlg_leftMulR_adj (x : Fin n → ℂ) :
    (leftMulR (frobRegAlg R) x)ᴴ = leftMulR (frobRegAlg R) (regAlgStar (frobRegAlg R) x) := by
  have hx : leftMulR (frobRegAlg R) x ∈
      SymPlGH.Evaluation.Odd.Fine.regularAlg (C.compMul R.ι) R.frobenius :=
    StepsBimoduleMaps.leftMulR_intertwines (frobRegAlg R) (frobRegAlg_assoc R) x
  have hs : (leftMulR (frobRegAlg R) x)ᴴ * (frobRegAlg R).mul =
      (frobRegAlg R).mul * ((leftMulR (frobRegAlg R) x)ᴴ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) :=
    star_mem hx
  exact StepsBimoduleMaps.eq_leftMulR_of_intertwines (frobRegAlg R) _ hs

/-- **The laws of `𝒩`**: associative, unital on both sides, and `l(η)^* = l(η^*)`. -/
theorem frobNumberingAlgebra_laws : (frobNumberingAlgebra R).Laws where
  assoc a b c := by
    have hc : (frobNumberingAlgebra R).nlmul a * (frobNumberingAlgebra R).nrmul c =
        (frobNumberingAlgebra R).nrmul c * (frobNumberingAlgebra R).nlmul a :=
      StepsBimoduleMaps.leftMulR_mul_rightMulR (frobRegAlg R) (frobRegAlg_assoc R) a c
    calc (frobNumberingAlgebra R).nprod ((frobNumberingAlgebra R).nprod a b) c
        = (frobNumberingAlgebra R).nrmul c *ᵥ ((frobNumberingAlgebra R).nlmul a *ᵥ b) := by
          rw [NumberingAlgebra.nrmul_mulVec, NumberingAlgebra.nlmul_mulVec]
      _ = (frobNumberingAlgebra R).nlmul a *ᵥ ((frobNumberingAlgebra R).nrmul c *ᵥ b) := by
          rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hc]
      _ = (frobNumberingAlgebra R).nprod a ((frobNumberingAlgebra R).nprod b c) := by
          rw [NumberingAlgebra.nrmul_mulVec, NumberingAlgebra.nlmul_mulVec]
  unit_nprod a := by
    funext i
    simp only [NumberingAlgebra.nprod, Fintype.sum_prod_type]
    change ∑ x, ∑ y, (frobRegAlg R).mul i (x, y) * (frobRegAlg R).unit x * a y = a i
    rw [Finset.sum_comm]
    have h : ∀ y, ∑ x, (frobRegAlg R).mul i (x, y) * (frobRegAlg R).unit x * a y =
        (∑ x, (frobRegAlg R).unit x * (frobRegAlg R).mul i (x, y)) * a y := fun y => by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
    simp only [h, (frobRegAlg R).unit_mul, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true]
  nprod_unit a := by
    funext i
    simp only [NumberingAlgebra.nprod, Fintype.sum_prod_type]
    change ∑ x, ∑ y, (frobRegAlg R).mul i (x, y) * a x * (frobRegAlg R).unit y = a i
    have h : ∀ x, ∑ y, (frobRegAlg R).mul i (x, y) * a x * (frobRegAlg R).unit y =
        (∑ y, (frobRegAlg R).unit y * (frobRegAlg R).mul i (x, y)) * a x := fun x => by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
    simp only [h, frobRegAlg_mul_unit R, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true]
  nlmul_adj a := frobRegAlg_leftMulR_adj R a

end Bridge

/-! ### Lemma 15.70 at the family of (5c) -/

section Printed

open SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Record SymPlGH.Paper.OneRestriction SymPlGH.Paper.Renumberings
  SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine
  SymPlGH.Evaluation.Odd.Structure SymPlGH.TwoSorted SymPlGH.Evaluation.Frames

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
  {pc : (shoreFamily M).Tup bundleSort → ℂ}

/-- **Lemma 15.70 (Step 7: the scalar law)**, at the algebra `𝒩` of numberings of the family of (5c): the bundles of
the grades, of the centre, of `J` and of `J′` with `𝒞_L` and `𝒞_R` (`jointFamily`, Lemma 15.67), in the coordinates
of every numbering of the family (coordinates `Cs` and a resolution `R` of the regular frame). Let the realisable
maps of `𝒩` to itself form a class `Re` closed under composition and scalar multiples, with (PF): a positive
semidefinite realisable map is a nonnegative multiple of an orthogonal projection. Let `k` be a minimal realisable
central projection of `𝒩`. A positive semidefinite realisable map of `𝒩` to itself that commutes with the two
actions is the multiplication by `x = λ v` with `λ ≥ 0` and `v` a central projection, realisable when `x ≠ 0`; and
there is a number `ω_k(x) ≥ 0` with `x k = ω_k(x) k` and `x k' = ω_k(x) k'` for every central projection `k' ≤ k`,
realisable or not (15.scalar). -/
theorem lemma_15_70_printed_core (hpc : IsPlace M bundleSort pc) (lxfer : LocalToFine D period M.X hl hr)
    (Cs : (jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)).Coords) {n : ℕ}
    (R : Cs.FrameResolution n) {Re : Matrix (Fin n) (Fin n) ℂ → Prop}
    (hRe : NumberingAlgebra.RealisableEndos Re) {k : Fin n → ℂ}
    (hk : (frobNumberingAlgebra R).MinimalRealisable Re k)
    {T : Matrix (Fin n) (Fin n) ℂ} (hT : Re T) (hpos : T.PosSemidef)
    (hlT : ∀ a, T * leftMulR (frobRegAlg R) a = leftMulR (frobRegAlg R) a * T)
    (hrT : ∀ a, T * rightMulR (frobRegAlg R) a = rightMulR (frobRegAlg R) a * T) :
    ∃ x : Fin n → ℂ, T = leftMulR (frobRegAlg R) x ∧ (frobNumberingAlgebra R).IsCentralElem x ∧
      (∃ (l : ℝ) (v : Fin n → ℂ), 0 ≤ l ∧ (frobNumberingAlgebra R).IsCentralProj v ∧ x = (l : ℂ) • v ∧
        (x ≠ 0 → Re (leftMulR (frobRegAlg R) v))) ∧
      ∃ ω : ℝ, 0 ≤ ω ∧ regAlgProd (frobRegAlg R) x k = (ω : ℂ) • k ∧
        ∀ k', (frobNumberingAlgebra R).IsCentralProj k' → (frobNumberingAlgebra R).Le k' k →
          regAlgProd (frobRegAlg R) x k' = (ω : ℂ) • k' := by
  obtain ⟨x, hx, hc, hlv, ω, hω, hxk, hxk'⟩ :=
    NumberingAlgebra.scalar_law (frobNumberingAlgebra_laws R) hRe hk hT hpos hlT hrT
  refine ⟨x, hx, hc, hlv, ω, hω, ?_, fun k' h1 h2 => ?_⟩
  · rw [← frobNumberingAlgebra_nprod]; exact hxk
  · rw [← frobNumberingAlgebra_nprod]; exact hxk' k' h1 h2

end Printed

end SymPlGH.Paper.Section15Steps
