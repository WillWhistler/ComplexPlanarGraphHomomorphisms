module

public import SymPlGH.Paper.Section15BundlesKeptPassages
public import SymPlGH.Paper.Section15StepsBundlesPairRealised
public import SymPlGH.Paper.Section15StepsBundlesStringPass
public import SymPlGH.Evaluation.Odd.Record.Adjoined.AdjoinedMergeNatural

/-!
# Section 15.11, Lemma 15.57: the passage of a bundle through one leg, read through its realisation

For a bundle `X̲` with its realisation `ρ̲_X` (Lemma 15.46, `bundleReal`) and one leg `V` (`true`) or `Vᵛ` (`false`),
the passage `R̲_{X,V}` read through the realisation on the tensor product,
`ν_X⁻¹ (1 ⊗ ρ̲_X) R̲_{X,V} (ρ̲_X^* ⊗ 1)`, is a realisable map from `𝒞_L 𝒞_R T_X ⊗ V` to `V ⊗ 𝒞_L 𝒞_R T_X`
(proof of Lemma 15.57). It is the passage read over `𝒪` (`bundlePass_realisable`) cut by the insertions of the unit
of `𝒪` beside the leg, `E_L = ε_{V,T_X} (𝟙 ⊗ 1)` and `E_R = ε_{T_X,V} (1 ⊗ 𝟙)`: the unit passes the passage of the list
wire through the leg literally, and the products over `𝒪` fix the identifications of the free modules.

* `legUnitL`, `legUnitR`, `framePassage_legUnitL`: the unit of `𝒪` beside a wire, and its passage;
* `unitIns_left_free`, `unitIns_right_free`: the products over `𝒪` read on the inserted units;
* `bundleLeg_tensor_realisable`: **the passage of a bundle through one leg is realisable on the tensor product**.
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

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open WordChart
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Units

variable {F : CodeFamily Bool} (hM : MixedLiteral F)

local notation "G" => F.Tup bundleSort

variable (Yt : Type) [Fintype Yt] [DecidableEq Yt]

/-- **The unit of `𝒪` on the left of a wire**, `y ↦ 𝟙 ⊗ y`. -/
def legUnitL : Matrix (G × Yt) Yt ℂ := Matrix.of fun p y => if p.2 = y then 1 else 0

/-- **The unit of `𝒪` on the right of a wire**, `y ↦ y ⊗ 𝟙`. -/
def legUnitR : Matrix (Yt × G) Yt ℂ := Matrix.of fun p y => if p.1 = y then 1 else 0

variable {Yt}

/-- The unit of `𝒪` is the vector of ones. -/
theorem frameUnit_bundle_apply (z : G) : F.frameUnit bundleSort z = 1 := by
  rw [bundleUnit_eq]
  simp [Finset.sum_apply, Pi.single_apply]

/-- **The unit of `𝒪` passes the passage of the list wire literally**: `c (𝟙 ⊗ y) = y ⊗ 𝟙`. -/
theorem framePassage_legUnitL (P : F.Carrier Yt) :
    F.framePassage P bundleSort * legUnitL (F := F) Yt = legUnitR (F := F) Yt := by
  ext ⟨y₁, v⟩ y₃
  have h := congrFun (SymPlGH.Evaluation.Odd.Codes.FrameChain.framePassage_elem_unit F P bundleSort y₁ y₃) v
  simp only [Matrix.mulVec, dotProduct, SymPlGH.Evaluation.Odd.Codes.strandBlock,
    frameUnit_bundle_apply, mul_one] at h
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [legUnitL, legUnitR, Matrix.of_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  rw [h]
  split_ifs <;> simp [frameUnit_bundle_apply]

theorem legUnitR_adj_insHR (g : G) : (legUnitR (F := F) Yt)ᴴ * insHR Yt g = 1 := by
  ext y y'
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [legUnitR, insHR, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single y' (fun z _ hz => by simp [hz]) (by simp)]
  rw [Finset.sum_eq_single g (fun z _ hz => by simp [hz]) (by simp)]
  by_cases e : y = y'
  · subst e; simp
  · simp [e, Ne.symm e]

theorem legUnitL_adj_insH (g : G) : (legUnitL (F := F) Yt)ᴴ * insH Yt g = 1 := by
  ext y y'
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [legUnitL, insH, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single g (fun z _ hz => by simp [hz]) (by simp)]
  rw [Finset.sum_eq_single y' (fun z _ hz => by simp [hz]) (by simp)]
  by_cases e : y = y'
  · subst e; simp
  · simp [e, Ne.symm e]

variable {L Z : Type} [Fintype L] [DecidableEq L] [Fintype Z] [DecidableEq Z]

include hM in
/-- **The product over `𝒪` on the left, read on the inserted unit**: for a map `ρ` carrying the left action `l`
to `aL`, `(𝟙^* ⊗ 1) (r_P ⊗_𝒪 aL) (1 ⊗ ρ) freeL = 1 ⊗ ρ`. -/
theorem unitIns_left_free (P : F.Carrier Yt) {l : (G → ℂ) → Matrix L L ℂ} (hl : IsLeftActionOf bundleSort l)
    (lh : ∀ g, (l (bpt g))ᴴ = l (bpt g)) (aL : (G → ℂ) → Matrix Z Z ℂ) (ρ : Matrix Z L ℂ)
    (hρ : ∀ η, ρ * l η = aL η * ρ) :
    ((legUnitL (F := F) Yt)ᴴ ⊗ₖ (1 : Matrix Z Z ℂ)) * balanceWith bundleSort (adjRight F bundleSort P) aL *
        ((1 : Matrix (G × Yt) (G × Yt) ℂ) ⊗ₖ ρ) * freeL P l =
      (1 : Matrix Yt Yt ℂ) ⊗ₖ ρ := by
  have hb := balance_kron_intertwine bundleSort (adjRight F bundleSort P) aL (adjRight F bundleSort P) l
    (1 : Matrix (G × Yt) (G × Yt) ℂ) ρ (fun η => by rw [Matrix.one_mul, Matrix.mul_one]) hρ
  have hfree : balanceWith bundleSort (adjRight F bundleSort P) l * freeL P l = freeL P l := by
    rw [← freeL_range hM P hl lh, Matrix.mul_assoc, freeL_iso hM P hl lh, Matrix.mul_one]
  have hu : (legUnitL (F := F) Yt)ᴴ * (F.framePassage P bundleSort)ᴴ = (legUnitR (F := F) Yt)ᴴ := by
    rw [← Matrix.conjTranspose_mul, framePassage_legUnitL]
  rw [Matrix.mul_assoc _ (balanceWith _ _ _), hb, ← Matrix.mul_assoc, Matrix.mul_assoc _ _ (freeL P l), hfree,
    ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, freeL, Matrix.mul_sum]
  simp only [← Matrix.mul_kronecker_mul, ← Matrix.mul_assoc, hu, legUnitR_adj_insHR]
  rw [const_kron_sum, ← Matrix.mul_sum, leftAct_sum hl, Matrix.mul_one]

include hM in
/-- **The product over `𝒪` on the right, read on the inserted unit**: for a map `ρ` carrying the right action `r`
to `aR`, `(1 ⊗ 𝟙^*) (aR ⊗_𝒪 l) (ρ ⊗ 1) freeR = ρ ⊗ 1`. -/
theorem unitIns_right_free {r : (G → ℂ) → Matrix L L ℂ} (hr : IsRightActionOf bundleSort r)
    (rh : ∀ g, (r (bpt g))ᴴ = r (bpt g)) (aR : (G → ℂ) → Matrix Z Z ℂ) (ρ : Matrix Z L ℂ)
    (hρ : ∀ η, ρ * r η = aR η * ρ) :
    ((1 : Matrix Z Z ℂ) ⊗ₖ (legUnitL (F := F) Yt)ᴴ) * balanceWith bundleSort aR (adjLeft (Y := Yt) F bundleSort) *
        (ρ ⊗ₖ (1 : Matrix (G × Yt) (G × Yt) ℂ)) * freeR Yt r =
      ρ ⊗ₖ (1 : Matrix Yt Yt ℂ) := by
  have hb := balance_kron_intertwine bundleSort aR (adjLeft (Y := Yt) F bundleSort) r
    (adjLeft (Y := Yt) F bundleSort) ρ (1 : Matrix (G × Yt) (G × Yt) ℂ) hρ
    (fun η => by rw [Matrix.one_mul, Matrix.mul_one])
  have hfree : balanceWith bundleSort r (adjLeft (Y := Yt) F bundleSort) * freeR Yt r = freeR Yt r := by
    rw [← freeR_range hM hr rh, Matrix.mul_assoc, freeR_iso hM hr rh, Matrix.mul_one]
  rw [Matrix.mul_assoc _ (balanceWith _ _ _), hb, ← Matrix.mul_assoc, Matrix.mul_assoc _ _ (freeR Yt r), hfree,
    ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, freeR, Matrix.mul_sum]
  simp only [← Matrix.mul_kronecker_mul, legUnitL_adj_insH]
  rw [sum_kron_const, ← Matrix.mul_sum, rightAct_sum hr, Matrix.mul_one]

end Units

section Reindex

variable {A B U : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype U] [DecidableEq U]

/-- The matrix of a bijection `e : B ≃ A`, `J (a, b) = [a = e b]`. -/
def equivCol (e : B ≃ A) : Matrix A B ℂ := Matrix.of fun a b => if a = e b then 1 else 0

/-- **A passage read in other coordinates of its carrier** is the passage sandwiched by the matrix of the bijection. -/
theorem reindexCarrierPassage_eq (e : B ≃ A) (p : Matrix (A × U) (U × A) ℂ) :
    reindexCarrierPassage e p =
      ((equivCol e)ᴴ ⊗ₖ (1 : Matrix U U ℂ)) * p * ((1 : Matrix U U ℂ) ⊗ₖ equivCol e) := by
  ext ⟨b, u⟩ ⟨u', b'⟩
  simp only [reindexCarrierPassage, Matrix.submatrix_apply, Equiv.prodCongr_apply, Prod.map, Equiv.refl_apply,
    Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.conjTranspose_apply, equivCol,
    Matrix.of_apply, Matrix.one_apply, apply_ite star, star_one, star_zero, mul_ite, ite_mul, mul_one, one_mul,
    mul_zero, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_const_zero,
    Finset.sum_ite_irrel]

end Reindex

section Core

variable {Ga Yt Fq Z L Wl Wr : Type} [Fintype Ga] [DecidableEq Ga] [Fintype Yt] [DecidableEq Yt] [Fintype Fq]
  [DecidableEq Fq] [Fintype Z] [DecidableEq Z] [Fintype L] [DecidableEq L] [Fintype Wl] [DecidableEq Wl]
  [Fintype Wr] [DecidableEq Wr]

/-- **The passage read over `𝒪`, cut by the inserted units, is the passage on the tensor product** (proof of
Lemma 15.57, as algebra): with `E_L = ε_L (u J ⊗ 1)`, `E_R = ε_R (1 ⊗ u J)`, and the products over `𝒪` fixing the
identifications of the free modules on the inserted units, `E_L^* (ν⁻¹ ε_L (1 ⊗ ρ) freeL R freeR^* (ρ^* ⊗ 1) ε_R^*) E_R
= ν⁻¹ (1 ⊗ ρ) (J^* ⊗ 1) R (1 ⊗ J) (ρ^* ⊗ 1)`. -/
theorem legCut_core (ν : ℂ) (eL : Matrix Wl ((Ga × Yt) × Z) ℂ) (eR : Matrix Wr (Z × (Ga × Yt)) ℂ)
    (u : Matrix (Ga × Yt) Yt ℂ) (J : Matrix Yt Fq ℂ) (ρ : Matrix Z L ℂ) (fL : Matrix ((Ga × Yt) × L) (Yt × L) ℂ)
    (fR : Matrix (L × (Ga × Yt)) (L × Yt) ℂ) (Rb : Matrix (Yt × L) (L × Yt) ℂ)
    (hA : (uᴴ ⊗ₖ (1 : Matrix Z Z ℂ)) * (eLᴴ * eL) * ((1 : Matrix (Ga × Yt) (Ga × Yt) ℂ) ⊗ₖ ρ) * fL =
      (1 : Matrix Yt Yt ℂ) ⊗ₖ ρ)
    (hB : ((1 : Matrix Z Z ℂ) ⊗ₖ uᴴ) * (eRᴴ * eR) * (ρ ⊗ₖ (1 : Matrix (Ga × Yt) (Ga × Yt) ℂ)) * fR =
      ρ ⊗ₖ (1 : Matrix Yt Yt ℂ)) :
    (eL * ((u * J) ⊗ₖ (1 : Matrix Z Z ℂ)))ᴴ *
        (ν • (eL * (((1 : Matrix (Ga × Yt) (Ga × Yt) ℂ) ⊗ₖ ρ) * (fL * Rb * fRᴴ) *
          (ρᴴ ⊗ₖ (1 : Matrix (Ga × Yt) (Ga × Yt) ℂ))) * eRᴴ) * (eR * ((1 : Matrix Z Z ℂ) ⊗ₖ (u * J)))) =
      ν • (((1 : Matrix Fq Fq ℂ) ⊗ₖ ρ) * ((Jᴴ ⊗ₖ (1 : Matrix L L ℂ)) * Rb * ((1 : Matrix L L ℂ) ⊗ₖ J)) *
        (ρᴴ ⊗ₖ (1 : Matrix Fq Fq ℂ))) := by
  have hB' : fRᴴ * (ρᴴ ⊗ₖ (1 : Matrix (Ga × Yt) (Ga × Yt) ℂ)) * (eRᴴ * eR) * ((1 : Matrix Z Z ℂ) ⊗ₖ u) =
      ρᴴ ⊗ₖ (1 : Matrix Yt Yt ℂ) := by
    have k := congrArg Matrix.conjTranspose hB
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      Matrix.conjTranspose_conjTranspose] at k
    rw [← k]
    simp only [Matrix.mul_assoc]
  have k1 : (u * J) ⊗ₖ (1 : Matrix Z Z ℂ) = (u ⊗ₖ (1 : Matrix Z Z ℂ)) * (J ⊗ₖ (1 : Matrix Z Z ℂ)) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
  have k2 : (1 : Matrix Z Z ℂ) ⊗ₖ (u * J) = ((1 : Matrix Z Z ℂ) ⊗ₖ u) * ((1 : Matrix Z Z ℂ) ⊗ₖ J) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
  have c1 : (Jᴴ ⊗ₖ (1 : Matrix Z Z ℂ)) * ((1 : Matrix Yt Yt ℂ) ⊗ₖ ρ) =
      ((1 : Matrix Fq Fq ℂ) ⊗ₖ ρ) * (Jᴴ ⊗ₖ (1 : Matrix L L ℂ)) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, Matrix.one_mul,
      Matrix.mul_one]
  have c2 : (ρᴴ ⊗ₖ (1 : Matrix Yt Yt ℂ)) * ((1 : Matrix Z Z ℂ) ⊗ₖ J) =
      ((1 : Matrix L L ℂ) ⊗ₖ J) * (ρᴴ ⊗ₖ (1 : Matrix Fq Fq ℂ)) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, Matrix.one_mul,
      Matrix.mul_one]
  calc (eL * ((u * J) ⊗ₖ (1 : Matrix Z Z ℂ)))ᴴ *
        (ν • (eL * (((1 : Matrix (Ga × Yt) (Ga × Yt) ℂ) ⊗ₖ ρ) * (fL * Rb * fRᴴ) *
          (ρᴴ ⊗ₖ (1 : Matrix (Ga × Yt) (Ga × Yt) ℂ))) * eRᴴ) * (eR * ((1 : Matrix Z Z ℂ) ⊗ₖ (u * J))))
      = ν • ((Jᴴ ⊗ₖ (1 : Matrix Z Z ℂ)) *
          ((uᴴ ⊗ₖ (1 : Matrix Z Z ℂ)) * (eLᴴ * eL) * ((1 : Matrix (Ga × Yt) (Ga × Yt) ℂ) ⊗ₖ ρ) * fL) * Rb *
          (fRᴴ * (ρᴴ ⊗ₖ (1 : Matrix (Ga × Yt) (Ga × Yt) ℂ)) * (eRᴴ * eR) * ((1 : Matrix Z Z ℂ) ⊗ₖ u)) *
          ((1 : Matrix Z Z ℂ) ⊗ₖ J)) := by
        rw [k1, k2]
        simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
          Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
    _ = ν • (((Jᴴ ⊗ₖ (1 : Matrix Z Z ℂ)) * ((1 : Matrix Yt Yt ℂ) ⊗ₖ ρ)) * Rb *
          ((ρᴴ ⊗ₖ (1 : Matrix Yt Yt ℂ)) * ((1 : Matrix Z Z ℂ) ⊗ₖ J))) := by
        rw [hA, hB']
        simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [c1, c2]
        simp only [Matrix.mul_assoc]

end Core

section Bundles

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

local notation "G" => CodeFamily.Tup (shoreFamily M) bundleSort

/-- **The unit of `𝒪` beside one leg**, `y ↦ 𝟙 ⊗ y`, from the leg to `𝒪 ⊗ [b]`. -/
abbrev legUnitIns (b : Bool) : Matrix (G × strType q [b]) (Fin q) ℂ :=
  legUnitL (F := shoreFamily M) (strType q [b]) * equivCol (legEquiv (q := q) b)

include xfer roots conj keep positive in
/-- **The unit of `𝒪` beside one leg is realisable**, from the leg to `𝒞_L 𝒞_R ⊗ [b]`. -/
theorem legUnitIns_realisable (b : Bool) :
    ((shoreKindCharts M).legWord b).Realisable
      (((shoreKindCharts M).listChart bundleSort).tensor ((shoreKindCharts M).legString [b])) (legUnitIns M b) := by
  have hw := legWord_wire (M := M) C positive b
  have h1 := hw.unitLeft
  have h2 := (kindList_unit_realisable M xfer roots bundleSort).tensor (Realisable.unitRight C conj keep hw)
  refine (h1.comp h2).of_eq ?_
  ext ⟨z, y, u⟩ y'
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, coordRelabel_apply,
    Matrix.of_apply, legUnitL, equivCol, legEquiv, Equiv.coe_fn_mk, Equiv.punitProd_apply, Equiv.prodPUnit_apply,
    frameUnit_bundle_apply, one_mul, mul_one, ite_mul, mul_ite, zero_mul, mul_zero, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Fintype.sum_unique, Prod.mk.injEq]
  by_cases e : y = y'
  · subst e; simp
  · simp [e]; exact fun h => e (congrArg (fun p : Fin q × Unit => p.1) h)

include xfer roots conj keep positive in
/-- **Lemma 15.57, the passage of a bundle through one leg, on the tensor product**: read through the realisation
`ρ̲_X` of the bundle, `ν_X⁻¹ (1 ⊗ ρ̲_X) R̲_{X,V} (ρ̲_X^* ⊗ 1)` is a realisable map from `𝒞_L 𝒞_R T_X ⊗ V` to
`V ⊗ 𝒞_L 𝒞_R T_X`, for the leg `V` (`true`) and its dual `Vᵛ` (`false`). -/
theorem bundleLeg_tensor_realisable (lxfer : LocalToFine D period M.X hl hr) (b : Bool) :
    ((((shoreKindCharts M).listChart bundleSort).tensor
        ((shoreKindCharts M).legString (realPow (wordLen B.X.word)))).tensor ((shoreKindCharts M).legWord b)).Realisable
      (((shoreKindCharts M).legWord b).tensor (((shoreKindCharts M).listChart bundleSort).tensor
        ((shoreKindCharts M).legString (realPow (wordLen B.X.word)))))
      ((((placeScale pair B.X.word : ℝ) : ℂ)⁻¹) •
        (((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ bundleReal M xfer roots conj keep positive d hpc B.X B.i B.hi B.hii) *
          reindexCarrierPassage (legEquiv b) (bundlePassB M xfer roots conj keep positive d B [b]) *
          ((bundleReal M xfer roots conj keep positive d hpc B.X B.i B.hi B.hii)ᴴ ⊗ₖ
            (1 : Matrix (Fin q) (Fin q) ℂ)))) := by
  set n := wordLen B.X.word with hn
  set ρ := bundleReal M xfer roots conj keep positive d hpc B.X B.i B.hi B.hii with hρdef
  set ν := placeScale pair B.X.word with hν
  have hM := shoreFamily_mixedLiteral (M := M)
  obtain ⟨hR, hP⟩ := longer_baseRealisation M xfer roots conj keep positive d bundleSort hpc B.X B.i B.hi B.hii
  have hR' : IsRealisation B.base n ρ ν := hR
  have hP' : PassagesRealised B.base n ρ ν := hP
  have hQ := bundlePass_realisable hM B.base hP' [b]
  have hu := legUnitIns_realisable M xfer roots conj keep positive b
  have hwn := ((listChart_wire (M := M) xfer positive bundleSort).tensor
    (legString_wire (M := M) C positive (realPow n))).of_eq Matrix.one_kronecker_one
  have hER := (hwn.tensor hu).comp
    (kindList_strConcat_realisable M xfer roots conj keep bundleSort positive (realPow n) [b])
  have hEL := (hu.tensor hwn).comp
    (kindList_strConcat_realisable M xfer roots conj keep bundleSort positive [b] (realPow n))
  have total := (hER.comp hQ).comp (hEL.adjoint C conj keep)
  refine total.of_eq ?_
  have hA := unitIns_left_free hM ((shoreKindCharts M).strCarrier [b]) B.base.Λ.bim.isLeftActionOf
    (bimod_l_single_herm hM B.base.Λ.bim) (adjLeft (Y := strType q (realPow n)) (shoreFamily M) bundleSort) ρ
    (fun η => (hR'.2.2.1 η).1)
  have hB := unitIns_right_free (Yt := strType q [b]) hM B.base.Λ.bim.isRightActionOf
    (bimod_r_single_herm hM B.base.Λ.bim)
    (adjRight (shoreFamily M) bundleSort ((shoreKindCharts M).strCarrier (realPow n))) ρ
    (fun η => (hR'.2.2.1 η).2)
  rw [← strConcat_adjoint_mul_succ (shoreKindCharts M) bundleSort [b] (realPow n)] at hA
  rw [← strConcat_adjoint_mul_succ (shoreKindCharts M) bundleSort (realPow n) [b]] at hB
  rw [reindexCarrierPassage_eq]
  unfold bundlePassRealised
  exact legCut_core _ _ _ _ _ ρ _ _ _ hA hB

end Bundles

end SymPlGH.Paper.Section15Steps
