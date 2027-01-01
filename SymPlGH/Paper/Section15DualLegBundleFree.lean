module

public import SymPlGH.Paper.Section15DualLegSecondActLegs

/-!
# Lemma 15.57: the passage of the lift of a bundle through a string is natural for the coarse codes

The passage `R_{X,T}` of the lift of a bundle through the string `T` of legs, between the products over `𝒪`, is read
on the free modules by `R̲_{X,T}` (`bundlePass`): `R_{X,T} = freeL R̲_{X,T} freeR^*` (`liftR_eq_free`). The
identifications `freeR : X̲ ⊗ T → X^♮ ⊗ (𝒪 ⊗ T)` and `freeL : T ⊗ X̲ → (𝒪 ⊗ T) ⊗ X^♮` are the insertion of
`m^*(𝟙) = Σ_g e_g ⊗ e_g` (`copyCol`) followed by the right, respectively left, action of `𝒪` on the lift and the passage
of the lists through `T`; all are maps of carriers for the coarse codes, so is `R_{X,T}` (`liftR_hom`). Then the lift
carried past `V` and cut at the place by a natural insertion, read on the realisation and in the string of the object,
is natural (`bundlePsiZ_hom`), in particular `Ψ′` of `J′` (`secondPsiZ_hom`).

* `leftActMap_eq_mul`, `leftActMap_hom`: the left action of `𝒪` as a map of carriers;
* `bundleLeftMap`, `bundleLeftMap_hom`: the left action on a bundle, a map of carriers `𝒪 ⊗ X^♮ → X^♮`;
* `copyCol`, `copyCol_hom`: the coproduct of the unit;
* `freeR_bundle_eq`, `freeR_bundle_hom`, `freeL_bundle_eq`, `freeL_bundle_hom`, `liftR_eq_free`, `liftR_hom`.

Paper: Lemma 15.57; Lemma 15.68; Lemma 15.17(a).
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
  SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Generic

variable {F : CodeFamily Bool} {N : ℕ} (sort : Fin N → Bool) {Y : Type} [Fintype Y] [DecidableEq Y]

local notation "G" => F.Tup sort

/-- **The left action as the product**: `(m ⊗ 1) α`. -/
theorem leftActMap_eq_mul :
    leftActMap (F := F) sort Y =
      (F.frameMul sort ⊗ₖ (1 : Matrix Y Y ℂ)) * CodeFamily.Carrier.assocMat G G Y := by
  ext ⟨x, y⟩ ⟨g', ⟨x', y'⟩⟩
  rw [CodeFamily.Carrier.mul_assocMat_apply]
  simp only [leftActMap, adjLeft, listLeft, leftMulM, Matrix.of_apply, Matrix.kroneckerMap_apply, Pi.single_apply,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- **The left action of the list algebra is a map of carriers** `𝒩 ⊗ (𝒩 ⊗ Y) → 𝒩 ⊗ Y`. -/
theorem leftActMap_hom (P : F.Carrier Y) :
    CodeFamily.Carrier.Hom ((SymPlGH.Paper.Section15.tupCarrier F sort).tensor
        ((SymPlGH.Paper.Section15.tupCarrier F sort).tensor P))
      ((SymPlGH.Paper.Section15.tupCarrier F sort).tensor P) (leftActMap (F := F) sort Y) := by
  rw [leftActMap_eq_mul]
  exact (CodeFamily.Carrier.Hom.assoc _ _ P).comp
    ((SymPlGH.Paper.Section15.frameMul_hom F sort).kron (CodeFamily.Carrier.Hom.id P))

end Generic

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
local notation "Gh" => CodeFamily.Tup (shoreFamily M) bundleSort × strType q [false]
local notation "Gm" => CodeFamily.Tup (shoreFamily M) bundleSort × strType q [true]
local notation "tupC" => SymPlGH.Paper.Section15.tupCarrier (shoreFamily M) bundleSort

section Left

/-- The left action on `H`, beside the string of the object and `M`, as a map `𝒪 ⊗ (H ⊗ (W ⊗ M)) → H ⊗ (W ⊗ M)`. -/
def ambLeftMap : Matrix (Gh × (stringWire d B.X.word × Gm)) (G × (Gh × (stringWire d B.X.word × Gm))) ℂ :=
  (leftActMap (F := shoreFamily M) bundleSort (strType q [false]) ⊗ₖ
      (1 : Matrix (stringWire d B.X.word × Gm) (stringWire d B.X.word × Gm) ℂ)) *
    CodeFamily.Carrier.assocMat G Gh (stringWire d B.X.word × Gm)

theorem ambLeftMap_apply (a a' : Gh × (stringWire d B.X.word × Gm)) (g : G) :
    ambLeftMap M xfer roots conj keep positive d B a (g, a') =
      (adjLeft (Y := strType q [false]) (shoreFamily M) bundleSort (Pi.single g 1) ⊗ₖ
        ((1 : Matrix (stringWire d B.X.word) (stringWire d B.X.word) ℂ) ⊗ₖ (1 : Matrix Gm Gm ℂ))) a a' := by
  obtain ⟨h, w, m⟩ := a
  obtain ⟨h', w', m'⟩ := a'
  rw [ambLeftMap, CodeFamily.Carrier.mul_assocMat_apply]
  simp only [leftActMap, Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Prod.mk.injEq, ite_and,
    mul_ite, mul_one, mul_zero]
  by_cases h1 : w = w' <;> by_cases h2 : m = m' <;> simp [h1, h2]

/-- **The left action on `H ⊗ (W ⊗ M)` is a map of carriers.** -/
theorem ambLeftMap_hom :
    CodeFamily.Carrier.Hom ((tupC).tensor (coarseAmb M d bundleSort B.X.word)) (coarseAmb M d bundleSort B.X.word)
      (ambLeftMap M xfer roots conj keep positive d B) :=
  (CodeFamily.Carrier.Hom.assoc (tupC) (legHCarrier M bundleSort)
      ((wordCarrier M d B.X.word).tensor (legMCarrier M bundleSort))).comp
    ((leftActMap_hom bundleSort ((shoreKindCharts M).strCarrier [false])).kron (CodeFamily.Carrier.Hom.id _))

/-- **The left action on a bundle as a map** `𝒪 ⊗ X^♮ → X^♮`: `e_g ⊗ l ↦ l(e_g) l`. -/
def bundleLeftMap : Matrix B.L (G × B.L) ℂ :=
  Matrix.of fun l' p => B.base.Λ.bim.l (Pi.single p.1 1) l' p.2

set_option maxHeartbeats 1600000 in
theorem bundleLeftMap_eq :
    bundleLeftMap M xfer roots conj keep positive d B =
      (coarseEmbed M d bundleSort B.X.word B.X.incl B.i)ᴴ * ambLeftMap M xfer roots conj keep positive d B *
        ((1 : Matrix G G ℂ) ⊗ₖ coarseEmbed M d bundleSort B.X.word B.X.incl B.i) := by
  ext l' ⟨g, l⟩
  have hR := bundle_bimL_eq_embed M xfer roots conj keep positive d B (Pi.single g 1)
  have hcol : ∀ a, (ambLeftMap M xfer roots conj keep positive d B *
      ((1 : Matrix G G ℂ) ⊗ₖ coarseEmbed M d bundleSort B.X.word B.X.incl B.i)) a (g, l) =
      ((adjLeft (Y := strType q [false]) (shoreFamily M) bundleSort (Pi.single g 1) ⊗ₖ
        ((1 : Matrix (stringWire d B.X.word) (stringWire d B.X.word) ℂ) ⊗ₖ (1 : Matrix Gm Gm ℂ))) *
        coarseEmbed M d bundleSort B.X.word B.X.incl B.i) a l := by
    intro a
    rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_zero,
      Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      ambLeftMap_apply]
  rw [bundleLeftMap, Matrix.of_apply, hR, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_apply, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun a _ => by rw [hcol a]

/-- **The left action of `𝒪` on a bundle is a map of carriers** `𝒪 ⊗ X^♮ → X^♮` for the coarse codes. -/
theorem bundleLeftMap_hom :
    CodeFamily.Carrier.Hom ((tupC).tensor (bundleCodeCarrier M xfer roots conj keep positive d B))
      (bundleCodeCarrier M xfer roots conj keep positive d B) (bundleLeftMap M xfer roots conj keep positive d B) := by
  rw [bundleLeftMap_eq]
  have hJ : CodeFamily.Carrier.Hom (bundleCodeCarrier M xfer roots conj keep positive d B)
      (coarseAmb M d bundleSort B.X.word) (coarseEmbed M d bundleSort B.X.word B.X.incl B.i) := by
    unfold bundleCodeCarrier liftCarrier bundleCarrierOf bundleCarrier
    exact carrierCompress_hom _ _ _ _
  exact ((CodeFamily.Carrier.Hom.id _).kron hJ).comp ((ambLeftMap_hom M xfer roots conj keep positive d B).comp
    hJ.adjoint)

end Left

section Copy

/-- **The coproduct of the unit**, `m^*(𝟙) = Σ_g e_g ⊗ e_g`, as a map `ℂ → 𝒪 ⊗ 𝒪`. -/
def copyCol : Matrix (G × G) Unit ℂ :=
  ((shoreFamily M).frameMul bundleSort)ᴴ * (CodeFamily.Carrier.onesRow G)ᴴ

theorem copyCol_apply (g h : G) (u : Unit) : copyCol M (g, h) u = if g = h then 1 else 0 := by
  have hM := shoreFamily_mixedLiteral (M := M)
  simp only [copyCol, Matrix.mul_apply, Matrix.conjTranspose_apply, CodeFamily.Carrier.onesRow, Matrix.of_apply,
    star_one, mul_one, frameMul_bundleSort hM]
  rw [Finset.sum_eq_single g (fun z _ hz => by simp [Ne.symm hz]) (by simp)]
  by_cases hgh : g = h
  · subst hgh; simp
  · simp [hgh, Ne.symm hgh]

/-- **The coproduct of the unit is a map of carriers** `ℂ → 𝒪 ⊗ 𝒪`. -/
theorem copyCol_hom :
    CodeFamily.Carrier.Hom (CodeFamily.Carrier.unitC (shoreFamily M)) ((tupC).tensor (tupC)) (copyCol M) :=
  (CodeFamily.Carrier.hom_counit (tupC) (tupCarrier_rowUnit bundleSort)).adjoint.comp
    (SymPlGH.Paper.Section15.frameMul_hom (shoreFamily M) bundleSort).adjoint

end Copy

section Free

variable (T : List Bool)

/-- **`freeR` is the insertion of `m^*(𝟙)` followed by the right action.** -/
theorem freeR_bundle_eq :
    freeR (F := shoreFamily M) (strType q T) B.base.Λ.bim.r =
      (bundleRightMap M xfer roots conj keep positive d B ⊗ₖ (1 : Matrix (G × strType q T) (G × strType q T) ℂ)) *
        CodeFamily.Carrier.assocMat B.L G (G × strType q T) *
        ((1 : Matrix B.L B.L ℂ) ⊗ₖ (CodeFamily.Carrier.assocMat G G (strType q T))ᴴ) *
        ((1 : Matrix B.L B.L ℂ) ⊗ₖ ((copyCol M ⊗ₖ (1 : Matrix (strType q T) (strType q T) ℂ)) *
          (CodeFamily.Carrier.leftUnitorMat (strType q T))ᴴ)) := by
  ext ⟨l', ⟨g, y'⟩⟩ ⟨l, y⟩
  simp only [freeR, insH, bpt, Matrix.sum_apply, Matrix.kroneckerMap_apply, Matrix.of_apply]
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_unique, Matrix.kroneckerMap_apply,
    Matrix.one_apply, CodeFamily.Carrier.assocMat, CodeFamily.Carrier.leftUnitorMat, Matrix.conjTranspose_apply,
    Matrix.of_apply, star_ite, star_one, star_zero, copyCol_apply, bundleRightMap, Prod.mk.injEq, ite_and,
    mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]

/-- **`freeR` is a map of carriers** `X̲ ⊗ T → X^♮ ⊗ (𝒪 ⊗ T)`. -/
theorem freeR_bundle_hom :
    CodeFamily.Carrier.Hom ((bundleCodeCarrier M xfer roots conj keep positive d B).tensor
        ((shoreKindCharts M).strCarrier T))
      ((bundleCodeCarrier M xfer roots conj keep positive d B).tensor (legStrCar M T))
      (freeR (F := shoreFamily M) (strType q T) B.base.Λ.bim.r) := by
  rw [freeR_bundle_eq]
  have h1 := (CodeFamily.Carrier.Hom.id (bundleCodeCarrier M xfer roots conj keep positive d B)).kron
    ((CodeFamily.Carrier.hom_unitor ((shoreKindCharts M).strCarrier T)).adjoint.comp
      ((copyCol_hom M).kron (CodeFamily.Carrier.Hom.id ((shoreKindCharts M).strCarrier T))))
  have h2 := (CodeFamily.Carrier.Hom.id (bundleCodeCarrier M xfer roots conj keep positive d B)).kron
    (CodeFamily.Carrier.Hom.assoc (tupC) (tupC) ((shoreKindCharts M).strCarrier T)).adjoint
  have h3 := CodeFamily.Carrier.Hom.assoc (bundleCodeCarrier M xfer roots conj keep positive d B) (tupC)
    (legStrCar M T)
  have h4 := (bundleRightMap_hom M xfer roots conj keep positive d B).kron
    (CodeFamily.Carrier.Hom.id (legStrCar M T))
  have k := ((h1.comp h2).comp h3).comp h4
  simpa only [Matrix.mul_assoc] using k

/-- **`freeL` is the insertion of `m^*(𝟙)` followed by the passage of the lists and the left action.** -/
theorem freeL_bundle_eq :
    freeL (F := shoreFamily M) ((shoreKindCharts M).strCarrier T) B.base.Λ.bim.l =
      (((shoreFamily M).framePassage ((shoreKindCharts M).strCarrier T) bundleSort)ᴴ ⊗ₖ
          bundleLeftMap M xfer roots conj keep positive d B) *
        CodeFamily.Carrier.assocMat (strType q T) G (G × B.L) *
        ((1 : Matrix (strType q T) (strType q T) ℂ) ⊗ₖ (CodeFamily.Carrier.assocMat G G B.L)ᴴ) *
        ((1 : Matrix (strType q T) (strType q T) ℂ) ⊗ₖ ((copyCol M ⊗ₖ (1 : Matrix B.L B.L ℂ)) *
          (CodeFamily.Carrier.leftUnitorMat B.L)ᴴ)) := by
  ext ⟨⟨p, t'⟩, l'⟩ ⟨t, l⟩
  simp only [freeL, insHR, bpt, Matrix.sum_apply, Matrix.kroneckerMap_apply, Matrix.mul_apply, Matrix.of_apply]
  simp only [Fintype.sum_prod_type, Fintype.sum_unique, Matrix.kroneckerMap_apply,
    Matrix.one_apply, CodeFamily.Carrier.assocMat, CodeFamily.Carrier.leftUnitorMat, Matrix.conjTranspose_apply,
    Matrix.of_apply, star_ite, star_one, star_zero, copyCol_apply, bundleLeftMap, Prod.mk.injEq, ite_and,
    mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_mul]

/-- **`freeL` is a map of carriers** `T ⊗ X̲ → (𝒪 ⊗ T) ⊗ X^♮`. -/
theorem freeL_bundle_hom :
    CodeFamily.Carrier.Hom (((shoreKindCharts M).strCarrier T).tensor
        (bundleCodeCarrier M xfer roots conj keep positive d B))
      ((legStrCar M T).tensor (bundleCodeCarrier M xfer roots conj keep positive d B))
      (freeL (F := shoreFamily M) ((shoreKindCharts M).strCarrier T) B.base.Λ.bim.l) := by
  rw [freeL_bundle_eq]
  have h1 := (CodeFamily.Carrier.Hom.id ((shoreKindCharts M).strCarrier T)).kron
    ((CodeFamily.Carrier.hom_unitor (bundleCodeCarrier M xfer roots conj keep positive d B)).adjoint.comp
      ((copyCol_hom M).kron (CodeFamily.Carrier.Hom.id (bundleCodeCarrier M xfer roots conj keep positive d B))))
  have h2 := (CodeFamily.Carrier.Hom.id ((shoreKindCharts M).strCarrier T)).kron
    (CodeFamily.Carrier.Hom.assoc (tupC) (tupC) (bundleCodeCarrier M xfer roots conj keep positive d B)).adjoint
  have h3 := CodeFamily.Carrier.Hom.assoc ((shoreKindCharts M).strCarrier T) (tupC)
    ((tupC).tensor (bundleCodeCarrier M xfer roots conj keep positive d B))
  have h4 := (SymPlGH.Paper.Section15.framePassage_hom (shoreFamily M) bundleSort
    ((shoreKindCharts M).strCarrier T)).adjoint.kron (bundleLeftMap_hom M xfer roots conj keep positive d B)
  have k := ((h1.comp h2).comp h3).comp h4
  simpa only [Matrix.mul_assoc] using k

/-- **The passage of the lift is read on the free modules**: `R_{X,T} = freeL R̲_{X,T} freeR^*`. -/
theorem liftR_eq_free :
    B.base.R T = freeL (F := shoreFamily M) ((shoreKindCharts M).strCarrier T) B.base.Λ.bim.l *
      bundlePass B.base T * (freeR (F := shoreFamily M) (strType q T) B.base.Λ.bim.r)ᴴ := by
  have hM := shoreFamily_mixedLiteral (M := M)
  have hR := B.base.isPass T
  have k := fixed_of_partialIsometry (B.base.R T) (by
    rw [hR.1]; exact balanceWith_idem B.base.Λ.bim.isRightActionOf (isLeftActionOf_adjLeft (sort := bundleSort)))
  calc B.base.R T = B.base.R T * ((B.base.R T)ᴴ * B.base.R T) := by rw [← Matrix.mul_assoc, k]
    _ = B.base.R T * (freeR (F := shoreFamily M) (strType q T) B.base.Λ.bim.r *
          (freeR (F := shoreFamily M) (strType q T) B.base.Λ.bim.r)ᴴ) := by
        rw [bundle_freeR_range hM B.base T]
    _ = _ := by rw [← Matrix.mul_assoc, liftR_freeR hM B.base T]

/-- **Lemma 15.57, the passage of the lift of a bundle through a string of legs is a map of carriers**
`X^♮ ⊗ (𝒪 ⊗ T) → (𝒪 ⊗ T) ⊗ X^♮` for the coarse codes. -/
theorem liftR_hom :
    CodeFamily.Carrier.Hom ((bundleCodeCarrier M xfer roots conj keep positive d B).tensor (legStrCar M T))
      ((legStrCar M T).tensor (bundleCodeCarrier M xfer roots conj keep positive d B)) (B.base.R T) := by
  rw [liftR_eq_free]
  have k := ((freeR_bundle_hom M xfer roots conj keep positive d B T).adjoint.comp
    (bundlePass_hom M xfer roots conj keep positive d B T)).comp (freeL_bundle_hom M xfer roots conj keep positive d B T)
  simpa only [Matrix.mul_assoc] using k

end Free


section Psi

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1600000 in
/-- **The lift of a bundle carried past `V`, cut at the place by a natural insertion, read on the realisation and in the
string of the object, is a map of carriers** for the coarse codes: `(1 ⊗ ι) ψ′ (ρ^* ⊗ 1)` from
`(𝒪 ⊗ T_X) ⊗ (𝒪 ⊗ V)` to `(𝒪 ⊗ V) ⊗ W`. -/
theorem psiZ_hom_of (W : Matrix B.base.Λ.L (G × B.X.Xo) ℂ) {Wd : Type} [Fintype Wd] [DecidableEq Wd]
    (Pw : (shoreFamily M).Carrier Wd) (ι : Matrix Wd B.X.Xo ℂ)
    (hW : ∀ c, CommutesPass (objCodePass M xfer roots conj keep positive d B c)
      ((bundleCodeCarrier M xfer roots conj keep positive d B).pass c) (placeCutV B.base W))
    (hι : ∀ c, CommutesPass (objCodePass M xfer roots conj keep positive d B c) (Pw.pass c) ι) :
    CodeFamily.Carrier.Hom ((legStrCar M (realPow (wordLen B.X.word))).tensor (legStrCar M [true]))
      ((legStrCar M [true]).tensor Pw)
      (HMul.hMul (α := Matrix (Gm × Wd) (Gm × B.X.Xo) ℂ)
        (β := Matrix (Gm × B.X.Xo) ((G × strType q (realPow (wordLen B.X.word))) × Gm) ℂ)
        (γ := Matrix (Gm × Wd) ((G × strType q (realPow (wordLen B.X.word))) × Gm) ℂ)
        ((1 : Matrix Gm Gm ℂ) ⊗ₖ ι)
        (HMul.hMul (α := Matrix (Gm × B.X.Xo) (B.base.Λ.L × Gm) ℂ)
          (β := Matrix (B.base.Λ.L × Gm) ((G × strType q (realPow (wordLen B.X.word))) × Gm) ℂ)
          (γ := Matrix (Gm × B.X.Xo) ((G × strType q (realPow (wordLen B.X.word))) × Gm) ℂ)
          (psiV B.base W)
          ((bundleReal M xfer roots conj keep positive d hpc B.X B.i B.hi B.hii)ᴴ ⊗ₖ (1 : Matrix Gm Gm ℂ)))) := by
  refine hom_of_commutesPass M fun c => ?_
  have hρ : CodeFamily.Carrier.Hom (bundleCodeCarrier M xfer roots conj keep positive d B)
      (legStrCar M (realPow (wordLen B.X.word)))
      (bundleReal M xfer roots conj keep positive d hpc B.X B.i B.hi B.hii) :=
    liftReal_hom M xfer roots conj keep positive d (n := 0) bundleSort hpc B.X B.i B.hi B.hii
  have a1 := (commutesPass_of_hom M hρ.adjoint c).passKron (CommutesPass.passOne (cX := (legStrCar M [true]).pass c))
  have a2 := commutesPass_of_hom M (liftR_hom M xfer roots conj keep positive d B [true]) c
  have hL := (bundleCodeCarrier M xfer roots conj keep positive d B).unitary c
  have hX := objCodePass_unitary M xfer roots conj keep positive d B c
  have hWa := (hW c).adjoint_of_passUnitary hX.1 hL.1
  have a3 := (CommutesPass.passOne (cX := (legStrCar M [true]).pass c)).passKron hWa
  have a4 := (CommutesPass.passOne (cX := (legStrCar M [true]).pass c)).passKron (hι c)
  have h := a1.passComp (a2.passComp (a3.passComp a4))
  rw [CodeFamily.Carrier.tensor_pass, CodeFamily.Carrier.tensor_pass, psiV, Matrix.mul_assoc]
  rw [Matrix.mul_assoc, Matrix.mul_assoc] at h
  exact h

/-- The inclusion of the object of a bundle into its string is natural for the coarse codes. -/
theorem bundleIncl_code (c : Bool) :
    CommutesPass (objCodePass M xfer roots conj keep positive d B c) ((wordCarrier M d B.X.word).pass c) B.X.incl :=
  commutesPass_dispCompress _ _ B.X.iso (coarse_objectComm M xfer roots conj keep positive d bundleSort hpc B.X c)

end Psi

end SymPlGH.Paper.Section15Steps
