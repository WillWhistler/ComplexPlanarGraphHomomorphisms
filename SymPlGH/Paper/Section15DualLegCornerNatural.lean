module

public import SymPlGH.Paper.Section15DualLegBundleRight

/-!
# Lemma 15.17(a), `J′`: the corner map of a bundle is natural for the coarse codes

The corner map `w : X → X^♮` of the lift of a bundle at its own place (Lemma 15.43, (L3)) is
`w = Σ_{h, m₂} κ(h, m₂) ev_{m₂} ψ^* (Q_W ⊗ 1) c_W (1 ⊗ e_h)`: the passage `c_W` of the object through `(Vᵛ)^c`, read
through `ψ^*` and contracted with the cut cup `κ` by the evaluation `ev` of the leg on the lift. As a composite it is
`w = Ev (A ⊗ 1) (· ⊗ κ)`, `A = ψ^* (Q_W ⊗ 1) c_W`, with `Ev((l, h), m₂) = r(a(h ⊗ m₂)) l` the right action of the lift
against the normalised cap (`evMap`). Each factor is natural for the coarse codes: the insertion of `κ` (`κ` is
transparent), `A` (`cutCompAt_code`, `returning_code`, `psi_adj_code`) and `Ev` (`bundleRightMap_hom`, the normalised
cap); so is `w` (`cornerW_code`).

* `normCapN_code`, `capNmat`, `capNmat_hom`: the normalised cap `a : H ⊗ M → 𝒪`;
* `evMap`, `evMap_hom`, `evMap_apply`: the evaluation of the leg on the lift;
* `cornerReadPass`, `evCapL`, `cornerW_eq`: the corner map as the composite `Ev (A ⊗ 1) (· ⊗ κ)`;
* `kapCutMat`, `kapCut_eq_mat`, `kapCutMat_hom`, `kapCut_transparent`, `kapInsW_code`: the cut cup;
* `cornerReadPass_code`, `cornerW_code`: the naturality of `A` and of `w`.

Paper: Lemma 15.17(a); Lemma 15.43, (L3); Lemmas 15.56, 15.57, 15.68.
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
  SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : SymPlGH.Evaluation.Odd.Record.ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period}
  {finite : C.HasFiniteRawType} [Nonempty pair.rightSupport] [Nonempty pair.leftSupport]
  (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : SymPlGH.Evaluation.Odd.Record.FineToLocal D period M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (positive : 0 < q) (d : FineCodeData M.X S.charts.right S.charts.left)
  {pc : (shoreFamily M).Tup bundleSort → ℂ} {hpc : IsPlace M bundleSort pc}
  (B : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive)
    (d := d) hpc) (c₀ : ℝ)

local notation "G" => CodeFamily.Tup (shoreFamily M) bundleSort
local notation "Gh" => CodeFamily.Tup (shoreFamily M) bundleSort × strType q [false]
local notation "Gm" => CodeFamily.Tup (shoreFamily M) bundleSort × strType q [true]
local notation "tupC" => SymPlGH.Paper.Section15.tupCarrier (shoreFamily M) bundleSort

include hpc in
/-- **The normalised cap is natural for the coarse codes**, from `H ⊗ M` to `𝒪 ⊗ ∅`. -/
theorem normCapN_code (c : Bool) :
    CommutesPass (successiveCarrierPassage ((legHCarrier M bundleSort).pass c) ((legMCarrier M bundleSort).pass c))
      (((tupC).tensor ((shoreKindCharts M).strCarrier [])).pass c) (normCapN M bundleSort pc c₀) := by
  have h : CommutesPass (successiveCarrierPassage (longStrPass (shoreKindCharts M) bundleSort ![c] [false])
        (longStrPass (shoreKindCharts M) bundleSort ![c] [true]))
      (longStrPass (shoreKindCharts M) bundleSort ![c] []) (normCapN M bundleSort pc c₀) :=
    normCapN_longStrPass M bundleSort ![c] pc c₀ hpc
  rw [longStrPass_one, longStrPass_one, longStrPass_one, successive_reindexLabel] at h
  exact commutesPass_of_reindexLabel _ h

/-- **The normalised cap as a map `H ⊗ M → 𝒪`**: `a` followed by `𝒪 ⊗ ∅ ≅ 𝒪`. -/
def capNmat : Matrix G (Gh × Gm) ℂ :=
  Matrix.of fun g v => normCapN M bundleSort pc c₀ (g, ()) v

theorem capNmat_eq :
    capNmat M c₀ (pc := pc) = HMul.hMul (α := Matrix G (G × Unit) ℂ) (β := Matrix (G × Unit) (Gh × Gm) ℂ)
      (γ := Matrix G (Gh × Gm) ℂ) (CodeFamily.Carrier.rightUnitorMat G) (normCapN M bundleSort pc c₀) := by
  ext g v
  simp only [capNmat, Matrix.of_apply, Matrix.mul_apply, CodeFamily.Carrier.rightUnitorMat, Fintype.sum_prod_type,
    Fintype.sum_unique, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

include hpc in
theorem capNmat_hom :
    CodeFamily.Carrier.Hom ((legHCarrier M bundleSort).tensor (legMCarrier M bundleSort)) tupC
      (capNmat M c₀ (pc := pc)) := by
  have h1 : CodeFamily.Carrier.Hom ((legHCarrier M bundleSort).tensor (legMCarrier M bundleSort))
      ((tupC).tensor ((shoreKindCharts M).strCarrier [])) (normCapN M bundleSort pc c₀) := fun s a b => by
    have k := (commutesPass_iff_block _ _ _).1 (normCapN_code M c₀ (hpc := hpc) s) a b
    simpa only [CodeFamily.Carrier.tensor_pass] using k
  rw [capNmat_eq]
  exact h1.comp (CodeFamily.Carrier.hom_rightUnitor tupC)

/-- **The evaluation of the leg on the lift**: `(l ⊗ h) ⊗ m₂ ↦ r(a(h ⊗ m₂)) l`, the right action of the lift against
the normalised cap. -/
def evMap : Matrix B.L ((B.L × Gh) × Gm) ℂ :=
  bundleRightMap M xfer roots conj keep positive d B * ((1 : Matrix B.L B.L ℂ) ⊗ₖ capNmat M c₀ (pc := pc)) *
    (CodeFamily.Carrier.assocMat B.L Gh Gm)ᴴ

include hpc in
/-- **The evaluation of the leg on the lift is a map of carriers** for the coarse codes. -/
theorem evMap_hom :
    CodeFamily.Carrier.Hom (((bundleCodeCarrier M xfer roots conj keep positive d B).tensor (legHCarrier M bundleSort)).tensor
        (legMCarrier M bundleSort)) (bundleCodeCarrier M xfer roots conj keep positive d B)
      (evMap M xfer roots conj keep positive d B c₀) := by
  have h1 := (CodeFamily.Carrier.Hom.assoc (bundleCodeCarrier M xfer roots conj keep positive d B)
    (legHCarrier M bundleSort) (legMCarrier M bundleSort)).adjoint
  have h2 := (CodeFamily.Carrier.Hom.id (bundleCodeCarrier M xfer roots conj keep positive d B)).kron
    (capNmat_hom M c₀ (hpc := hpc))
  have k := (h1.comp h2).comp (bundleRightMap_hom M xfer roots conj keep positive d B)
  unfold evMap
  simpa only [Matrix.mul_assoc] using k

theorem evMap_apply (l' l : B.L) (h : Gh) (m : Gm) :
    evMap M xfer roots conj keep positive d B c₀ l' ((l, h), m) =
      B.base.Λ.bim.r (capListVec M bundleSort pc c₀ (Pi.single (h, m) 1)) l' l := by
  have hr := BimoduleWire.isRightActionOf B.base.Λ.bim
  rw [hr.expand (capListVec M bundleSort pc c₀ (Pi.single (h, m) 1))]
  simp only [evMap, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
    CodeFamily.Carrier.assocMat, Matrix.conjTranspose_apply, Matrix.of_apply, star_ite, star_one, star_zero,
    ite_and, mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero, bundleRightMap, capNmat,
    CodeFamily.Carrier.rightUnitorMat, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, capListVec, Matrix.mulVec,
    dotProduct, Pi.single_apply, Prod.mk.injEq]
  refine Finset.sum_congr rfl fun g _ => ?_
  ring

/-- The passage of the object through `(Vᵛ)^c`, cut at the place and read through `ψ^*`: `A = ψ^* (Q_W ⊗ 1) c_W`. -/
def cornerReadPass (cW : Matrix (Gh × B.X.Xo) (B.X.Xo × Gh) ℂ) : Matrix (B.L × Gh) (B.X.Xo × Gh) ℂ :=
  B.base.Λ.ψᴴ * (returning (shoreKindCharts M) bundleSort pc [false] ⊗ₖ (1 : Matrix B.X.Xo B.X.Xo ℂ)) * cW

/-- The evaluation of the cap at `m₂`, on the lift. -/
def evCapL (m₂ : Gm) : Matrix B.L (B.L × Gh) ℂ := evCap B.base c₀ m₂

/-- **The corner map as a composite**: `w = Ev (A ⊗ 1) (· ⊗ κ)`, with `A = ψ^* (Q_W ⊗ 1) c_W`. -/
theorem cornerW_eq (cW : Matrix (Gh × B.X.Xo) (B.X.Xo × Gh) ℂ) :
    cornerW B.base c₀ cW = evMap M xfer roots conj keep positive d B c₀ *
      (cornerReadPass M xfer roots conj keep positive d B cW ⊗ₖ (1 : Matrix Gm Gm ℂ)) *
        kapInsW (Z := B.X.Xo) (kapCut M bundleSort pc c₀) := by
  have e : cornerW B.base c₀ cW = ∑ h : Gh, ∑ m₂ : Gm, kapCut M bundleSort pc c₀ (h, m₂) •
      (evCapL M xfer roots conj keep positive d B c₀ m₂ * cornerReadPass M xfer roots conj keep positive d B cW * insRight (Pi.single h 1)) := by
    simp only [cornerW, cornerReadPass, evCapL, Matrix.mul_assoc]
  rw [e]
  generalize cornerReadPass M xfer roots conj keep positive d B cW = A
  ext l' x
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply, Matrix.one_apply, kapInsW, Matrix.of_apply, insRight, Pi.single_apply, evMap_apply,
    evCapL, evCap, mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
  simp only [Finset.mul_sum, Finset.sum_mul]
  simp only [← Fintype.sum_prod_type']
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- **The cut cup as a map** `ℂ → H ⊗ M`: `1 ↦ (Q_W ⊗ Q_V) a^*(𝟙)`. -/
def kapCutMat : Matrix (Gh × Gm) Unit ℂ :=
  (returning (shoreKindCharts M) bundleSort pc [false] ⊗ₖ returning (shoreKindCharts M) bundleSort pc [true]) *
    (capNmat M c₀ (pc := pc))ᴴ * (CodeFamily.Carrier.onesRow G)ᴴ

theorem kapCut_eq_mat : kapCut M bundleSort pc c₀ = fun p => kapCutMat M c₀ (pc := pc) p () := by
  have h1 : (normCapN M bundleSort pc c₀)ᴴ *ᵥ (fun _ => (1 : ℂ)) = (capNmat M c₀ (pc := pc))ᴴ *ᵥ (fun _ => 1) := by
    funext v
    simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, capNmat, Matrix.of_apply, mul_one]
    exact Fintype.sum_equiv (Equiv.prodUnique G (strType q [])) _ _ (fun x => by
      obtain ⟨g, u⟩ := x
      rw [Subsingleton.elim u default]
      rfl)
  funext p
  rw [kapCut, h1, Matrix.mulVec_mulVec]
  simp only [kapCutMat, Matrix.mulVec, dotProduct, Matrix.mul_apply, CodeFamily.Carrier.onesRow,
    Matrix.conjTranspose_apply, Matrix.of_apply, star_one, mul_one, Fintype.sum_unique]

include hpc in
/-- **The cut cup is a map of carriers** `ℂ → H ⊗ M` for the coarse codes. -/
theorem kapCutMat_hom :
    CodeFamily.Carrier.Hom (CodeFamily.Carrier.unitC (shoreFamily M))
      ((legHCarrier M bundleSort).tensor (legMCarrier M bundleSort)) (kapCutMat M c₀ (pc := pc)) := by
  have hW : CodeFamily.Carrier.Hom (legHCarrier M bundleSort) (legHCarrier M bundleSort)
      (returning (shoreKindCharts M) bundleSort pc [false]) := fun s a b =>
    (commutesPass_iff_block _ _ _).1 (returning_code M (hpc := hpc) s [false]) a b
  have hV : CodeFamily.Carrier.Hom (legMCarrier M bundleSort) (legMCarrier M bundleSort)
      (returning (shoreKindCharts M) bundleSort pc [true]) := fun s a b =>
    (commutesPass_iff_block _ _ _).1 (returning_code M (hpc := hpc) s [true]) a b
  have h1 := (CodeFamily.Carrier.hom_counit (tupC) (tupCarrier_rowUnit bundleSort)).adjoint
  have h2 := (capNmat_hom M c₀ (hpc := hpc)).adjoint
  have k := (h1.comp h2).comp (hW.kron hV)
  unfold kapCutMat
  simpa only [Matrix.mul_assoc] using k

include hpc in
/-- **The cut cup is transparent** for the passages of the coarse codes through `H ⊗ M`. -/
theorem kapCut_transparent (c : Bool) :
    Transparent (successiveCarrierPassage ((legHCarrier M bundleSort).pass c) ((legMCarrier M bundleSort).pass c))
      (kapCut M bundleSort pc c₀) := by
  have hu : Transparent ((CodeFamily.Carrier.unitC (shoreFamily M)).pass c) (fun _ : Unit => (1 : ℂ)) := by
    intro a b
    rw [CodeFamily.Carrier.unitC_block]
    split_ifs <;> simp
  have k := Transparent.map hu ((commutesPass_iff_block _ _ _).2 (kapCutMat_hom M c₀ (hpc := hpc) c))
  have e : kapCutMat M c₀ (pc := pc) *ᵥ (fun _ : Unit => (1 : ℂ)) = kapCut M bundleSort pc c₀ := by
    rw [kapCut_eq_mat]
    funext p
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_unique, mul_one]
  rw [e] at k
  exact k

include hpc in
/-- **The insertion of the cut cup beside the object is natural** for the coarse codes. -/
theorem kapInsW_code (c : Bool) :
    CommutesPass (objCodePass M xfer roots conj keep positive d B c)
      (successiveCarrierPassage (successiveCarrierPassage (objCodePass M xfer roots conj keep positive d B c)
        ((legHCarrier M bundleSort).pass c)) ((legMCarrier M bundleSort).pass c))
      (kapInsW (Z := B.X.Xo) (kapCut M bundleSort pc c₀)) := by
  rw [kapInsW_eq_assoc]
  exact (commutesPass_vecInsR (kapCut_transparent M c₀ (hpc := hpc) c)).passComp (commutesPass_assoc _ _ _)

include hpc in
/-- **The passage read through `ψ^*` is natural** for the coarse codes, once the passage `c_W` is. -/
theorem cornerReadPass_code (c : Bool) (cW : Matrix (Gh × B.X.Xo) (B.X.Xo × Gh) ℂ)
    (hcW : CommutesPass (successiveCarrierPassage (objCodePass M xfer roots conj keep positive d B c)
        ((legHCarrier M bundleSort).pass c))
      (successiveCarrierPassage ((legHCarrier M bundleSort).pass c) (objCodePass M xfer roots conj keep positive d B c))
      cW) :
    CommutesPass (successiveCarrierPassage (objCodePass M xfer roots conj keep positive d B c)
        ((legHCarrier M bundleSort).pass c))
      (successiveCarrierPassage ((bundleCodeCarrier M xfer roots conj keep positive d B).pass c)
        ((legHCarrier M bundleSort).pass c))
      (cornerReadPass M xfer roots conj keep positive d B cW) :=
  hcW.passComp (((returning_code M (hpc := hpc) c [false]).passKron CommutesPass.passOne).passComp
    (psi_adj_code M xfer roots conj keep positive d B c))

include hpc in
/-- **The corner map is natural for the coarse codes** (Lemma 15.43, (L3), for the lift of a bundle), once the passage
`c_W` of the object through `(Vᵛ)^c` is. -/
theorem cornerW_code (c : Bool) (cW : Matrix (Gh × B.X.Xo) (B.X.Xo × Gh) ℂ)
    (hcW : CommutesPass (successiveCarrierPassage (objCodePass M xfer roots conj keep positive d B c)
        ((legHCarrier M bundleSort).pass c))
      (successiveCarrierPassage ((legHCarrier M bundleSort).pass c) (objCodePass M xfer roots conj keep positive d B c))
      cW) :
    CommutesPass (objCodePass M xfer roots conj keep positive d B c)
      ((bundleCodeCarrier M xfer roots conj keep positive d B).pass c) (cornerW B.base c₀ cW) := by
  rw [cornerW_eq]
  have hE : CommutesPass (successiveCarrierPassage (successiveCarrierPassage
        ((bundleCodeCarrier M xfer roots conj keep positive d B).pass c) ((legHCarrier M bundleSort).pass c))
        ((legMCarrier M bundleSort).pass c))
      ((bundleCodeCarrier M xfer roots conj keep positive d B).pass c) (evMap M xfer roots conj keep positive d B c₀) :=
    (commutesPass_iff_block _ _ _).2 (evMap_hom M xfer roots conj keep positive d B c₀ (hpc := hpc) c)
  exact (kapInsW_code M xfer roots conj keep positive d B c₀ (hpc := hpc) c).passComp
    (((cornerReadPass_code M xfer roots conj keep positive d B (hpc := hpc) c cW hcW).passKron
      CommutesPass.passOne).passComp hE)

end SymPlGH.Paper.Section15Steps
