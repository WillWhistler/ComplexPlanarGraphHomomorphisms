module

public import SymPlGH.Paper.Section15BundlesWithProducts
public import SymPlGH.Paper.Section15StepsBundlesLemma
public import SymPlGH.Evaluation.Odd.Codes.FrobCodeFamilySum
public import SymPlGH.Evaluation.Odd.Codes.HalfBraidMoves
public import SymPlGH.Paper.Section15StepsBundlesProductTau
public import SymPlGH.Paper.Section15StepsBundlesCoarseCrossYBAssembly
public import SymPlGH.Paper.Section15StepsJoinedFamily
public import SymPlGH.Paper.Section15ConjEqualLabelsLemma

/-!
# Section 15.11, Lemma 15.67: the bundles and the coarse label wires as one family of codes

Let `W j` be bundles with products and units (`BundleWithProduct`), indexed by a finite set. Each is a code
(`BundleWithProduct.code`: the bundled product and unit are a special dagger Frobenius algebra on the whole bundle).

* `bundleFamily`: **the bundles as one family of codes**: the crossings are the passages `R̲_{X,Y}` of Lemma 15.57, with
  the passage laws of the codes (`bundleCross_frobLaws`, from Lemma 15.58), inverse to the opposite passages
  (`bundleCross_opposite`), with the Yang–Baxter relation, and each fixing the bundled coproduct
  (`bundleCross_fixesCopy`, the product being unchanged by the self-passage);
* `bundleIso_hom`, `bundleLift_hom`, `bundleProduct_hom`, `bundleUnitMap_hom`: the identification `U` of rule (L2), the
  lifts of the maps of `𝔉₀`, the bundled product and the map `a : 𝒪 → X̲` are maps of the carriers of the coarse codes;
* `bundleUnit_codePass`, `bundleCodePass_adjLaws`: the coarse label wires pass the bundles by symmetries that commute
  with the bundled products and carry the bundled units across;
* `bundleMixed`: **the coarse label wires pass the bundles** (the mixed crossing of the two families);
* `jointFamily`: **the coarse label wires and the bundles as one family of codes**;
* `bundlePass_frobLaws`, `bundleLegCarrier`, `jointLegCarrier`: every string of legs is a carrier of the bundles and of
  the joint family.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open SymPlGH.Evaluation.Odd.Codes (FrobCode FrobPassLaws FrobCodeFamily FrobMixedCrossing)
open SymPlGH.Paper.Section15 (tupCarrier)
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

/-- A passage carrying a vector of the passed wire across, for every vector of the passing one, is natural for it. -/
theorem unitNatural_of_vec {Y H : Type} [Fintype Y] [DecidableEq Y] [Fintype H] [DecidableEq H]
    {T : Matrix (Y × H) (H × Y) ℂ} {η : Matrix H Unit ℂ}
    (h : ∀ y : Y → ℂ, T *ᵥ (fun q => η q.1 () * y q.2) = fun q => y q.1 * η q.2 ()) :
    MatrixPassNatural unitCarrierPassage T η := by
  ext ⟨z, x⟩ ⟨u, j⟩
  have k := congrFun (h fun z' => if z' = j then 1 else 0) (z, x)
  have e1 : (T * (η ⊗ₖ (1 : Matrix Y Y ℂ))) (z, x) (u, j) = (T *ᵥ (fun q => η q.1 () * (if q.2 = j then 1 else 0))) (z, x) := by
    simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Matrix.one_apply]
  have e2 : (((1 : Matrix Y Y ℂ) ⊗ₖ η) * unitCarrierPassage (H := Y)) (z, x) (u, j) = (if z = j then 1 else 0) * η x () := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, unitCarrierPassage, Matrix.submatrix_apply]
    rcases u
    simp [Finset.sum_ite_eq', ite_mul, eq_comm]
  rw [e1, e2, k]

/-- Kronecker products of identities pass any passage. -/
theorem one_kron_one_comm {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (T : Matrix (B × A) (A × B) ℂ) :
    T * ((1 : Matrix A A ℂ) ⊗ₖ (1 : Matrix B B ℂ)) = ((1 : Matrix B B ℂ) ⊗ₖ (1 : Matrix A A ℂ)) * T := by
  rw [Matrix.one_kronecker_one, Matrix.one_kronecker_one, Matrix.mul_one, Matrix.one_mul]

/-- A passage carried by a map, read backwards: from `p (1 ⊗ m) = (m ⊗ 1) S` with `p^* p = 1` and `S S^* = 1`,
`p^* (m ⊗ 1) = (1 ⊗ m) S^*`. -/
theorem natural_adj_of_carried {Y U V : Type} [Fintype Y] [DecidableEq Y] [Fintype U] [DecidableEq U] [Fintype V]
    [DecidableEq V] (p : Matrix (U × Y) (Y × U) ℂ) (S : Matrix (V × Y) (Y × V) ℂ) (mm : Matrix U V ℂ)
    (h : p * ((1 : Matrix Y Y ℂ) ⊗ₖ mm) = (mm ⊗ₖ (1 : Matrix Y Y ℂ)) * S) (hp : pᴴ * p = 1) (hS : S * Sᴴ = 1) :
    pᴴ * (mm ⊗ₖ (1 : Matrix Y Y ℂ)) = ((1 : Matrix Y Y ℂ) ⊗ₖ mm) * Sᴴ := by
  calc pᴴ * (mm ⊗ₖ (1 : Matrix Y Y ℂ)) = pᴴ * ((mm ⊗ₖ (1 : Matrix Y Y ℂ)) * (S * Sᴴ)) := by rw [hS, Matrix.mul_one]
    _ = pᴴ * (p * ((1 : Matrix Y Y ℂ) ⊗ₖ mm)) * Sᴴ := by rw [h]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [← Matrix.mul_assoc pᴴ, hp, Matrix.one_mul]

/-- **The reverse of a passage through a code line** has the passage laws of the code, when the passage carries the
product and the unit across. -/
theorem frobPassLaws_adj (K : FrobCode) (hP : K.P = 1) {X : Type} [Fintype X] [DecidableEq X]
    (p : Matrix (K.H × X) (X × K.H) ℂ) (hu : pᴴ * p = 1 ∧ p * pᴴ = 1)
    (hh : p * ((1 : Matrix X X ℂ) ⊗ₖ K.m) = (K.m ⊗ₖ (1 : Matrix X X ℂ)) * successiveCarrierPassage p p)
    (hη : ∀ y : X → ℂ, p *ᵥ (fun q => y q.1 * K.η q.2 ()) = fun q => K.η q.1 () * y q.2) :
    FrobPassLaws K pᴴ := by
  have hS := successiveCarrierPassage_unitary p p hu.1 hu.2 hu.1 hu.2
  refine ⟨by rw [Matrix.conjTranspose_conjTranspose]; exact hu.2, by rw [Matrix.conjTranspose_conjTranspose]; exact hu.1,
    by rw [hP]; exact one_kron_one_comm _, ?_, ?_⟩
  · have k := natural_adj_of_carried _ _ _ hh hu.1 hS.2
    rw [successiveCarrierPassage_adjoint] at k
    exact k
  · refine unitNatural_of_vec fun y => ?_
    rw [← hη y, Matrix.mulVec_mulVec, hu.1, Matrix.one_mulVec]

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
  {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc)

variable {M xfer roots conj keep positive d hpc} in
/-- **The bundle as a code** (Lemma 15.67): the bundle with its bundled product and unit, a special dagger Frobenius
algebra on the whole bundle. -/
def BundleWithProduct.code (W : BundleWithProduct (M := M) (xfer := xfer) (roots := roots) (conj := conj)
    (keep := keep) (positive := positive) (d := d) hpc) : FrobCode where
  H := W.B.L
  P := 1
  m := bundleProductMap M xfer roots conj keep positive d hpc W.B W.U W.ml
  η := bundleUnitVec M xfer roots conj keep positive d hpc W.B W.fl
  idem := Matrix.mul_one 1
  adj := Matrix.conjTranspose_one
  supp := W.supp
  frob := W.frob

include xfer roots conj keep positive d in
theorem bundleCross_frobLaws (lxfer : LocalToFine D period M.X hl hr)
    (W W' : BundleWithProduct (M := M) (xfer := xfer) (roots := roots) (conj := conj)
      (keep := keep) (positive := positive) (d := d) hpc) :
    FrobPassLaws W.code (bundleCross M xfer roots conj keep positive d W.B W'.B) := by
  obtain ⟨-, h2, -⟩ := bundles_lemma M xfer roots conj keep positive d hpc lxfer
  obtain ⟨-, -, -, -, h5, -⟩ := Corner.equalLabels_lemma_core M xfer roots conj keep positive d hpc lxfer
  obtain ⟨-, -, -, h4, -⟩ := Corner.equalLabels_lemmaC M xfer roots conj keep positive d hpc lxfer
  refine ⟨(h2 W.B W'.B).1.1, (h2 W.B W'.B).1.2, ?_, ?_, ?_⟩
  · simp only [BundleWithProduct.code, Matrix.one_kronecker_one]
    exact (Matrix.mul_one _).trans (Matrix.one_mul _).symm
  · obtain ⟨c, hc, hcm⟩ := W.hm
    have k := ((h4 W.B W.U W.hU ⟨1, one_ne_zero, by rwa [one_smul]⟩ (c • W.ml) (W.hml.smul' M c)).2.2.1 W'.B)
    rw [successivePass_eq_cable] at k
    have k' := congrArg (fun Z => c⁻¹ • Z) k
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul,
      inv_mul_cancel₀ hc, one_smul] at k'
    exact k'
  · obtain ⟨c, hc, hcu⟩ := W.hu
    refine unitNatural_of_vec fun y => ?_
    have k := (h5 W.B ⟨1, one_ne_zero, by rwa [one_smul]⟩ (c • W.fl) (W.hfl.smul' M c)).2.2.2.1 W'.B (fun z => c⁻¹ * y z)
    have ec : c * c⁻¹ = 1 := mul_inv_cancel₀ hc
    have e1 : (fun q : W'.B.L × W.B.L => c⁻¹ * y q.1 * (((c • W.fl) * unitBundleLift M xfer roots conj keep positive d hpc) *ᵥ
        fun _ => (1 : ℂ)) q.2) = fun q => y q.1 *
        ((W.fl * unitBundleLift M xfer roots conj keep positive d hpc) *ᵥ fun _ => (1 : ℂ)) q.2 := by
      funext q
      rw [Matrix.smul_mul, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]
      linear_combination (y q.1 * ((W.fl * unitBundleLift M xfer roots conj keep positive d hpc) *ᵥ
        fun _ => (1 : ℂ)) q.2) * ec
    have e2 : (fun q : W.B.L × W'.B.L => (((c • W.fl) * unitBundleLift M xfer roots conj keep positive d hpc) *ᵥ
        fun _ => (1 : ℂ)) q.1 * (c⁻¹ * y q.2)) = fun q =>
        ((W.fl * unitBundleLift M xfer roots conj keep positive d hpc) *ᵥ fun _ => (1 : ℂ)) q.1 * y q.2 := by
      funext q
      rw [Matrix.smul_mul, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]
      linear_combination (y q.2 * ((W.fl * unitBundleLift M xfer roots conj keep positive d hpc) *ᵥ
        fun _ => (1 : ℂ)) q.1) * ec
    rw [e1, e2] at k
    exact k

include xfer roots conj keep positive d in
/-- **The opposite passage is the adjoint** (Lemma 15.57): `R̲_{Y,X} = R̲_{X,Y}^*`. -/
theorem bundleCross_opposite (lxfer : LocalToFine D period M.X hl hr)
    (B B' : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
      (positive := positive) (d := d) hpc) :
    bundleCross M xfer roots conj keep positive d B' B = (bundleCross M xfer roots conj keep positive d B B')ᴴ := by
  have h2 := (Corner.bundleCross_unitary M xfer roots conj keep positive d B B' lxfer).2
  have h3 := Corner.bundleCross_inverse M xfer roots conj keep positive d B B' lxfer
  calc bundleCross M xfer roots conj keep positive d B' B
      = bundleCross M xfer roots conj keep positive d B' B *
          (bundleCross M xfer roots conj keep positive d B B' * (bundleCross M xfer roots conj keep positive d B B')ᴴ) := by
        rw [h2, Matrix.mul_one]
    _ = _ := by rw [← Matrix.mul_assoc, h3, Matrix.one_mul]

include xfer roots conj keep positive d in
/-- **Each bundled coproduct is fixed by the self-passage** (Lemma 15.58): `R̲_{X,X} m̲^* = m̲^*`. -/
theorem bundleCross_fixesCopy (lxfer : LocalToFine D period M.X hl hr)
    (W : BundleWithProduct (M := M) (xfer := xfer) (roots := roots) (conj := conj)
      (keep := keep) (positive := positive) (d := d) hpc) :
    bundleCross M xfer roots conj keep positive d W.B W.B *
        (bundleProductMap M xfer roots conj keep positive d hpc W.B W.U W.ml)ᴴ =
      (bundleProductMap M xfer roots conj keep positive d hpc W.B W.U W.ml)ᴴ := by
  obtain ⟨-, -, -, h4, -⟩ := Corner.equalLabels_lemmaC M xfer roots conj keep positive d hpc lxfer
  obtain ⟨c, hc, hcm⟩ := W.hm
  have k0 := (h4 W.B W.U W.hU ⟨1, one_ne_zero, by rwa [one_smul]⟩ (c • W.ml) (W.hml.smul' M c)).2.2.2.2.2 (by rw [Matrix.smul_mul, W.self])
  have k : bundleProductMap M xfer roots conj keep positive d hpc W.B W.U W.ml *
      bundleCross M xfer roots conj keep positive d W.B W.B = bundleProductMap M xfer roots conj keep positive d hpc W.B W.U W.ml := by
    have k' := congrArg (fun Z => c⁻¹ • Z) k0
    simp only [Matrix.smul_mul, smul_smul, inv_mul_cancel₀ hc, one_smul] at k'
    exact k'
  have k' := congrArg Matrix.conjTranspose k
  rw [Matrix.conjTranspose_mul, ← bundleCross_opposite M xfer roots conj keep positive d hpc lxfer W.B W.B] at k'
  exact k'

variable {M xfer roots conj keep positive d hpc} in
/-- **The bundles with their products as one family of codes** (Lemma 15.67): the codes are the bundles with their
bundled products and units, the crossings the passages `R̲_{X,Y}` of the bundles through one another (Lemma 15.57),
which satisfy the passage laws of the codes (Lemma 15.58), are inverse to the opposite passages, satisfy the
Yang–Baxter relation, and fix the bundled coproduct, each product being unchanged by the self-passage. -/
def bundleFamily (lxfer : LocalToFine D period M.X hl hr) {ι : Type} [Fintype ι] [DecidableEq ι]
    (W : ι → BundleWithProduct (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
      (positive := positive) (d := d) hpc) : FrobCodeFamily ι where
  code j := (W j).code
  T j j' := bundleCross M xfer roots conj keep positive d (W j).B (W j').B
  laws j j' := bundleCross_frobLaws M xfer roots conj keep positive d hpc lxfer (W j) (W j')
  carrier j j' := one_kron_one_comm _
  opposite j j' := congrArg (fun Z => Z * _)
    (bundleCross_opposite M xfer roots conj keep positive d hpc lxfer (W j).B (W j').B)
  braid j j' j'' := by
    exact (probeHalfBraid_iff_matrices _ _ _).2
      (bundle_yb_three M xfer roots conj keep positive d (W j).B (W j').B (W j'').B lxfer).symm
  fixesCopy j := bundleCross_fixesCopy M xfer roots conj keep positive d hpc lxfer (W j)

section Tau

variable {hpc}

include xfer roots conj keep positive d in
/-- **The identification `U` of rule (L2) is a map of the carriers of the codes** (Lemma 15.58): the coarse label
wires pass the bundle of `X ⊗ Y` factor by factor. -/
theorem bundleIso_hom (B B' : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
      (positive := positive) (d := d) hpc) {U : Matrix (B.L × B'.L) (B.juxt B').L ℂ}
    (hU : IsProductLift B.base B'.base (B.juxt B').base (1 : Matrix (B.X.Xo × B'.X.Xo) (B.X.Xo × B'.X.Xo) ℂ) U) :
    CodeFamily.Carrier.Hom (bundleCodeCarrier M xfer roots conj keep positive d (B.juxt B'))
      ((bundleCodeCarrier M xfer roots conj keep positive d B).tensor (bundleCodeCarrier M xfer roots conj keep positive d B'))
      U := by
  refine carrierHom_of_one_intertwine U fun b => ?_
  have k := bundleLongTau_juxt M xfer roots conj keep positive d B B' hU (Pt := 0) ![b]
  unfold CommutesPass at k
  rw [bundleTau_eq_framePassage M xfer roots conj keep positive d B ![b],
    bundleTau_eq_framePassage M xfer roots conj keep positive d B' ![b],
    bundleTau_eq_framePassage M xfer roots conj keep positive d (B.juxt B') ![b], ← framePassage_tensor] at k
  rw [← bundleCarrierOf_pass M xfer roots conj keep positive d bundleSort hpc (B.juxt B').X _ (B.juxt B').i
    (B.juxt B').hi (B.juxt B').hii b, bundleTau_eq_framePassage M xfer roots conj keep positive d (B.juxt B') ![b]]
  exact k.symm

include xfer roots conj keep positive d in
/-- **The lift of a map of `𝔉₀` is a map of the carriers of the codes** (Lemma 15.57). -/
theorem bundleLift_hom {B B₁ : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
      (positive := positive) (d := d) hpc} {f : Matrix B₁.X.Xo B.X.Xo ℂ} (hf : F0Map B.X B₁.X f)
    (fl : Matrix B₁.L B.L ℂ) (hfl : IsLiftOf B.base B₁.base f fl) :
    CodeFamily.Carrier.Hom (bundleCodeCarrier M xfer roots conj keep positive d B)
      (bundleCodeCarrier M xfer roots conj keep positive d B₁) fl := by
  refine carrierHom_of_one_intertwine fl fun b => ?_
  have k := bundleTau_natural M xfer roots conj keep positive d hpc B.X B₁.X B.i B.hi B.hii B₁.i B₁.hi B₁.hii hf fl
    hfl b
  rw [← bundleCarrierOf_pass M xfer roots conj keep positive d bundleSort hpc B.X _ B.i B.hi B.hii b]
  exact k.symm.trans (congrArg (fun Z => Z * ((1 : Matrix ((shoreFamily M).Tup ![b]) ((shoreFamily M).Tup ![b]) ℂ) ⊗ₖ fl))
    (bundleTau_eq_framePassage M xfer roots conj keep positive d B₁ ![b]))

include xfer roots conj keep positive d in
/-- **The lift of a map of `𝔉₀` with the conjugate passages is a map of the carriers of the codes** (Lemma 15.57). -/
theorem bundleLift_homC {B B₁ : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
      (positive := positive) (d := d) hpc} {f : Matrix B₁.X.Xo B.X.Xo ℂ} (hf : F0MapC B.X B₁.X f)
    (fl : Matrix B₁.L B.L ℂ) (hfl : IsLiftOf B.base B₁.base f fl) :
    CodeFamily.Carrier.Hom (bundleCodeCarrier M xfer roots conj keep positive d B)
      (bundleCodeCarrier M xfer roots conj keep positive d B₁) fl := by
  refine carrierHom_of_one_intertwine fl fun b => ?_
  have k := bundleTau_naturalC M xfer roots conj keep positive d hpc B.X B₁.X B.i B.hi B.hii B₁.i B₁.hi B₁.hii hf fl
    hfl b
  rw [← bundleCarrierOf_pass M xfer roots conj keep positive d bundleSort hpc B.X _ B.i B.hi B.hii b]
  exact k.symm.trans (congrArg (fun Z => Z * ((1 : Matrix ((shoreFamily M).Tup ![b]) ((shoreFamily M).Tup ![b]) ℂ) ⊗ₖ fl))
    (bundleTau_eq_framePassage M xfer roots conj keep positive d B₁ ![b]))

/-- A map `u` carried across a passage, with the passing wire carrying the constant vector across: `u(𝟙)` passes. -/
theorem tau_unit_of_hom' {L G' Gt : Type} [Fintype L] [DecidableEq L] [Fintype G'] [DecidableEq G'] [Fintype Gt]
    [DecidableEq Gt] (τ : Matrix (L × Gt) (Gt × L) ℂ) (u : Matrix L G' ℂ) (c : Matrix (G' × Gt) (Gt × G') ℂ)
    (h : τ * ((1 : Matrix Gt Gt ℂ) ⊗ₖ u) = (u ⊗ₖ (1 : Matrix Gt Gt ℂ)) * c)
    (hc : ∀ o : Gt → ℂ, c *ᵥ (fun p => o p.1 * 1) = fun p => 1 * o p.2) (o : Gt → ℂ) :
    τ *ᵥ (fun q => o q.1 * (u *ᵥ fun _ => 1) q.2) = fun q => (u *ᵥ fun _ => 1) q.1 * o q.2 := by
  have e1 : (fun q : Gt × L => o q.1 * (u *ᵥ fun _ => 1) q.2) =
      ((1 : Matrix Gt Gt ℂ) ⊗ₖ u) *ᵥ fun q => o q.1 * 1 := by
    have k := kron_mulVec_prod (1 : Matrix Gt Gt ℂ) u o (fun _ => (1 : ℂ))
    rw [Matrix.one_mulVec] at k
    exact k.symm
  have e2 : ((u ⊗ₖ (1 : Matrix Gt Gt ℂ)) *ᵥ fun p : G' × Gt => 1 * o p.2) =
      fun q => (u *ᵥ fun _ => 1) q.1 * o q.2 := by
    have k := kron_mulVec_prod u (1 : Matrix Gt Gt ℂ) (fun _ => (1 : ℂ)) o
    rw [Matrix.one_mulVec] at k
    exact k
  rw [e1, Matrix.mulVec_mulVec, h, ← Matrix.mulVec_mulVec, hc, e2]

include xfer roots conj keep positive d in
/-- **The bundled product is a map of the carriers of the codes** (Lemma 15.67): the coarse label wires pass the
bundle by symmetries that commute with the product. -/
theorem bundleProduct_hom (W : BundleWithProduct (M := M) (xfer := xfer) (roots := roots) (conj := conj)
      (keep := keep) (positive := positive) (d := d) hpc) :
    CodeFamily.Carrier.Hom ((bundleCodeCarrier M xfer roots conj keep positive d W.B).tensor
        (bundleCodeCarrier M xfer roots conj keep positive d W.B))
      (bundleCodeCarrier M xfer roots conj keep positive d W.B)
      (bundleProductMap M xfer roots conj keep positive d hpc W.B W.U W.ml) := by
  obtain ⟨c, hc, hcm⟩ := W.hm
  have hl := (bundleLift_homC M xfer roots conj keep positive d hcm (c • W.ml) (W.hml.smul' M c)).smul c⁻¹
  rw [smul_smul, inv_mul_cancel₀ hc, one_smul] at hl
  exact CodeFamily.Carrier.Hom.comp (bundleIso_hom M xfer roots conj keep positive d W.B W.B W.hU).adjoint hl

include xfer roots conj keep positive d in
/-- **The map `a = u^♮ u_∅ : 𝒪 → X̲` is a map of the carriers of the codes** (Lemma 15.58). -/
theorem bundleUnitMap_hom (lxfer : LocalToFine D period M.X hl hr)
    (W : BundleWithProduct (M := M) (xfer := xfer) (roots := roots) (conj := conj)
      (keep := keep) (positive := positive) (d := d) hpc) :
    CodeFamily.Carrier.Hom (tupCarrier (shoreFamily M) bundleSort)
      (bundleCodeCarrier M xfer roots conj keep positive d W.B)
      (W.fl * unitBundleLift M xfer roots conj keep positive d hpc) := by
  obtain ⟨c, hc, hcu⟩ := W.hu
  have hl := (bundleLift_hom M xfer roots conj keep positive d hcu (c • W.fl) (W.hfl.smul' M c)).smul c⁻¹
  rw [smul_smul, inv_mul_cancel₀ hc, one_smul] at hl
  exact CodeFamily.Carrier.Hom.comp (unitLift_hom M xfer roots conj keep positive d hpc lxfer) hl

include xfer roots conj keep positive d in
/-- **The bundled unit passes the coarse label wires** (Lemma 15.67): the code `b` passes `u̲` unchanged,
`P_b (x ⊗ u̲) = u̲ ⊗ x`. -/
theorem bundleUnit_codePass (lxfer : LocalToFine D period M.X hl hr)
    (W : BundleWithProduct (M := M) (xfer := xfer) (roots := roots) (conj := conj)
      (keep := keep) (positive := positive) (d := d) hpc) (b : Bool) (y : (shoreFamily M).X b → ℂ) :
    (bundleCodeCarrier M xfer roots conj keep positive d W.B).pass b *ᵥ
        (fun q => y q.1 * ((W.fl * unitBundleLift M xfer roots conj keep positive d hpc) *ᵥ fun _ => (1 : ℂ)) q.2) =
      fun q => ((W.fl * unitBundleLift M xfer roots conj keep positive d hpc) *ᵥ fun _ => (1 : ℂ)) q.1 * y q.2 := by
  have h := (framePassage_natural_of_hom (bundleUnitMap_hom M xfer roots conj keep positive d lxfer W) ![b]).symm
  have k := tau_unit_of_hom' _ _ _ h (framePassage_tupCarrier_ones_vec (shoreFamily M) bundleSort ![b])
    (y ∘ oneTupEquiv b)
  rw [framePassage_one] at k
  set E2 : (shoreFamily M).Tup ![b] × W.B.L ≃ (shoreFamily M).X b × W.B.L :=
    (oneTupEquiv b).prodCongr (Equiv.refl W.B.L) with hE2
  rw [show (Prod.map (oneTupEquiv (F := shoreFamily M) b) id : (shoreFamily M).Tup ![b] × W.B.L → _) = ⇑E2 from rfl,
    Matrix.submatrix_mulVec_equiv] at k
  funext ⟨l, x⟩
  have kk := congrFun k (l, (oneTupEquiv b).symm x)
  simp only [Function.comp_apply, Prod.map_apply, id, Equiv.apply_symm_apply] at kk
  convert kk using 2
  funext q
  simp [hE2]

include xfer roots conj keep positive d in
/-- **A bundle passes the line of a coarse label wire by the reverse passage, with the passage laws of the bundled
code** (Lemma 15.67). -/
theorem bundleCodePass_adjLaws (lxfer : LocalToFine D period M.X hl hr)
    (W : BundleWithProduct (M := M) (xfer := xfer) (roots := roots) (conj := conj)
      (keep := keep) (positive := positive) (d := d) hpc) (b : Bool) :
    FrobPassLaws W.code ((bundleCodeCarrier M xfer roots conj keep positive d W.B).pass b)ᴴ := by
  exact frobPassLaws_adj W.code rfl _ ((bundleCodeCarrier M xfer roots conj keep positive d W.B).unitary b)
    ((matrixCarrierNaturality_iff_block _ _ _).mpr (bundleProduct_hom M xfer roots conj keep positive d W b))
    (bundleUnit_codePass M xfer roots conj keep positive d lxfer W b)

include xfer roots conj keep positive d in
/-- **A bundle passes a string of legs with the passage laws of the bundled code** (Lemmas 15.57, 15.58). -/
theorem bundlePass_frobLaws (lxfer : LocalToFine D period M.X hl hr)
    (W : BundleWithProduct (M := M) (xfer := xfer) (roots := roots) (conj := conj)
      (keep := keep) (positive := positive) (d := d) hpc) (T : List Bool) :
    FrobPassLaws W.code (bundlePassB M xfer roots conj keep positive d W.B T) := by
  have hT := (bundle_wire_coarse M xfer roots conj keep positive d hpc W.B.X W.B.i W.B.hi W.B.hii).1.2.1 T
  obtain ⟨-, -, -, -, h5, -⟩ := Corner.equalLabels_lemma_core M xfer roots conj keep positive d hpc lxfer
  obtain ⟨-, -, -, h4, -⟩ := Corner.equalLabels_lemmaC M xfer roots conj keep positive d hpc lxfer
  refine ⟨hT.1, hT.2, one_kron_one_comm _, ?_, ?_⟩
  · obtain ⟨c, hc, hcm⟩ := W.hm
    have k := ((h4 W.B W.U W.hU ⟨1, one_ne_zero, by rwa [one_smul]⟩ (c • W.ml) (W.hml.smul' M c)).2.2.2.1 T)
    rw [successivePass_eq_cable] at k
    have k' := congrArg (fun Z => c⁻¹ • Z) k
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul,
      inv_mul_cancel₀ hc, one_smul] at k'
    exact k'
  · obtain ⟨c, hc, hcu⟩ := W.hu
    refine unitNatural_of_vec fun y => ?_
    have k := (h5 W.B ⟨1, one_ne_zero, by rwa [one_smul]⟩ (c • W.fl) (W.hfl.smul' M c)).2.2.1 T (fun z => c⁻¹ * y z)
    have ec : c * c⁻¹ = 1 := mul_inv_cancel₀ hc
    have e1 : (fun q : strType q T × W.B.L => c⁻¹ * y q.1 * (((c • W.fl) * unitBundleLift M xfer roots conj keep
        positive d hpc) *ᵥ fun _ => (1 : ℂ)) q.2) = fun q => y q.1 *
        ((W.fl * unitBundleLift M xfer roots conj keep positive d hpc) *ᵥ fun _ => (1 : ℂ)) q.2 := by
      funext q
      rw [Matrix.smul_mul, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]
      linear_combination (y q.1 * ((W.fl * unitBundleLift M xfer roots conj keep positive d hpc) *ᵥ
        fun _ => (1 : ℂ)) q.2) * ec
    have e2 : (fun q : W.B.L × strType q T => (((c • W.fl) * unitBundleLift M xfer roots conj keep positive d hpc) *ᵥ
        fun _ => (1 : ℂ)) q.1 * (c⁻¹ * y q.2)) = fun q =>
        ((W.fl * unitBundleLift M xfer roots conj keep positive d hpc) *ᵥ fun _ => (1 : ℂ)) q.1 * y q.2 := by
      funext q
      rw [Matrix.smul_mul, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]
      linear_combination (y q.2 * ((W.fl * unitBundleLift M xfer roots conj keep positive d hpc) *ᵥ
        fun _ => (1 : ℂ)) q.1) * ec
    rw [e1, e2] at k
    exact k

end Tau

section Joint

variable {M xfer roots conj keep positive d hpc}

/-- **The coarse label wires pass the bundles** (Lemma 15.67): the passage of the code `b` through the line of the
bundle `j` is the passage `τ_b` (Lemma 15.57); with its reverse it satisfies the passage laws of both codes and the
half-braids of three codes of the two families. -/
def bundleMixed (lxfer : LocalToFine D period M.X hl hr) {ι : Type} [Fintype ι] [DecidableEq ι]
    (W : ι → BundleWithProduct (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
      (positive := positive) (d := d) hpc) :
    FrobMixedCrossing (shoreFamily M).toFrob (bundleFamily lxfer W) where
  mix b j := (bundleCodeCarrier M xfer roots conj keep positive d (W j).B).pass b
  laws b j := FrobCode.copy_passLaws ((bundleCodeCarrier M xfer roots conj keep positive d (W j).B).unitary b)
    ((bundleCodeCarrier M xfer roots conj keep positive d (W j).B).magic b)
  laws_adj b j := bundleCodePass_adjLaws M xfer roots conj keep positive d lxfer (W j) b
  carrier b j := one_kron_one_comm _
  carrier_adj b j := one_kron_one_comm _
  braid_oon s t u := (bundleCodeCarrier M xfer roots conj keep positive d (W u).B).braid s t
  braid_ono s t u := ((bundleCodeCarrier M xfer roots conj keep positive d (W t).B).braid s u).rotate
    ((bundleCodeCarrier M xfer roots conj keep positive d (W t).B).unitary u).1
    ((bundleCodeCarrier M xfer roots conj keep positive d (W t).B).unitary u).2
  braid_noo s t u := by
    have h := ((bundleCodeCarrier M xfer roots conj keep positive d (W s).B).braid u t).adjoint_all
    rwa [← (shoreFamily M).opposite u t] at h
  braid_onn s t u := probeHalfBraid_of_blocks _ _ _ fun a b =>
    bundleCross_hom M xfer roots conj keep positive d (W t).B (W u).B lxfer s a b
  braid_non s t u := (probeHalfBraid_of_blocks _ _ _ fun a b =>
    bundleCross_hom M xfer roots conj keep positive d (W s).B (W u).B lxfer t a b).reversed
      ((bundleCodeCarrier M xfer roots conj keep positive d (W s).B).unitary t).1
      ((bundleCodeCarrier M xfer roots conj keep positive d (W s).B).unitary t).2
  braid_nno s t u := by
    have h := (probeHalfBraid_of_blocks _ _ _ fun a b =>
      bundleCross_hom M xfer roots conj keep positive d (W s).B (W t).B lxfer u a b).adjoint_all
    have hu := Corner.bundleCross_unitary M xfer roots conj keep positive d (W s).B (W t).B lxfer
    have h' := h.reversed (by rw [Matrix.conjTranspose_conjTranspose]; exact hu.2)
      (by rw [Matrix.conjTranspose_conjTranspose]; exact hu.1)
    rwa [Matrix.conjTranspose_conjTranspose] at h'

/-- **The coarse label wires and the bundles with their products as one family of codes** (Lemma 15.67). -/
abbrev jointFamily (lxfer : LocalToFine D period M.X hl hr) {ι : Type} [Fintype ι] [DecidableEq ι]
    (W : ι → BundleWithProduct (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
      (positive := positive) (d := d) hpc) : FrobCodeFamily (Bool ⊕ ι) :=
  (shoreFamily M).toFrob.sum (bundleFamily lxfer W) (bundleMixed lxfer W)

/-- **A string of legs as a carrier of the bundles** (Lemma 15.57): every bundle passes it by `R̲_{X,T}`, with the passage
laws of the bundled code and the Yang–Baxter relation with the passages of the bundles through one another. -/
def bundleLegCarrier (lxfer : LocalToFine D period M.X hl hr) {ι : Type} [Fintype ι] [DecidableEq ι]
    (W : ι → BundleWithProduct (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
      (positive := positive) (d := d) hpc) (T : List Bool) : (bundleFamily lxfer W).Carrier (strType q T) where
  pass j := bundlePassB M xfer roots conj keep positive d (W j).B T
  laws j := bundlePass_frobLaws M xfer roots conj keep positive d lxfer (W j) T
  braid j j' := (probeHalfBraid_iff_matrices _ _ _).2
    (bundle_yb M xfer roots conj keep positive d (W j).B (W j').B lxfer T).symm

/-- **A string of legs as a carrier of the joint family** (Lemma 15.67): the coarse label wires pass it by their
passages through the legs and the bundles by `R̲_{X,T}`. -/
def jointLegCarrier (lxfer : LocalToFine D period M.X hl hr) {ι : Type} [Fintype ι] [DecidableEq ι]
    (W : ι → BundleWithProduct (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
      (positive := positive) (d := d) hpc) (T : List Bool) : (jointFamily lxfer W).Carrier (strType q T) :=
  FrobCodeFamily.Carrier.sum (bundleMixed lxfer W) ((shoreKindCharts M).strCarrier T).toFrob
    (bundleLegCarrier lxfer W T)
    (fun s t => probeHalfBraid_of_blocks _ _ _ fun a b =>
      bundlePass_hom M xfer roots conj keep positive d (W t).B T s a b)
    (fun s t => (probeHalfBraid_of_blocks _ _ _ fun a b =>
      bundlePass_hom M xfer roots conj keep positive d (W t).B T s a b).reversed
        ((bundleCodeCarrier M xfer roots conj keep positive d (W t).B).unitary s).1
        ((bundleCodeCarrier M xfer roots conj keep positive d (W t).B).unitary s).2)

end Joint

end SymPlGH.Paper.Section15Steps
