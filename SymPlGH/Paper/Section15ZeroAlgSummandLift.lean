module

public import SymPlGH.Paper.Section15CentreZeroAlgNatural
public import SymPlGH.Paper.Section15PiecesPassages1572
public import SymPlGH.Paper.Section15PiecesT2_1572Lifts
public import SymPlGH.Paper.Section15PiecesProjRealisable

/-!
# Lemma 15.72(ii): the numbered summand `𝔭_i` is a map of the lifts

The numbered summand `𝔭_i` on `𝒩 ⊗ 𝔄̲` (`zeroAlgSummand`) commutes with the left action of `𝒩`, with its right action
through the passage of `𝒩` through `𝔄̲`, and is passed by the lift of every object of grade zero.

* `onePass_adjoint`: the adjoint of a map intertwining the blocks of two unitary passages intertwines them back;
* `bundleCross_productMap_onePass`: the bundled product `m̲ = m^♮ U^*` of a bundle is natural for the passage of every
  bundle through it (Lemmas 15.57, 15.58);
* `centreZeroAlgActF_natural_cross`: **the action of the centre on `𝔄̲` is natural for the passage of every bundle**,
  with line its passage through the bundle of the centre;
* `zeroAlgSummand_liftLeft`, `zeroAlgSummand_liftRight`, `zeroAlgSummand_liftPass`: the three intertwining clauses of a
  map of the lifts for `𝔭_i`.

Paper: Lemma 15.72(ii); Lemmas 15.57, 15.58, 15.73 ((15.relrule)); Lemmas 13.19, 13.23.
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

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Codes
open SymPlGH.Even.Record (PassReaderNatural)
open SymPlGH.TwoSorted.MarkedRectangularOperator (orderedProductChart orderedProductChart_isometry)
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Generic

variable {X Y U : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype U] [DecidableEq U]

/-- **The adjoint of a map intertwining two unitary passages intertwines them back.** -/
theorem onePass_adjoint {P : Matrix (X × U) (U × X) ℂ} {Q : Matrix (Y × U) (U × Y) ℂ} {N : Matrix Y X ℂ}
    (hP : Pᴴ * P = 1 ∧ P * Pᴴ = 1) (hQ : Qᴴ * Q = 1 ∧ Q * Qᴴ = 1)
    (h : ∀ a b, passageBlock Q a b * N = N * passageBlock P a b) :
    ∀ a b, passageBlock P a b * Nᴴ = Nᴴ * passageBlock Q a b := by
  have e := (matrixCarrierNaturality_iff_block P Q N).2 h
  refine (matrixCarrierNaturality_iff_block Q P Nᴴ).1 ?_
  have e' := congrArg Matrix.conjTranspose e
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one] at e'
  calc P * ((1 : Matrix U U ℂ) ⊗ₖ Nᴴ)
      = P * (((1 : Matrix U U ℂ) ⊗ₖ Nᴴ) * (Qᴴ * Q)) := by rw [hQ.1, Matrix.mul_one]
    _ = P * Pᴴ * (Nᴴ ⊗ₖ (1 : Matrix U U ℂ)) * Q := by
        rw [← Matrix.mul_assoc ((1 : Matrix U U ℂ) ⊗ₖ Nᴴ), e']
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [hP.2, Matrix.one_mul]

/-- A right multiplication of a regular algebra is the combination of the right multiplications by the basis
vectors. -/
theorem rightMulR_eq_sum_basis {Λ : Type} [Fintype Λ] [DecidableEq Λ] (A : RegAlgebra Λ ℂ) (z : Λ → ℂ) :
    rightMulR A z = ∑ a, z a • basisRightMul A.mul a := by
  ext i b
  simp only [rightMulR, basisRightMul, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- **An action read through a map of codes is the action after the map beside the strand**:
`actionThrough f ρ' = ρ' (f ⊗ 1)`. -/
theorem actionThrough_eq_mul {K K' : FrobCode} (f : Matrix K'.H K.H ℂ) (ρ' : Matrix Y (K'.H × Y) ℂ) :
    actionThrough (K := K) (K' := K') f ρ' = ρ' * (f ⊗ₖ (1 : Matrix Y Y ℂ)) := by
  ext y ⟨h, y'⟩
  simp only [actionThrough, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- The scalars of a chain of maps beside a strand, collected. -/
theorem smul_chain_kron {A B Z : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype Z]
    (m : Matrix Z (B × Y) ℂ) (f : Matrix B A ℂ) (b s t : ℂ) :
    b • m * ((s • f) ⊗ₖ (1 : Matrix Y Y ℂ) * ((t • (1 : Matrix A A ℂ)) ⊗ₖ (1 : Matrix Y Y ℂ))) =
      (b * s * t) • (m * (f ⊗ₖ (1 : Matrix Y Y ℂ))) := by
  rw [← Matrix.mul_kronecker_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.one_mul, smul_smul, Matrix.smul_kronecker,
    Matrix.mul_smul, Matrix.smul_mul, smul_smul]
  congr 1
  ring

/-- A realisable map of the form `ρ' (f ⊗ 1)` is the action read through `f`. -/
theorem realisable_actionThrough {l r : ℕ} {Pr : Presentation l r} {Rp : ResiduePalette Pr} {K K' : FrobCode}
    {A : WordChart Rp K.H} {W : WordChart Rp Y} (f : Matrix K'.H K.H ℂ) (ρ' : Matrix Y (K'.H × Y) ℂ) (c : ℂ)
    (h : (A.tensor W).Realisable W (c • (ρ' * (f ⊗ₖ (1 : Matrix Y Y ℂ))))) :
    (A.tensor W).Realisable W (c • actionThrough (K := K) (K' := K') f ρ') := by
  rw [actionThrough_eq_mul]
  exact h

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

section Bundles

variable {pc : (shoreFamily M).Tup bundleSort → ℂ} {hpc : IsPlace M bundleSort pc}

/-- **The bundled product is natural for the passage of every bundle through it** (Lemmas 15.57, 15.58): for a product
`m` of the object of `X̲`, a nonzero multiple of a map of `𝔉₀`, with lift `m^♮`, `m̲ = m^♮ U^*` intertwines the
successive passage of `Z̲` through `X̲ ⊗ X̲` with its passage through `X̲`. -/
theorem bundleCross_productMap_onePass (lxfer : LocalToFine D period M.X hl hr)
    (Bz B : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
      (positive := positive) (d := d) hpc) {U : Matrix (B.L × B.L) (B.juxt B).L ℂ}
    (hU : IsProductLift B.base B.base (B.juxt B).base (1 : Matrix (B.X.Xo × B.X.Xo) (B.X.Xo × B.X.Xo) ℂ) U)
    {m : Matrix B.X.Xo (B.juxt B).X.Xo ℂ} (hm : ∃ c : ℂ, c ≠ 0 ∧ F0Map (B.juxt B).X B.X (c • m))
    {ml : Matrix B.L (B.juxt B).L ℂ} (hml : IsLiftOf (B.juxt B).base B.base m ml) :
    ∀ a b, passageBlock (bundleCross M xfer roots conj keep positive d Bz B) a b * (ml * Uᴴ) =
      (ml * Uᴴ) * passageBlock (successiveCarrierPassage (bundleCross M xfer roots conj keep positive d Bz B)
        (bundleCross M xfer roots conj keep positive d Bz B)) a b := by
  have hl := passageBlock_natural_of
    (bundleCross_natural_right_smul M xfer roots conj keep positive d lxfer Bz (B.juxt B) B hm ml hml)
  have hUc := (commutesPass_iff_block _ _ _).1
    (bundleCross_juxt_commutes M xfer roots conj keep positive d lxfer Bz B B hU)
  have hu1 := Corner.bundleCross_unitary M xfer roots conj keep positive d Bz B lxfer
  have hus := successiveCarrierPassage_unitary _ _ hu1.1 hu1.2 hu1.1 hu1.2
  have hUa := onePass_adjoint (Corner.bundleCross_unitary M xfer roots conj keep positive d Bz (B.juxt B) lxfer)
    hus hUc
  intro a b
  rw [← Matrix.mul_assoc, hl a b, Matrix.mul_assoc, hUa a b, Matrix.mul_assoc]

end Bundles

/-! ### The numbered summand at the printed family -/

section Printed

variable (lxfer : LocalToFine D period M.X hl hr)
  {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc) (hper : 2 < period)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Fp" => jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "BA" => gradeZeroAlgBundle M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "ZW" => centreWithProduct M xfer roots conj keep positive d hpc

set_option maxHeartbeats 1600000 in
/-- **The action of the centre on `𝔄̲` is natural for the passage of every bundle** `Z̲` through `𝔄̲`, with line the
passage of `Z̲` through the bundle of the centre (Lemmas 15.57, 15.58). -/
theorem centreZeroAlgActF_natural_cross
    (Bz : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
      (positive := positive) (d := d) hpc) :
    PassReaderNatural (bundleCross M xfer roots conj keep positive d Bz (BA))
      (bundleCross M xfer roots conj keep positive d Bz (ZW).B)
      (placeSlice (centreZeroAlgActF M xfer roots conj keep positive d lxfer hpc)) := by
  have hN : PassReaderNatural (bundleCross M xfer roots conj keep positive d Bz (BA))
      (bundleCross M xfer roots conj keep positive d Bz (BA))
      (placeSlice (zeroAlgCode M xfer roots conj keep positive d hpc).m) := by
    have k := passReaderNatural_of_onePassHom (C := bundleCross M xfer roots conj keep positive d Bz (BA))
      (Lz := bundleCross M xfer roots conj keep positive d Bz (BA)) (N := (zeroAlgCode M xfer roots conj keep positive d hpc).m)
      (bundleCross_productMap_onePass M xfer roots conj keep positive d lxfer Bz (BA)
        (zeroAlgU_spec M xfer roots conj keep positive d hpc) (zeroAlgBundle_mul_F0 M xfer roots conj keep positive d hpc)
        (zeroAlgMl_spec M xfer roots conj keep positive d hpc))
    have e : placeSlice (zeroAlgCode M xfer roots conj keep positive d hpc).m =
        fun x => Matrix.of fun y' y => (zeroAlgCode M xfer roots conj keep positive d hpc).m y' (x, y) := by
      funext x
      ext y' y
      rfl
    rw [e]
    exact k
  exact passReaderNatural_through (K := (Fp).code centreSortJ) (K' := zeroAlgCode M xfer roots conj keep positive d hpc) hN
    (passageBlock_natural_of (bundleCross_natural_right_smul M xfer roots conj keep positive d lxfer Bz (ZW).B (BA)
      (zeroAlgIncl_F0 M xfer roots conj keep positive d hpc) (zeroAlgInclL M xfer roots conj keep positive d hpc)
      (zeroAlgInclL_spec M xfer roots conj keep positive d hpc)))

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

/-- **The numbered summand commutes with the left action of `𝒩`.** -/
theorem zeroAlgSummand_liftLeft (i : Cs.X centreSortJ) (z : Fin k → ℂ) :
    zeroAlgSummand M xfer roots conj keep positive d lxfer hpc R i *
        liftLeft M xfer roots conj keep positive d lxfer hpc R (BA) z =
      liftLeft M xfer roots conj keep positive d lxfer hpc R (BA) z *
        zeroAlgSummand M xfer roots conj keep positive d lxfer hpc R i :=
  ((SymPlGH.Paper.Section15.labelProjections_of R
    (centreZeroAlgActF_placeAction M xfer roots conj keep positive d lxfer hpc)
    (bundleObjectCarrier lxfer (partCFamily M xfer roots conj keep positive d hpc) (BA))
    (centreZeroAlgActF_natural M xfer roots conj keep positive d lxfer hpc)).2.2.2.1 i z).symm

set_option maxHeartbeats 1600000 in
/-- **The numbered summand commutes with the right action of `𝒩`** through the passage of `𝒩` through `𝔄̲`. -/
theorem zeroAlgSummand_liftRight (i : Cs.X centreSortJ) (z : Fin k → ℂ) :
    zeroAlgSummand M xfer roots conj keep positive d lxfer hpc R i *
        liftRight M xfer roots conj keep positive d lxfer hpc R (BA) z =
      liftRight M xfer roots conj keep positive d lxfer hpc R (BA) z *
        zeroAlgSummand M xfer roots conj keep positive d lxfer hpc R i := by
  set V := bundleObjectCarrier lxfer (partCFamily M xfer roots conj keep positive d hpc) (BA) with hV
  have hρ := centreZeroAlgActF_placeAction M xfer roots conj keep positive d lxfer hpc
  have hT := R.openedProj_natural hρ V (centreZeroAlgActF_natural M xfer roots conj keep positive d lxfer hpc) i
  have hA : ∀ a, zeroAlgSummand M xfer roots conj keep positive d lxfer hpc R i *
      basisRightAct (frobRegAlg R).mul (R.carrierPass V) a =
      basisRightAct (frobRegAlg R).mul (R.carrierPass V) a * zeroAlgSummand M xfer roots conj keep positive d lxfer hpc R i := by
    intro a
    rw [← rightActM_single (frobRegAlg R).mul (R.carrierPass_unitary V).1 (R.carrierPass_unitary V).2
      (fun y' v x y'' y => R.carrierPass_mul V y' v x y y'') a]
    exact comm_rightActM_single _ _ _ hT a
  have e : liftRight M xfer roots conj keep positive d lxfer hpc R (BA) z =
      ∑ a, z a • basisRightAct (frobRegAlg R).mul (R.carrierPass V) a := by
    unfold liftRight
    rw [numberedRightAct_eq_carrierConj R V z]
    rw [rightMulR_eq_sum_basis]
    have hk : ((1 : Matrix (BA).L (BA).L ℂ) ⊗ₖ ∑ a, z a • basisRightMul (frobRegAlg R).mul a) =
        ∑ a, z a • ((1 : Matrix (BA).L (BA).L ℂ) ⊗ₖ basisRightMul (frobRegAlg R).mul a) := by
      ext p q
      simp only [Matrix.kroneckerMap_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hk]
    simp only [basisRightAct, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
  rw [e]
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, hA]

set_option maxHeartbeats 1600000 in
/-- **The numbered summand is passed by the lift of every object of grade zero** (`(15.relrule)`):
`c_{𝔄,Z} (𝔭_i ⊗ 1) = (1_Z ⊗_𝒩 𝔭_i) c_{𝔄,Z}`. -/
theorem zeroAlgSummand_liftPass (i : Cs.X centreSortJ)
    (Z : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
      (positive := positive) (d := d) hpc) :
    liftPass M xfer roots conj keep positive d hpc (k := k) (BA) Z *
        (zeroAlgSummand M xfer roots conj keep positive d lxfer hpc R i ⊗ₖ (1 : Matrix Z.L Z.L ℂ)) =
      carriedPast M xfer roots conj keep positive d lxfer hpc R
          (bundleJointCarrier lxfer (partCFamily M xfer roots conj keep positive d hpc) Z)
          (zeroAlgSummand M xfer roots conj keep positive d lxfer hpc R i) *
        liftPass M xfer roots conj keep positive d hpc (k := k) (BA) Z := by
  set ρ := bundleCross M xfer roots conj keep positive d Z (BA) with hρdef
  set Uc := bundleJointCarrier lxfer (partCFamily M xfer roots conj keep positive d hpc) Z with hUc
  have hl : (Uc.pass centreSortJ)ᴴ = bundleCross M xfer roots conj keep positive d Z (ZW).B := by
    show (bundleCross M xfer roots conj keep positive d (ZW).B Z)ᴴ = _
    rw [Corner.bundleCross_eq_conjTranspose M xfer roots conj keep positive d (ZW).B Z lxfer,
      Matrix.conjTranspose_conjTranspose]
  have hnat := centreZeroAlgActF_natural_cross M xfer roots conj keep positive d lxfer hpc Z
  rw [← hl] at hnat
  have hk := liftStrandPass_mul_afterCarrier_openedProj R Uc centreSortJ _ ρ hnat i
  have hu := liftStrandPass_unitary (k := k) ρ (Corner.bundleCross_unitary M xfer roots conj keep positive d Z (BA) lxfer).1
    (Corner.bundleCross_unitary M xfer roots conj keep positive d Z (BA) lxfer).2
  have hLP : liftPass M xfer roots conj keep positive d hpc (k := k) (BA) Z = (liftStrandPass (k := k) ρ)ᴴ := by
    have hρ : ρ = (bundleCross M xfer roots conj keep positive d (BA) Z)ᴴ :=
      Corner.bundleCross_eq_conjTranspose M xfer roots conj keep positive d Z (BA) lxfer
    unfold liftPass liftStrandPass
    rw [Matrix.conjTranspose_submatrix, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, hρ,
      Matrix.conjTranspose_conjTranspose]
  have hA : carriedPast M xfer roots conj keep positive d lxfer hpc R Uc
      (zeroAlgSummand M xfer roots conj keep positive d lxfer hpc R i) =
      afterCarrier (R.carrierPass Uc) (zeroAlgSummand M xfer roots conj keep positive d lxfer hpc R i) := rfl
  rw [hLP, hA]
  set L := liftStrandPass (k := k) ρ
  set A := afterCarrier (R.carrierPass Uc) (zeroAlgSummand M xfer roots conj keep positive d lxfer hpc R i)
  set G := zeroAlgSummand M xfer roots conj keep positive d lxfer hpc R i ⊗ₖ (1 : Matrix Z.L Z.L ℂ)
  have k' : L * A = G * L := hk
  calc Lᴴ * G = Lᴴ * G * (L * Lᴴ) := by rw [hu.2, Matrix.mul_one]
    _ = Lᴴ * (L * A) * Lᴴ := by rw [k']; simp only [Matrix.mul_assoc]
    _ = A * Lᴴ := by rw [← Matrix.mul_assoc, hu.1, Matrix.one_mul]

end Printed

/-! ### The opened projection of a natural action on any carrier is realisable -/

section OpenedRealisable

variable (lxfer : LocalToFine D period M.X hl hr)
  {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc) (hper : 2 < period)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Fp" => jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)

variable (Cs : (Fp).Coords) {Y : Type} [Fintype Y] [DecidableEq Y]
  {W : WordChart (FramedCyclicPresentation.localPalette D period) Y}

/-- **The opened projection built with lists of a realisable action is realisable**, up to a nonzero scalar: the
adjoint of the full merge of the place, the regrouping, and the action beside the frame word. -/
theorem listOpenedProj_realisable_of (hW : W.Realisable W 1) (s : Bool ⊕ PartCIndex)
    {ρ : Matrix Y (((Fp).code s).H × Y) ℂ}
    (hρ : ∃ c : ℂ, c ≠ 0 ∧ ((codeWC M xfer roots conj keep positive d lxfer hpc hper s).tensor W).Realisable W (c • ρ))
    (x : Cs.X s) : ∃ c : ℂ, c ≠ 0 ∧
    ((frameWC M xfer roots conj keep positive d lxfer hpc hper Cs).tensor W).Realisable
      ((frameWC M xfer roots conj keep positive d lxfer hpc hper Cs).tensor W) (c • Cs.listOpenedProj s ρ x) := by
  obtain ⟨c, hc, hυ⟩ := hρ
  have hF := frameWC_wire M xfer roots conj keep positive d lxfer hpc hper Cs
  have hβ := (fullMerge_realisable M xfer roots conj keep positive d lxfer hpc hper Cs s x).adjoint C conj keep
  have t1 := hβ.tensor hW
  have t2 := WordChart.Realisable.assocR hF (codeWC_wire M xfer roots conj keep positive d lxfer hpc hper s) hW
  have t3 := hF.tensor hυ
  refine ⟨c, hc, ((t1.comp t2).comp t3).of_eq ?_⟩
  rw [FrobCodeFamily.Coords.listOpenedProj_eq_comp, Matrix.kronecker_smul, Matrix.smul_mul]
  simp only [FrobCodeFamily.Coords.fullMerge, Matrix.mul_assoc]

variable {Cs} {k : ℕ} (R : Cs.FrameResolution k)

/-- **The opened projection of a natural dagger action on a carrier is realisable** (Lemma 15.17(a),
Lemma 13.restriction): the restriction of its bimodule extension built with lists, given the action realisable from
the code beside the carrier and the passage of the frame word through the carrier realisable. -/
theorem openedProj_liftNumberingRealisable (V : (Fp).Carrier Y) (hW : W.Realisable W 1)
    (hc : ((frameWC M xfer roots conj keep positive d lxfer hpc hper Cs).tensor W).Realisable
      (W.tensor (frameWC M xfer roots conj keep positive d lxfer hpc hper Cs)) (Cs.framePass V))
    (s : Bool ⊕ PartCIndex) {ρ : Matrix Y (((Fp).code s).H × Y) ℂ} (hρP : ((Fp).code s).PlaceAction ρ)
    (nat : ∀ t, PassReaderNatural (V.pass t) ((Fp).T t s) (placeSlice ρ))
    (hρ : ∃ c : ℂ, c ≠ 0 ∧ ((codeWC M xfer roots conj keep positive d lxfer hpc hper s).tensor W).Realisable W (c • ρ))
    (x : Cs.X s) :
    LiftNumberingRealisable M xfer roots conj keep positive d lxfer hpc hper R V V W W (R.openedProj s ρ x) := by
  have hLP := SymPlGH.Paper.Section15.labelProjections_of R hρP V nat
  set cP := Cs.framePass V with hcP
  set F := fullRepOp Cs.fullMul cP (Cs.listOpenedProj s ρ x) with hF
  have hassoc := assoc_apply_of_laws Cs.fullMul_laws
  have hfrob := frobenius_apply_of_laws Cs.fullMul_laws
  have cu := (V.cable_unitary Cs.frameWord).1
  have cu' := (V.cable_unitary Cs.frameWord).2
  have pm : ∀ y' v x y'' y, ∑ t, cP (y', v) (t, y) * Cs.fullMul t (x, y'') =
      ∑ y₁, ∑ s, ∑ t, cP (y₁, s) (y'', y) * cP (y', t) (x, y₁) * Cs.fullMul v (t, s) :=
    fun y' v x y'' y => passNatural_successive_apply (Cs.framePass_fullMul _) y' v x y y''
  have hproj : ((R.ι * R.ιᴴ) ⊗ₖ (1 : Matrix Y Y ℂ)) * F = F * ((R.ι * R.ιᴴ) ⊗ₖ (1 : Matrix Y Y ℂ)) :=
    fullRepOp_comm_proj Cs.fullMul R.fullMul_mul_range_kronecker_one _
  have hMJ : (R.ιᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) * Cs.listOpenedProj s ρ x =
      R.openedProj s ρ x * (R.ιᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) := by
    have e := R.openedProj_eq_restrict s ρ x
    have k1 : (R.ιᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) * ((R.ι ⊗ₖ (1 : Matrix Y Y ℂ)) * R.openedProj s ρ x *
        (R.ι ⊗ₖ (1 : Matrix Y Y ℂ))ᴴ) = R.openedProj s ρ x * (R.ιᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) := by
      rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        ← Matrix.mul_kronecker_mul, R.iso, Matrix.one_mul, Matrix.one_kronecker_one, Matrix.one_mul]
    have k2 : (R.ιᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) * (((R.ι * R.ιᴴ) ⊗ₖ (1 : Matrix Y Y ℂ)) * Cs.listOpenedProj s ρ x) =
        (R.ιᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) * Cs.listOpenedProj s ρ x := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, ← Matrix.mul_assoc, R.iso, Matrix.one_mul, Matrix.one_mul]
    rw [← k2, ← e]
    exact k1
  have hJL : ∀ a, (basisLeftMul (Cs.compMul R.ι) a ⊗ₖ (1 : Matrix Y Y ℂ)) * R.openedProj s ρ x =
      R.openedProj s ρ x * (basisLeftMul (Cs.compMul R.ι) a ⊗ₖ (1 : Matrix Y Y ℂ)) := by
    intro a
    have h := hLP.2.2.2.1 x (Pi.single a 1)
    have e : leftMulM R.toSlotFrame.mul (Pi.single a 1) = basisLeftMul (Cs.compMul R.ι) a := by
      ext i b
      simp [leftMulM, basisLeftMul, Pi.single_apply]
      rfl
    rw [e] at h
    exact h
  have hJR : ∀ a, R.openedProj s ρ x * basisRightAct (Cs.compMul R.ι) (R.carrierPass V) a =
      basisRightAct (Cs.compMul R.ι) (R.carrierPass V) a * R.openedProj s ρ x :=
    comm_basisRightAct_of_through (R.carrierPass_unitary V).1 (R.carrierPass_unitary V).2
      (fun y' v x' y'' y => R.carrierPass_mul V y' v x' y y'') (hLP.2.2.2.2 x)
  have hres : (R.ιᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) * F * (R.ι ⊗ₖ (1 : Matrix Y Y ℂ)) = R.openedProj s ρ x :=
    fullRepOp_restrict Cs.fullMul R.iso (fullMul_compress M xfer roots conj keep positive d lxfer hpc R)
      R.toResolvedFrame.special (R.framePass_range V) (R.carrierPass_unitary V).1 (R.carrierPass_unitary V).2 hMJ hJL hJR
  obtain ⟨c, hc0, hE⟩ := listOpenedProj_realisable_of M xfer roots conj keep positive d lxfer hpc hper Cs hW s hρ x
  refine ⟨F, hproj.symm, ?_, ⟨c, hc0, ?_⟩, ?_, ?_⟩
  · have kP : (R.ι ⊗ₖ (1 : Matrix Y Y ℂ)) * (R.ιᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) =
        (R.ι * R.ιᴴ) ⊗ₖ (1 : Matrix Y Y ℂ) := by rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
    have kPP : ((R.ι * R.ιᴴ) ⊗ₖ (1 : Matrix Y Y ℂ)) * ((R.ι * R.ιᴴ) ⊗ₖ (1 : Matrix Y Y ℂ)) =
        (R.ι * R.ιᴴ) ⊗ₖ (1 : Matrix Y Y ℂ) := by
      rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, isoProj_idem R.iso]
    rw [← hres, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
    calc ((R.ι * R.ιᴴ) ⊗ₖ (1 : Matrix Y Y ℂ)) * F
        = ((R.ι * R.ιᴴ) ⊗ₖ (1 : Matrix Y Y ℂ)) * (((R.ι * R.ιᴴ) ⊗ₖ (1 : Matrix Y Y ℂ)) * F) := by
          rw [← Matrix.mul_assoc, kPP]
      _ = ((R.ι * R.ιᴴ) ⊗ₖ (1 : Matrix Y Y ℂ)) * F * ((R.ι * R.ιᴴ) ⊗ₖ (1 : Matrix Y Y ℂ)) := by
          rw [Matrix.mul_assoc ((R.ι * R.ιᴴ) ⊗ₖ (1 : Matrix Y Y ℂ)) F, ← hproj]
      _ = _ := by rw [← kP]; simp only [Matrix.mul_assoc]
  · rw [hF, ← fullRepOp_smul]
    exact fullRepOp_realisable C conj keep (frameWC_wire M xfer roots conj keep positive d lxfer hpc hper Cs)
      hW (fullMul_realisable M xfer roots conj keep positive d lxfer hpc hper (Cs := Cs)) hc hE
  · exact comm_leftMulM_of_basis Cs.fullMul fun a => fullRepOp_comm_left Cs.fullMul hassoc hfrob _ a
  · intro z
    exact comm_rightAct_of_basis Cs.fullMul cP
      (fun a => fullRepOp_comm_right Cs.fullMul hassoc hfrob cu cu' (fun y' v x' y'' y => pm y' v x' y'' y) _ a) z

end OpenedRealisable

/-! ### The passage of the frame word through a bundle is realisable -/

section FramePass

variable (lxfer : LocalToFine D period M.X hl hr)
  {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc) (hper : 2 < period)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Fp" => jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Cr" => (bundlePlacement M xfer roots conj keep positive d hpc lxfer hper).familyRanges
  xfer roots C conj keep

variable (B : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
    (positive := positive) (d := d) hpc)

/-- **The passage of every code of the family through a bundle is a member at its chart** (Lemmas 15.57, 15.67): the
coarse codes by `τ`, the bundles of the family by `R̲_{W j, B}`, read at the chart of the code of the placement. -/
theorem bundleJointPass_realisable (t : Bool ⊕ PartCIndex) :
    ((codeWC M xfer roots conj keep positive d lxfer hpc hper t).tensor (bundleWC M B)).Realisable
      ((bundleWC M B).tensor (codeWC M xfer roots conj keep positive d lxfer hpc hper t))
      ((bundleJointCarrier lxfer (partCFamily M xfer roots conj keep positive d hpc) B).pass t) := by
  rcases t with s | u
  · have h := bundleMix_mem M B s
    have e1 : (Cr).codeChart (Sum.inl s) =
        (outerCodeChart S.charts s : Matrix _ ((Fp).code (Sum.inl s)).H ℂ) := by
      kernel_exact Matrix.mul_one (outerCodeChart S.charts s)
    show _ ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (Fin.append (shores ((Cr).amb (Sum.inl s))) (bundleWC M B).side)
      (Fin.append (bundleWC M B).side (shores ((Cr).amb (Sum.inl s))))
      (Fin.append (currents ((Cr).amb (Sum.inl s))) (bundleWC M B).current)
      (Fin.append (bundleWC M B).current (currents ((Cr).amb (Sum.inl s))))
      (orderedProductChart ((Cr).codeChart (Sum.inl s)) (bundleWC M B).chart)
      (orderedProductChart (bundleWC M B).chart ((Cr).codeChart (Sum.inl s)))
    rw [e1]
    kernel_exact h
  · set Bu := (partCFamily M xfer roots conj keep positive d hpc u).B
    set bs := (bundlePaidCodes M xfer roots conj keep positive d hpc lxfer hper).mulScale C conj keep u with hbs
    have hX : ((bundleNormWC M xfer roots conj keep positive d Bu).tensor (bundleWC M B)).Realisable
        ((bundleWC M B).tensor (bundleNormWC M xfer roots conj keep positive d Bu))
        (bundleCross M xfer roots conj keep positive d Bu B) := by
      kernel_exact bundleCross_mem M Bu B lxfer
    have hb := codeWC_bundleWC M xfer roots conj keep positive d lxfer hpc hper u
    have hW := bundleWC_wire M B
    have h := ((hb.tensor hW).comp hX).comp (hW.tensor (hb.adjoint C conj keep))
    have hr : star bs = bs := (bundlePaidCodes M xfer roots conj keep positive d hpc lxfer hper).mulScale_real C conj keep u
    have h2' := h.of_eq (kron_scale_sandwich _ bs hr)
    obtain ⟨t0, ht0⟩ := (bundlePaidCodes M xfer roots conj keep positive d hpc lxfer hper).mulScale_sq C conj keep u
    have hne : bs * bs ≠ 0 := mul_ne_zero
      ((bundlePaidCodes M xfer roots conj keep positive d hpc lxfer hper).mulScale_ne C conj keep u)
      ((bundlePaidCodes M xfer roots conj keep positive d hpc lxfer hper).mulScale_ne C conj keep u)
    have h2 := (FramedCyclicPresentation.localPalette D period).mem_of_smul_mem_field hne h2' ht0
    kernel_exact h2

/-- **The passage of the frame word through a bundle is realisable** (Lemma 13.19: the cable of the passages of the
codes): from the frame word with the bundle appended to the bundle with the frame word appended. -/
theorem framePass_bundle_realisable (Cs : (Fp).Coords) :
    ((frameWC M xfer roots conj keep positive d lxfer hpc hper Cs).tensor (bundleWC M B)).Realisable
      ((bundleWC M B).tensor (frameWC M xfer roots conj keep positive d lxfer hpc hper Cs))
      (Cs.framePass (bundleJointCarrier lxfer (partCFamily M xfer roots conj keep positive d hpc) B)) := by
  have h := (Cr).cable_mem ((bundlePlacement M xfer roots conj keep positive d hpc lxfer hper).familyRanges_full
    xfer roots C conj keep) (local_emptyWire (xfer := xfer) (roots := roots) (charts := S.charts) C conj keep)
    (bundleWC M B).iso (bundleWC_wire M B)
    (bundleJointCarrier lxfer (partCFamily M xfer roots conj keep positive d hpc) B)
    (fun t => bundleJointPass_realisable M xfer roots conj keep positive d lxfer hpc hper B t) Cs.frameWord
  kernel_exact h

end FramePass

/-! ### Lifted maps at the normalized charts -/

section Paid

variable {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc)

/-- **The lift of a map of `𝔉₀` is realisable at the normalized charts** (Lemma 15.46), up to the scales of the two
realisations: `(√ν_{X'} √ν_X) f^♮`. -/
theorem bundleLift_realisable {B B' : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
      (positive := positive) (d := d) hpc} {f : Matrix B'.X.Xo B.X.Xo ℂ} (hf : F0Map B.X B'.X f)
    (fl : Matrix B'.L B.L ℂ) (hfl : IsLiftOf B.base B'.base f fl) :
    (bundleWC M B).Realisable (bundleWC M B')
      (((((Real.sqrt (bundleNu M B') : ℝ) : ℂ)) * (((Real.sqrt (bundleNu M B) : ℝ) : ℂ))) • fl) := by
  have hs := sqrtNu_ne M B
  have hs' := sqrtNu_ne M B'
  have h := liftedMap_realised_realisable M xfer roots conj keep d positive bundleSort hpc B.X B'.X B.base B'.base hf
    fl hfl
  have hb := h.bank (bundleAmb_fits M (wordLen B.X.word)) (bundleAmb_fits M (wordLen B'.X.word))
  show _ ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank _ _ _ _
    (bundleAmbChart M (wordLen B.X.word) * bundleNormReal M B) (bundleAmbChart M (wordLen B'.X.word) * bundleNormReal M B')
  have hb' : bundleRho M B' * fl * (bundleRho M B)ᴴ ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (bundleWC M B).side (bundleWC M B').side (bundleWC M B).current (bundleWC M B').current
      (bundleAmbChart M (wordLen B.X.word)) (bundleAmbChart M (wordLen B'.X.word)) := hb
  apply bank_of_sandwich
  convert hb' using 1
  unfold bundleNormReal
  rw [Matrix.conjTranspose_smul, star_sqrtNu_inv]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [show (((Real.sqrt (bundleNu M B) : ℝ) : ℂ))⁻¹ * ((((Real.sqrt (bundleNu M B') : ℝ) : ℂ)) *
      (((Real.sqrt (bundleNu M B) : ℝ) : ℂ)) * (((Real.sqrt (bundleNu M B') : ℝ) : ℂ))⁻¹) = 1 by field_simp,
    one_smul]

/-- **The bundled product of a bundle is a member at the normalized charts up to a nonzero factor** (Lemmas 15.58,
15.67), for any bundle with a product `c • m` of `𝔉₀` and its lift. -/
theorem bundleProductMap_mem
    (B : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive)
      (d := d) hpc) {U : Matrix (B.L × B.L) (B.juxt B).L ℂ}
    (hU : IsProductLift B.base B.base (B.juxt B).base (1 : Matrix (B.X.Xo × B.X.Xo) (B.X.Xo × B.X.Xo) ℂ) U)
    {m : Matrix B.X.Xo (B.juxt B).X.Xo ℂ} {c : ℂ} (hc0 : c ≠ 0) (hcm : F0Map (B.juxt B).X B.X (c • m))
    {ml : Matrix B.L (B.juxt B).L ℂ} (hml : IsLiftOf (B.juxt B).base B.base m ml) :
    ∃ b : ℂ, b ≠ 0 ∧ b • (ml * Uᴴ) ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (Fin.append (shores (bundleAmb M (wordLen B.X.word))) (shores (bundleAmb M (wordLen B.X.word))))
      (shores (bundleAmb M (wordLen B.X.word)))
      (Fin.append (currents (bundleAmb M (wordLen B.X.word))) (currents (bundleAmb M (wordLen B.X.word))))
      (currents (bundleAmb M (wordLen B.X.word)))
      (orderedProductChart (bundleChartA M B) (bundleChartA M B)) (bundleChartA M B) := by
  have hs := sqrtNu_ne M B
  set s : ℂ := ((Real.sqrt (bundleNu M B) : ℝ) : ℂ) with hsdef
  refine ⟨c * (s * s * s), mul_ne_zero hc0 (mul_ne_zero (mul_ne_zero hs hs) hs), ?_⟩
  have h := bundleProduct_realisable M xfer roots conj keep positive d hpc B hU hcm (c • ml) (hml.smul' M c)
  have hb := h.bank ((bundleAmb_fits M (wordLen B.X.word)).tensor (bundleAmb_fits M (wordLen B.X.word)))
    (bundleAmb_fits M (wordLen B.X.word))
  rw [WordChart.chartOn_tensor (bundleAmb_fits M (wordLen B.X.word)) (bundleAmb_fits M (wordLen B.X.word)),
    shores_tensor, currents_tensor] at hb
  rw [← orderedProductChart_mul_kronecker]
  apply bank_of_sandwich
  convert hb using 1
  rw [Matrix.conjTranspose_kronecker (bundleReal M xfer roots conj keep positive d hpc B.X B.i B.hi B.hii)]
  show bundleNormReal M B * ((c * (s * s * s)) • (ml * Uᴴ)) *
    (bundleNormReal M B ⊗ₖ bundleNormReal M B)ᴴ = _
  unfold bundleNormReal
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_smul, star_sqrtNu_inv, Matrix.smul_kronecker,
    Matrix.kronecker_smul]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  congr 1
  rw [← hsdef]
  field_simp

end Paid

/-! ### The numbered summand is realisable -/

section SummandRealisable

variable (lxfer : LocalToFine D period M.X hl hr)
  {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc) (hper : 2 < period)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Fp" => jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "BA" => gradeZeroAlgBundle M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "ZW" => centreWithProduct M xfer roots conj keep positive d hpc

set_option maxHeartbeats 1600000 in
/-- **The action of the centre on `𝔄̲` is realisable from the code of the centre beside `𝔄̲`**, up to a nonzero
scalar: the code of the centre carried to the normalized chart of its bundle, the lifted inclusion, and the bundled
product of `𝔄̲`. -/
theorem centreZeroAlgActF_realisable : ∃ c : ℂ, c ≠ 0 ∧
    ((codeWC M xfer roots conj keep positive d lxfer hpc hper centreSortJ).tensor (bundleWC M (BA))).Realisable
      (bundleWC M (BA)) (c • centreZeroAlgActF M xfer roots conj keep positive d lxfer hpc) := by
  set bs := (bundlePaidCodes M xfer roots conj keep positive d hpc lxfer hper).mulScale C conj keep
    (Sum.inr (Sum.inl ())) with hbs
  have hbs0 : bs ≠ 0 := (bundlePaidCodes M xfer roots conj keep positive d hpc lxfer hper).mulScale_ne C conj keep _
  have hι0 := codeWC_bundleWC M xfer roots conj keep positive d lxfer hpc hper (Sum.inr (Sum.inl ()))
  have hι0' : (codeWC M xfer roots conj keep positive d lxfer hpc hper centreSortJ).Realisable (bundleWC M (ZW).B)
      (bs • (1 : Matrix (ZW).B.L (ZW).B.L ℂ)) := by kernel_exact hι0
  obtain ⟨c₀, hc₀, hF⟩ := zeroAlgIncl_F0 M xfer roots conj keep positive d hpc
  have hl := bundleLift_realisable M xfer roots conj keep positive d hpc hF
    (c₀ • zeroAlgInclL M xfer roots conj keep positive d hpc)
    ((zeroAlgInclL_spec M xfer roots conj keep positive d hpc).smul' M c₀)
  obtain ⟨cm, hcm0, hcm⟩ := zeroAlgBundle_mul_F0 M xfer roots conj keep positive d hpc
  obtain ⟨b, hb0, hm⟩ := bundleProductMap_mem M xfer roots conj keep positive d hpc (BA)
    (zeroAlgU_spec M xfer roots conj keep positive d hpc) hcm0 hcm (zeroAlgMl_spec M xfer roots conj keep positive d hpc)
  have hm' : ((bundleWC M (BA)).tensor (bundleWC M (BA))).Realisable (bundleWC M (BA))
      (b • (zeroAlgCode M xfer roots conj keep positive d hpc).m) := by kernel_exact hm
  have hW := bundleWC_wire M (BA)
  set sAZ : ℂ := (((Real.sqrt (bundleNu M (BA)) : ℝ) : ℂ)) * (((Real.sqrt (bundleNu M (ZW).B) : ℝ) : ℂ)) with hsAZ
  have hsAZ0 : sAZ ≠ 0 := mul_ne_zero (sqrtNu_ne M (BA)) (sqrtNu_ne M (ZW).B)
  have t := ((hι0'.tensor hW).comp (hl.tensor hW)).comp hm'
  rw [smul_smul, smul_chain_kron] at t
  refine ⟨b * (sAZ * c₀) * bs, mul_ne_zero (mul_ne_zero hb0 (mul_ne_zero hsAZ0 hc₀)) hbs0, ?_⟩
  kernel_exact realisable_actionThrough (K := (Fp).code centreSortJ)
    (K' := zeroAlgCode M xfer roots conj keep positive d hpc)
    (A := codeWC M xfer roots conj keep positive d lxfer hpc hper centreSortJ) (W := bundleWC M (BA))
    (zeroAlgInclL M xfer roots conj keep positive d hpc) (zeroAlgCode M xfer roots conj keep positive d hpc).m _ t

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

set_option maxHeartbeats 1600000 in
/-- **The numbered summand is realisable** (Lemma 15.17(a), Lemma 13.restriction): the restriction of its bimodule
extension built with lists at the frame word beside `𝔄̲`. -/
theorem zeroAlgSummand_liftRealisable (i : Cs.X centreSortJ) :
    LiftNumberingRealisable M xfer roots conj keep positive d lxfer hpc hper R
      (bundleJointCarrier lxfer (partCFamily M xfer roots conj keep positive d hpc) (BA))
      (bundleJointCarrier lxfer (partCFamily M xfer roots conj keep positive d hpc) (BA))
      (bundleWC M (BA)) (bundleWC M (BA)) (zeroAlgSummand M xfer roots conj keep positive d lxfer hpc R i) :=
  openedProj_liftNumberingRealisable M xfer roots conj keep positive d lxfer hpc hper R
    (bundleJointCarrier lxfer (partCFamily M xfer roots conj keep positive d hpc) (BA)) (bundleWC_wire M (BA))
    (framePass_bundle_realisable M xfer roots conj keep positive d lxfer hpc hper (BA) Cs) centreSortJ
    (centreZeroAlgActF_placeAction M xfer roots conj keep positive d lxfer hpc)
    (centreZeroAlgActF_natural M xfer roots conj keep positive d lxfer hpc)
    (centreZeroAlgActF_realisable M xfer roots conj keep positive d lxfer hpc hper) i

/-- **Lemma 15.72(ii), the numbered summand `𝔭_i` is a map of the lifts**: realisable, commuting with the two actions
of `𝒩`, and passed by the lift of every object of grade zero. -/
theorem zeroAlgSummand_isLiftMap (i : Cs.X centreSortJ) :
    IsLiftMap M xfer roots conj keep positive d lxfer hpc hper R (B := BA) (B' := BA)
      (zeroAlgSummand M xfer roots conj keep positive d lxfer hpc R i) :=
  ⟨Or.inr (zeroAlgSummand_liftRealisable M xfer roots conj keep positive d lxfer hpc hper R i),
    zeroAlgSummand_liftLeft M xfer roots conj keep positive d lxfer hpc R i,
    zeroAlgSummand_liftRight M xfer roots conj keep positive d lxfer hpc R i,
    zeroAlgSummand_liftPass M xfer roots conj keep positive d lxfer hpc R i⟩

end SummandRealisable

end SymPlGH.Paper.Section15Steps
