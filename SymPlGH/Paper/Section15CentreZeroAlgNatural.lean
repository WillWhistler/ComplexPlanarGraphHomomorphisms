module

public import SymPlGH.Paper.Section15PiecesChartDomain1572
public import SymPlGH.Paper.Section15BundlesObjectCarrier
public import SymPlGH.Paper.Section15BundlesActionsNatural
public import SymPlGH.Paper.Section15Lemma1572WholeListCarriers
public import SymPlGH.Evaluation.Odd.Codes.PassReaderRead
public import SymPlGH.Evaluation.Odd.Codes.FrobOpenedPlacesRight
public import SymPlGH.Paper.Section15PiecesChartDomainDagger
public import SymPlGH.Evaluation.Odd.Record.PartialTraceCentral
public import SymPlGH.Evaluation.Odd.Record.FullPowerRep

/-!
# Lemma 15.72(ii): the action of the centre on the bundle of the grade-zero algebra is natural

The centre acts on the bundle `𝔄̲` of the grade-zero algebra through the lifted inclusion `ι̲` followed by the bundled
product of `𝔄̲` (`centreZeroAlgAct`). Both maps commute with the passages of every code of the family of
Lemma 15.67(a): the bundled product `m̲ = m^♮ U^*` is a map of carriers from `𝔄̲ ⊗ 𝔄̲` to `𝔄̲` (Lemma 15.58, rule (L2)),
and the lift of a map of `𝔉₀` from a bundle of the family to any bundle intertwines the passages through the two
(Lemma 15.57). So the slices of the action are natural for the passages of every code through `𝔄̲`, with line the
passage of the code through the bundle of the centre.

* `frobCarrierHom_adjoint`: the adjoint of a map of carriers of a family of codes is a map of carriers;
* `joint_lift_line_natural_data`: the lift of a map from a bundle of the family to any bundle intertwines the passages
  of every code of the family;
* `bundleJointCarrier_productMap_hom`: **the bundled product is a map of carriers of the joint family**;
* `passReaderNatural_of_tensorHom`: the regular action of a product that is a map of carriers is natural;
* `centreZeroAlgActF_natural`: **the action of the centre on `𝔄̲` is natural for every code of the family.**
* `carried_comm_of_basisRightAct`: a map on `𝒩 ⊗ Y` commuting with the right actions of `𝒩` carried through a passage
  `c` commutes, beside `T`, with every reader of right multiplications on `𝒩 ⊗ T` placed after `Y` by `c`;
* `zeroAlgSummand_comm_afterBundle`: **the numbered summands `𝔭_i ⊗ 1` and `𝔭_j`, placed after `𝔄̲`, commute**, so that
  their product is a projection.

The opened projection `𝔭_i` of the natural dagger action commutes with the right action of the regular frame through
the passage of `𝒩` through `𝔄̲` (Lemmas 13.19, 13.23), hence with every carried right multiplication
`c^* (1 ⊗ R_a) c`; and `𝔭_j`, placed after `𝔄̲`, is a combination of carried right multiplications beside the slices
of the action. So `𝔭_i ⊗ 1` commutes with `𝔭_j` placed after `𝔄̲`.

Paper: Lemma 15.72(ii); Lemmas 15.57, 15.58, 15.67; Lemmas 13.19, 13.23.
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
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Codes
open SymPlGH.Even.Record (PassReaderNatural)
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Generic

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : FrobCodeFamily σ} {X Y : Type} [Fintype X] [DecidableEq X]
  [Fintype Y] [DecidableEq Y]

/-- **The adjoint of a map of carriers is a map of carriers**, the passages being unitary. -/
theorem frobCarrierHom_adjoint {V : F.Carrier X} {V' : F.Carrier Y} {N : Matrix Y X ℂ}
    (h : FrobCodeFamily.Carrier.Hom V V' N) : FrobCodeFamily.Carrier.Hom V' V Nᴴ := by
  intro s a b
  have e := (matrixCarrierNaturality_iff_block (V.pass s) (V'.pass s) N).2 (fun a b => h s a b)
  refine (matrixCarrierNaturality_iff_block (V'.pass s) (V.pass s) Nᴴ).1 ?_ a b
  have e' := congrArg Matrix.conjTranspose e
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one] at e'
  calc V.pass s * ((1 : Matrix (F.code s).H (F.code s).H ℂ) ⊗ₖ Nᴴ)
      = V.pass s * (((1 : Matrix (F.code s).H (F.code s).H ℂ) ⊗ₖ Nᴴ) * ((V'.pass s)ᴴ * V'.pass s)) := by
        rw [(V'.laws s).iso, Matrix.mul_one]
    _ = V.pass s * (V.pass s)ᴴ * (Nᴴ ⊗ₖ (1 : Matrix (F.code s).H (F.code s).H ℂ)) * V'.pass s := by
        rw [← Matrix.mul_assoc ((1 : Matrix (F.code s).H (F.code s).H ℂ) ⊗ₖ Nᴴ), e']
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [(V.laws s).coiso, Matrix.one_mul]

/-- **The regular action of a product that is a map of carriers is natural**: if `N : Y ⊗ Y → Y` is a map of carriers,
its slices are natural for the passage of every code through `Y`, with line the same passage. -/
theorem passReaderNatural_of_tensorHom {V : F.Carrier Y} {N : Matrix Y (Y × Y) ℂ}
    (h : FrobCodeFamily.Carrier.Hom (V.tensor V) V N) (t : σ) :
    PassReaderNatural (V.pass t) (V.pass t) (placeSlice N) := by
  have k := passReaderNatural_of_onePassHom (C := V.pass t) (Lz := V.pass t) (N := N) (fun a b => h t a b)
  have e : placeSlice N = fun x => Matrix.of fun y' y => N y' (x, y) := by
    funext x
    ext y' y
    rfl
  rw [e]
  exact k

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
  (lxfer : LocalToFine D period M.X hl hr) {ι : Type} [Fintype ι] [DecidableEq ι]
  (W : ι → BundleWithProduct (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
      (positive := positive) (d := d) hpc)

/-- **The lift of a map from a bundle of the family to any bundle intertwines the passages of every code of the
family** (Lemma 15.57): the passage of the code through the target bundle, as a carrier of the joint family, and its
passage through the bundle of the family. -/
theorem joint_lift_line_natural_data (j : ι)
    {B₁ : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
      (positive := positive) (d := d) hpc} {f : Matrix B₁.X.Xo (W j).B.X.Xo ℂ}
    (hf : ∃ c : ℂ, c ≠ 0 ∧ F0Map (W j).B.X B₁.X (c • f)) (fl : Matrix B₁.L ((jointFamily lxfer W).code (Sum.inr j)).H ℂ)
    (hfl : IsLiftOf (W j).B.base B₁.base f fl) :
    ∀ t (a c : ((jointFamily lxfer W).code t).H),
      passageBlock ((bundleJointCarrier lxfer W B₁).pass t) a c * fl =
        fl * passageBlock ((jointFamily lxfer W).T t (Sum.inr j)) a c
  | Sum.inl b, a, c => codeCarrier_pass_natural M xfer roots conj keep positive d hf fl hfl b a c
  | Sum.inr t, a, c => passageBlock_natural_of
      (bundleCross_natural_right_smul M xfer roots conj keep positive d lxfer (W t).B (W j).B B₁ hf fl hfl) a c

/-- **The identification `U` of rule (L2) is a map of carriers of the joint family**, from the bundle of `X ⊗ X` to
the tensor product of two copies of `X̲` (Lemma 15.58). -/
theorem bundleJointCarrier_juxt_hom
    (B : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
      (positive := positive) (d := d) hpc) {U : Matrix (B.L × B.L) (B.juxt B).L ℂ}
    (hU : IsProductLift B.base B.base (B.juxt B).base (1 : Matrix (B.X.Xo × B.X.Xo) (B.X.Xo × B.X.Xo) ℂ) U) :
    FrobCodeFamily.Carrier.Hom (bundleJointCarrier lxfer W (B.juxt B))
      ((bundleJointCarrier lxfer W B).tensor (bundleJointCarrier lxfer W B)) U := by
  intro s a b
  rcases s with s | t
  · exact bundleIso_hom M xfer roots conj keep positive d B B hU s a b
  · exact (commutesPass_iff_block _ _ _).1
      (bundleCross_juxt_commutes M xfer roots conj keep positive d lxfer (W t).B B B hU) a b

/-- **The bundled product is a map of carriers of the joint family** (Lemmas 15.57, 15.58, 15.67): for a product `m`
of the object of `X̲`, a nonzero multiple of a map of `𝔉₀`, with lift `m^♮`, the bundled product `m̲ = m^♮ U^*` is a map
of carriers from `X̲ ⊗ X̲` to `X̲`. -/
theorem bundleJointCarrier_productMap_hom
    (B : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
      (positive := positive) (d := d) hpc) {U : Matrix (B.L × B.L) (B.juxt B).L ℂ}
    (hU : IsProductLift B.base B.base (B.juxt B).base (1 : Matrix (B.X.Xo × B.X.Xo) (B.X.Xo × B.X.Xo) ℂ) U)
    {m : Matrix B.X.Xo (B.juxt B).X.Xo ℂ} (hm : ∃ c : ℂ, c ≠ 0 ∧ F0Map (B.juxt B).X B.X (c • m))
    {ml : Matrix B.L (B.juxt B).L ℂ} (hml : IsLiftOf (B.juxt B).base B.base m ml) :
    FrobCodeFamily.Carrier.Hom ((bundleJointCarrier lxfer W B).tensor (bundleJointCarrier lxfer W B))
      (bundleJointCarrier lxfer W B) (bundleProductMap M xfer roots conj keep positive d hpc B U ml) := by
  obtain ⟨c, hc, hcm⟩ := hm
  have hl := bundleJointCarrier_hom lxfer W hcm (c • ml) (hml.smul' M c)
  have hl' : FrobCodeFamily.Carrier.Hom (bundleJointCarrier lxfer W (B.juxt B)) (bundleJointCarrier lxfer W B) ml :=
    fun s a b => by
      have k := hl s a b
      rw [Matrix.mul_smul, Matrix.smul_mul] at k
      exact smul_right_injective _ hc k
  have hUa := frobCarrierHom_adjoint (bundleJointCarrier_juxt_hom M xfer roots conj keep positive d lxfer W B hU)
  intro s a b
  show passageBlock ((bundleJointCarrier lxfer W B).pass s) a b * (ml * Uᴴ) = (ml * Uᴴ) * _
  rw [← Matrix.mul_assoc, hl' s a b, Matrix.mul_assoc, hUa s a b, Matrix.mul_assoc]

end Bundles


/-! ### Carried right multiplications -/

section Carried

open SymPlGH.Even.Record (rightActThrough actionReader)

variable {G Y T ι : Type} [Fintype G] [DecidableEq G] [Fintype Y] [DecidableEq Y] [Fintype T] [DecidableEq T]
  [Fintype ι]

/-- A right multiplication is the combination of the right multiplications by the basis vectors. -/
theorem rightMulM_eq_sum_basis (m : Matrix G (G × G) ℂ) (w : G → ℂ) :
    rightMulM m w = ∑ a, w a • basisRightMul m a := by
  ext i b
  simp only [rightMulM, basisRightMul, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- A tensor product with the identity of `Y` in front, regrouped. -/
theorem one_kron_kron_submatrix_assoc (P : Matrix G G ℂ) (Q : Matrix T T ℂ) :
    ((1 : Matrix Y Y ℂ) ⊗ₖ (P ⊗ₖ Q)).submatrix (Equiv.prodAssoc Y G T) (Equiv.prodAssoc Y G T) =
      ((1 : Matrix Y Y ℂ) ⊗ₖ P) ⊗ₖ Q := by
  ext ⟨⟨y, g⟩, t⟩ ⟨⟨y', g'⟩, t'⟩
  simp only [Matrix.submatrix_apply, Equiv.prodAssoc_apply, Matrix.kroneckerMap_apply, mul_assoc]

theorem one_kron_sum_submatrix_assoc (X : ι → Matrix (G × T) (G × T) ℂ) :
    ((1 : Matrix Y Y ℂ) ⊗ₖ ∑ x, X x).submatrix (Equiv.prodAssoc Y G T) (Equiv.prodAssoc Y G T) =
      ∑ x, ((1 : Matrix Y Y ℂ) ⊗ₖ X x).submatrix (Equiv.prodAssoc Y G T) (Equiv.prodAssoc Y G T) := by
  ext p q
  simp only [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.mul_sum]

/-- **A map commuting with the carried right multiplications commutes with a carried reader**: if `A` on `𝒩 ⊗ Y`
commutes with `c^* (1 ⊗ R_a) c` for every basis vector `a`, then `A ⊗ 1` commutes with
`(c^* ⊗ 1)(1 ⊗ Σ_x R(h_x) ⊗ τ_x)(c ⊗ 1)` on `(𝒩 ⊗ Y) ⊗ T`. -/
theorem carried_comm_of_basisRightAct (m : Matrix G (G × G) ℂ) (c : Matrix (Y × G) (G × Y) ℂ)
    (A : Matrix (G × Y) (G × Y) ℂ) (hA : ∀ a, A * basisRightAct m c a = basisRightAct m c a * A)
    (h : ι → G → ℂ) (τ : ι → Matrix T T ℂ) :
    (A ⊗ₖ (1 : Matrix T T ℂ)) * ((cᴴ ⊗ₖ (1 : Matrix T T ℂ)) *
        ((1 : Matrix Y Y ℂ) ⊗ₖ ∑ x, rightMulM m (h x) ⊗ₖ τ x).submatrix (Equiv.prodAssoc Y G T)
          (Equiv.prodAssoc Y G T) * (c ⊗ₖ (1 : Matrix T T ℂ))) =
      ((cᴴ ⊗ₖ (1 : Matrix T T ℂ)) *
        ((1 : Matrix Y Y ℂ) ⊗ₖ ∑ x, rightMulM m (h x) ⊗ₖ τ x).submatrix (Equiv.prodAssoc Y G T)
          (Equiv.prodAssoc Y G T) * (c ⊗ₖ (1 : Matrix T T ℂ))) * (A ⊗ₖ (1 : Matrix T T ℂ)) := by
  have hX : (∑ x, rightMulM m (h x) ⊗ₖ τ x) = ∑ x, ∑ a, (h x a • basisRightMul m a) ⊗ₖ τ x := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [rightMulM_eq_sum_basis]
    ext p q
    simp only [Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.sum_mul]
  have hterm : ∀ (s : ℂ) (a : G) (Q : Matrix T T ℂ),
      (cᴴ ⊗ₖ (1 : Matrix T T ℂ)) *
          ((1 : Matrix Y Y ℂ) ⊗ₖ ((s • basisRightMul m a) ⊗ₖ Q)).submatrix (Equiv.prodAssoc Y G T)
            (Equiv.prodAssoc Y G T) * (c ⊗ₖ (1 : Matrix T T ℂ)) =
        s • (basisRightAct m c a ⊗ₖ Q) := by
    intro s a Q
    rw [one_kron_kron_submatrix_assoc, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
      Matrix.mul_one, Matrix.kronecker_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_kronecker]
    rfl
  have hE : (cᴴ ⊗ₖ (1 : Matrix T T ℂ)) *
        ((1 : Matrix Y Y ℂ) ⊗ₖ ∑ x, rightMulM m (h x) ⊗ₖ τ x).submatrix (Equiv.prodAssoc Y G T)
          (Equiv.prodAssoc Y G T) * (c ⊗ₖ (1 : Matrix T T ℂ)) =
      ∑ x, ∑ a, h x a • (basisRightAct m c a ⊗ₖ τ x) := by
    rw [hX, one_kron_sum_submatrix_assoc]
    simp only [Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [one_kron_sum_submatrix_assoc]
    simp only [Matrix.mul_sum, Matrix.sum_mul]
    exact Finset.sum_congr rfl fun a _ => hterm _ _ _
  rw [hE]
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun a _ => ?_
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, hA, Matrix.one_mul, Matrix.mul_one]

end Carried

/-! ### The centre acting on the bundle of the grade-zero algebra -/

section Centre

variable (lxfer : LocalToFine D period M.X hl hr)
  {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Fp" => jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)

set_option maxHeartbeats 1600000 in
/-- **Lemma 15.72(ii), the action of the centre on the bundle of the grade-zero algebra is natural**: for every code `t`
of the family of Lemma 15.67(a), the slices of the action are natural for the passage of `t` through `𝔄̲` (the bundle as
a carrier of the family) and for its passage through the bundle of the centre. -/
theorem centreZeroAlgActF_natural (t : Bool ⊕ PartCIndex) :
    PassReaderNatural
      ((bundleObjectCarrier lxfer (partCFamily M xfer roots conj keep positive d hpc)
        (gradeZeroAlgBundle M xfer roots conj keep positive d hpc)).pass t)
      ((Fp).T t centreSortJ) (placeSlice (centreZeroAlgActF M xfer roots conj keep positive d lxfer hpc)) :=
  passReaderNatural_through
    (passReaderNatural_of_tensorHom (bundleJointCarrier_productMap_hom M xfer roots conj keep positive d lxfer
      (partCFamily M xfer roots conj keep positive d hpc) (gradeZeroAlgBundle M xfer roots conj keep positive d hpc)
      (zeroAlgU_spec M xfer roots conj keep positive d hpc) (zeroAlgBundle_mul_F0 M xfer roots conj keep positive d hpc)
      (zeroAlgMl_spec M xfer roots conj keep positive d hpc)) t)
    (joint_lift_line_natural_data M xfer roots conj keep positive d lxfer
      (partCFamily M xfer roots conj keep positive d hpc) (Sum.inr (Sum.inl ()))
      (zeroAlgIncl_F0 M xfer roots conj keep positive d hpc) (zeroAlgInclL M xfer roots conj keep positive d hpc)
      (zeroAlgInclL_spec M xfer roots conj keep positive d hpc) t)

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

set_option maxHeartbeats 1600000 in
/-- **Lemma 15.72(ii), the two numbered summands commute**: `𝔭_i ⊗ 1` on `(𝒩 ⊗ 𝔄̲) ⊗ 𝔄̲` commutes with `𝔭_j` placed
after `𝔄̲` by the passage of `𝒩` through `𝔄̲`. -/
theorem zeroAlgSummand_comm_afterBundle (i j : Cs.X centreSortJ) :
    (zeroAlgSummand M xfer roots conj keep positive d lxfer hpc R i ⊗ₖ
        (1 : Matrix (zeroAlgCode M xfer roots conj keep positive d hpc).H
          (zeroAlgCode M xfer roots conj keep positive d hpc).H ℂ)) *
      afterBundle R (gradeZeroAlgBundle M xfer roots conj keep positive d hpc)
        (zeroAlgSummand M xfer roots conj keep positive d lxfer hpc R j) =
    afterBundle R (gradeZeroAlgBundle M xfer roots conj keep positive d hpc)
        (zeroAlgSummand M xfer roots conj keep positive d lxfer hpc R j) *
      (zeroAlgSummand M xfer roots conj keep positive d lxfer hpc R i ⊗ₖ
        (1 : Matrix (zeroAlgCode M xfer roots conj keep positive d hpc).H
          (zeroAlgCode M xfer roots conj keep positive d hpc).H ℂ)) := by
  have hρ := centreZeroAlgActF_placeAction M xfer roots conj keep positive d lxfer hpc
  set V := bundleObjectCarrier lxfer (partCFamily M xfer roots conj keep positive d hpc)
    (gradeZeroAlgBundle M xfer roots conj keep positive d hpc) with hV
  have hT := R.openedProj_natural hρ V (centreZeroAlgActF_natural M xfer roots conj keep positive d lxfer hpc) i
  have hA : ∀ a, zeroAlgSummand M xfer roots conj keep positive d lxfer hpc R i *
      basisRightAct R.toSlotFrame.mul (R.carrierPass V) a =
      basisRightAct R.toSlotFrame.mul (R.carrierPass V) a * zeroAlgSummand M xfer roots conj keep positive d lxfer hpc R i := by
    intro a
    rw [← rightActM_single R.toSlotFrame.mul (R.carrierPass_unitary V).1 (R.carrierPass_unitary V).2
      (fun y' v x y'' y => R.carrierPass_mul V y' v x y y'') a]
    exact comm_rightActM_single _ _ _ hT a
  have hj : zeroAlgSummand M xfer roots conj keep positive d lxfer hpc R j =
      ∑ c, rightMulM R.toSlotFrame.mul (R.placeImage centreSortJ j c) ⊗ₖ
        (placeSlice (centreZeroAlgActF M xfer roots conj keep positive d lxfer hpc) c)ᴴ :=
    R.openedProj_eq_placeReader hρ j
  unfold afterBundle bundleObjectPass
  rw [hj]
  exact carried_comm_of_basisRightAct R.toSlotFrame.mul (R.carrierPass V) _ hA _ _

end Centre

end SymPlGH.Paper.Section15Steps
