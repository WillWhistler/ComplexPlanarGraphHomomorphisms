module

public import SymPlGH.Paper.Section15StepsLiftsContractionColumnIota

/-!
# Section 15.11, Lemma 15.42 (8a) on the other side: the middle map commutes with the passages

* `midRegroup_eq_chain`, `midRegroup_commutes`, `midRegroup_unitary`: the regrouping of the source of the two gluing
  maps is a map of the passages;
* `exchange_transparent_place`, `cornerInsT`, `cornerInsF`: the corner vectors `u_s`, `v_{s'}` as maps of the corner
  wires, commuting with the passages.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps.Corner

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Codes SymPlGH.TwoSorted
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

local notation "tv" => Evaluation.Frames.tensorVec

section Unit

variable {X Y Z X' Y' : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]
  [Fintype X'] [DecidableEq X'] [Fintype Y'] [DecidableEq Y']

theorem unitary_mul' {A : Matrix X Y ℂ} {B : Matrix Y Z ℂ} (hA : Aᴴ * A = 1 ∧ A * Aᴴ = 1)
    (hB : Bᴴ * B = 1 ∧ B * Bᴴ = 1) : (A * B)ᴴ * (A * B) = 1 ∧ (A * B) * (A * B)ᴴ = 1 := by
  rw [conjTranspose_mul]
  constructor
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc Aᴴ, hA.1, Matrix.one_mul, hB.1]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc B, hB.2, Matrix.one_mul, hA.2]

theorem unitary_kron' {A : Matrix X Y ℂ} {B : Matrix X' Y' ℂ} (hA : Aᴴ * A = 1 ∧ A * Aᴴ = 1)
    (hB : Bᴴ * B = 1 ∧ B * Bᴴ = 1) : (A ⊗ₖ B)ᴴ * (A ⊗ₖ B) = 1 ∧ (A ⊗ₖ B) * (A ⊗ₖ B)ᴴ = 1 := by
  rw [conjTranspose_kronecker, ← mul_kronecker_mul, ← mul_kronecker_mul, hA.1, hA.2, hB.1, hB.2]
  exact ⟨Matrix.one_kronecker_one, Matrix.one_kronecker_one⟩

theorem unitary_one' : (1 : Matrix X X ℂ)ᴴ * 1 = 1 ∧ (1 : Matrix X X ℂ) * (1 : Matrix X X ℂ)ᴴ = 1 := by simp

theorem unitary_adj' {A : Matrix X Y ℂ} (hA : Aᴴ * A = 1 ∧ A * Aᴴ = 1) : Aᴴᴴ * Aᴴ = 1 ∧ Aᴴ * Aᴴᴴ = 1 := by
  rw [conjTranspose_conjTranspose]; exact ⟨hA.2, hA.1⟩

end Unit

section Regroup

variable {D A J F T B : Type} [Fintype D] [DecidableEq D] [Fintype A] [DecidableEq A] [Fintype J] [DecidableEq J]
  [Fintype F] [DecidableEq F] [Fintype T] [DecidableEq T] [Fintype B] [DecidableEq B]

/-- The regrouping `((A J) F)((T J) B) → (A (J (F (T J)))) B`, through associators. -/
def regroupChain : Matrix ((A × (J × (F × (T × J)))) × B) (((A × J) × F) × ((T × J) × B)) ℂ :=
  Carrier.assocMat A (J × (F × (T × J))) B *
    (((1 : Matrix A A ℂ) ⊗ₖ Carrier.assocMat J (F × (T × J)) B) *
      (((1 : Matrix A A ℂ) ⊗ₖ ((1 : Matrix J J ℂ) ⊗ₖ Carrier.assocMat F (T × J) B)) *
        (((1 : Matrix A A ℂ) ⊗ₖ (Carrier.assocMat J F ((T × J) × B))ᴴ) *
          ((Carrier.assocMat A (J × F) ((T × J) × B))ᴴ *
            ((Carrier.assocMat A J F)ᴴ ⊗ₖ (1 : Matrix ((T × J) × B) ((T × J) × B) ℂ))))))

theorem regroupChain_tv (a : A → ℂ) (x : J → ℂ) (f : F → ℂ) (t : T → ℂ) (x' : J → ℂ) (b : B → ℂ) :
    regroupChain *ᵥ tv (tv (tv a x) f) (tv (tv t x') b) = tv (tv a (tv x (tv f (tv t x')))) b := by
  simp only [regroupChain, ← Matrix.mulVec_mulVec, kron_mulVec_tv, Matrix.one_mulVec, assocMat_conj_mulVec_tv,
    assocMat_mulVec_tv]

theorem regroupChain_commutes (cA : Matrix (A × D) (D × A) ℂ) (cJ : Matrix (J × D) (D × J) ℂ)
    (cF : Matrix (F × D) (D × F) ℂ) (cT : Matrix (T × D) (D × T) ℂ) (cB : Matrix (B × D) (D × B) ℂ) :
    CommutesPass (successiveCarrierPassage (successiveCarrierPassage (successiveCarrierPassage cA cJ) cF)
        (successiveCarrierPassage (successiveCarrierPassage cT cJ) cB))
      (successiveCarrierPassage (successiveCarrierPassage cA (successiveCarrierPassage cJ
        (successiveCarrierPassage cF (successiveCarrierPassage cT cJ)))) cB) (regroupChain (A := A) (J := J) (F := F)
          (T := T) (B := B)) := by
  have c1 := ((commutesPass_assoc cA cJ cF).adjoint_of_unitary assocMat_unitary.1 assocMat_unitary.2).passKron
    (CommutesPass.passOne (cX := successiveCarrierPassage (successiveCarrierPassage cT cJ) cB))
  have c2 := (commutesPass_assoc cA (successiveCarrierPassage cJ cF)
    (successiveCarrierPassage (successiveCarrierPassage cT cJ) cB)).adjoint_of_unitary assocMat_unitary.1
    assocMat_unitary.2
  have c3 := (CommutesPass.passOne (cX := cA)).passKron ((commutesPass_assoc cJ cF
    (successiveCarrierPassage (successiveCarrierPassage cT cJ) cB)).adjoint_of_unitary assocMat_unitary.1
    assocMat_unitary.2)
  have c4 := (CommutesPass.passOne (cX := cA)).passKron ((CommutesPass.passOne (cX := cJ)).passKron
    (commutesPass_assoc cF (successiveCarrierPassage cT cJ) cB))
  have c5 := (CommutesPass.passOne (cX := cA)).passKron
    (commutesPass_assoc cJ (successiveCarrierPassage cF (successiveCarrierPassage cT cJ)) cB)
  have c6 := commutesPass_assoc cA (successiveCarrierPassage cJ (successiveCarrierPassage cF
    (successiveCarrierPassage cT cJ))) cB
  have h := ((((c1.passComp c2).passComp c3).passComp c4).passComp c5).passComp c6
  unfold regroupChain
  simpa only [Matrix.mul_assoc] using h

theorem regroupChain_unitary :
    (regroupChain (A := A) (J := J) (F := F) (T := T) (B := B))ᴴ * regroupChain = 1 ∧
      regroupChain (A := A) (J := J) (F := F) (T := T) (B := B) * (regroupChain)ᴴ = 1 := by
  have hu : ∀ (X Y Z : Type) [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z],
      (Carrier.assocMat X Y Z)ᴴ * Carrier.assocMat X Y Z = 1 ∧ Carrier.assocMat X Y Z * (Carrier.assocMat X Y Z)ᴴ = 1 :=
    fun X Y Z _ _ _ _ _ _ => ⟨assocMat_unitary.1, assocMat_unitary.2⟩
  unfold regroupChain
  exact unitary_mul' (hu _ _ _) (unitary_mul' (unitary_kron' unitary_one' (hu _ _ _))
    (unitary_mul' (unitary_kron' unitary_one' (unitary_kron' unitary_one' (hu _ _ _)))
      (unitary_mul' (unitary_kron' unitary_one' (unitary_adj' (hu _ _ _)))
        (unitary_mul' (unitary_adj' (hu _ _ _)) (unitary_kron' (unitary_adj' (hu _ _ _)) unitary_one')))))

end Regroup

section Corner

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀}
  {period : ℕ} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite charts) (k : ℕ) (r : Fin k)

local notation "OF" => outerCodeFamily _ _ M.hL M.hR
local notation "KK" => mirrorKindCharts M
local notation "T'" => pair.leftSupport
local notation "pR" => placeOne (outerCodeFamily _ _ M.hL M.hR) (listL k) r charts.left.referenceClass

theorem midRegroup_eq_chain (S₀ : List Bool) (b b' : Bool) (S₁ : List Bool) :
    midRegroup M k S₀ b b' S₁ = regroupChain := by
  refine Matrix.ext_of_mulVec_single fun i => ?_
  obtain ⟨⟨⟨a, x⟩, f⟩, ⟨⟨t, x'⟩, c⟩⟩ := i
  simp only [single_pair_tensorVec]
  rw [midRegroup_tv, regroupChain_tv]

/-- **The lists pass the list wire trivially**: the place is transparent for the exchange. -/
theorem exchange_transparent_place :
    Transparent (coordinateCodeExchange (D := T') (X := ListTupC M k)) pR := by
  intro a b
  rw [coordinateCodeExchange_block]
  split_ifs <;> simp

/-- The corner vector `e_s ↦ u_s = Θ_V(p ⊗ e_s)`. -/
def cornerInsT : Matrix (ListTupC M k × strType q [true]) T' ℂ :=
  legThetaColumn M k r true * vecInsL (X := T') pR

/-- The corner vector `e_{s'} ↦ v_{s'} = Θ_{Vᵛ}(p ⊗ e_{s'})`. -/
def cornerInsF : Matrix (ListTupC M k × strType q [false]) T' ℂ :=
  legThetaColumn M k r false * vecInsL (X := T') pR

theorem cornerInsT_commutes :
    CommutesPass (cornerPassC M) (stringPassColumn M k r [true]) (cornerInsT M k r) :=
  (commutesPass_vecInsL (exchange_transparent_place M k r)).passComp (legPass_commutesColumn M k r true)

theorem cornerInsF_commutes :
    CommutesPass (SymPlGH.Paper.StepsDualYB.mate (cornerPassC M)) (stringPassColumn M k r [false]) (cornerInsF M k r) :=
  (commutesPass_vecInsL (exchange_transparent_place M k r)).passComp (legPass_commutesColumn M k r false)

theorem cornerInsT_single (s : T') : cornerInsT M k r *ᵥ Pi.single s 1 = cornerU M k r s := by
  rw [cornerInsT, ← Matrix.mulVec_mulVec, vecInsL_mulVec]

theorem cornerInsF_single (s : T') : cornerInsF M k r *ᵥ Pi.single s 1 = cornerV M k r s := by
  rw [cornerInsF, ← Matrix.mulVec_mulVec, vecInsL_mulVec]

/-- The regrouping `(Ȳ' ⊗ (𝒩 ⊗ Z')) ⊗ Y' → 𝒩 ⊗ (Ȳ' ⊗ (Z' ⊗ Y'))`, the lists to the front. -/
def regroupV : Matrix (VCoordC M k) ((T' × (ListTupC M k × (T' × Fin q))) × T') ℂ :=
  Matrix.of fun v a => if a = ((v.2.1, (v.1, v.2.2.1)), v.2.2.2) then 1 else 0

theorem regroupV_mul_apply {W : Type} (Y : Matrix ((T' × (ListTupC M k × (T' × Fin q))) × T') W ℂ)
    (v : VCoordC M k) (w : W) : (regroupV M k * Y) v w = Y ((v.2.1, (v.1, v.2.2.1)), v.2.2.2) w := by
  simp [regroupV, Matrix.mul_apply]

theorem mul_regroupV_apply {Z : Type} (X : Matrix Z (VCoordC M k) ℂ) (z : Z)
    (a : (T' × (ListTupC M k × (T' × Fin q))) × T') :
    (X * regroupV M k) z a = X z (a.1.2.1, (a.1.1, (a.1.2.2, a.2))) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (a.1.2.1, (a.1.1, (a.1.2.2, a.2)))]
  · simp [regroupV]
  · rintro ⟨g, s, w, s'⟩ _ hx
    simp only [regroupV, Matrix.of_apply]
    rw [if_neg, mul_zero]
    intro h
    apply hx
    rw [h]
  · simp

theorem regroupV_kron (A : Matrix T' T' ℂ) (B : Matrix (T' × Fin q) (T' × Fin q) ℂ) (C' : Matrix T' T' ℂ) :
    ((1 : Matrix (ListTupC M k) (ListTupC M k) ℂ) ⊗ₖ (A ⊗ₖ (B ⊗ₖ C'))) * regroupV M k =
      regroupV M k * ((A ⊗ₖ ((1 : Matrix (ListTupC M k) (ListTupC M k) ℂ) ⊗ₖ B)) ⊗ₖ C') := by
  ext v a
  rw [mul_regroupV_apply, regroupV_mul_apply]
  simp only [Matrix.kroneckerMap_apply]
  ring

theorem regroupV_commutes (hfin : FinitePowerRays (transportedProjection (transferAmbPassC M k)
    (transferRangeProjC M k r))) :
    CommutesPass (successiveCarrierPassage (successiveCarrierPassage (SymPlGH.Paper.StepsDualYB.mate (cornerPassC M))
        (listPass (OF) (listL k) (hostZPassR M))) (cornerPassC M)) (transferAmbPassC M k) (regroupV M k) := by
  rw [commutesPass_iff_block]
  intro a b
  simp only [passageBlock_listPass, passageBlock_successiveCarrierPassage, kron_finsum_right, kron_finsum_left,
    Matrix.sum_mul, Matrix.mul_sum, regroupV_kron]
  exact Finset.sum_comm

/-- **The gluing map of the host read on the corners**: `F(e_s ⊗ x ⊗ e_{s'}) = H^* Θ(u_s ⊗ x ⊗ v_{s'})`. -/
def cornerGlue : Matrix (ListTupC M k × (T' × Fin q)) ((T' × (ListTupC M k × (Fin q × Fin q))) × T') ℂ :=
  (hostStrChartC M k r)ᴴ * gluingFront M k r false [] *
    ((cornerInsT M k r ⊗ₖ (1 : Matrix (ListTupC M k × (Fin q × Fin q)) (ListTupC M k × (Fin q × Fin q)) ℂ)) ⊗ₖ
      cornerInsF M k r)

theorem hostChartAdj_commutes (hfin : FinitePowerRays (transportedProjection (transferAmbPassC M k)
    (transferRangeProjC M k r))) (hk : 0 < k) :
    CommutesPass (stringPassColumn M k r [true, false]) (listPass (OF) (listL k) (hostZPassR M))
      (hostStrChartC M k r)ᴴ :=
  commutesPass_chart_adjoint _ _ _ _ (stringPass_hostColumn M k r hfin hk)
    (stringPass_onRangeColumn M k r hfin hk [true, false]).1 (listPass_coiso M k (hostZPassR M) (hostZPass_unitaryC M).2)
    (hostChart_adj_returning M k r)

theorem gluingFront_commutes (hfin : FinitePowerRays (transportedProjection (transferAmbPassC M k)
    (transferRangeProjC M k r))) (hk : 0 < k) (b' : Bool) (S₁ : List Bool) :
    CommutesPass (successiveCarrierPassage (successiveCarrierPassage (stringPassColumn M k r [true])
      (transferPassC M k r)) (stringPassColumn M k r (b' :: S₁))) (stringPassColumn M k r (true :: b' :: S₁))
      (gluingFront M k r b' S₁) :=
  stringPass_gluingColumn M k r hfin hk [] true b' S₁

theorem cornerGlue_commutes (hfin : FinitePowerRays (transportedProjection (transferAmbPassC M k)
    (transferRangeProjC M k r))) (hk : 0 < k) :
    CommutesPass (successiveCarrierPassage (successiveCarrierPassage (cornerPassC M) (transferPassC M k r))
      (SymPlGH.Paper.StepsDualYB.mate (cornerPassC M))) (listPass (OF) (listL k) (hostZPassR M)) (cornerGlue M k r) := by
  have h1 := ((cornerInsT_commutes M k r).passKron (CommutesPass.passOne (cX := transferPassC M k r))).passKron
    (cornerInsF_commutes M k r)
  have h := (h1.passComp (gluingFront_commutes M k r hfin hk false [])).passComp (hostChartAdj_commutes M k r hfin hk)
  unfold cornerGlue
  simpa only [Matrix.mul_assoc] using h

theorem cornerGlue_apply (w : ListTupC M k × (T' × Fin q)) (s s' : T') (x : ListTupC M k × (Fin q × Fin q)) :
    cornerGlue M k r w ((s, x), s') = cornerK M k r s s' w x := by
  have e : ((cornerInsT M k r ⊗ₖ (1 : Matrix (ListTupC M k × (Fin q × Fin q)) (ListTupC M k × (Fin q × Fin q)) ℂ)) ⊗ₖ
      cornerInsF M k r) *ᵥ Pi.single ((s, x), s') 1 = insCorner M k r s s' *ᵥ Pi.single x 1 := by
    rw [single_pair_tensorVec, single_pair_tensorVec, kron_mulVec_tv, kron_mulVec_tv, Matrix.one_mulVec,
      cornerInsT_single, cornerInsF_single, insCorner_mulVec]
  have h1 : cornerGlue M k r w ((s, x), s') = (cornerGlue M k r *ᵥ Pi.single ((s, x), s') 1) w := by
    simp [Matrix.mulVec_single]
  have h2 : cornerK M k r s s' w x = (cornerK M k r s s' *ᵥ Pi.single x 1) w := by
    simp [Matrix.mulVec_single]
  rw [h1, h2, ← hostGlue_corner, cornerGlue, ← Matrix.mulVec_mulVec, e, Matrix.mulVec_mulVec]

end Corner

end SymPlGH.Paper.Section15Steps.Corner
