module

public import SymPlGH.Evaluation.Odd.Fine.PaddedPresentation
public import SymPlGH.Evaluation.Odd.Fine.CarrierBim
public import SymPlGH.Evaluation.Odd.Chains.BimSeed

/-!
# The free presentations read an opened seed as its vector (Lemma 15.16)

Lemma 15.16 (the free presentations `pK ⊗ D_L` and `D_L ⊗ pK` of the cut
probe, and the unit flip), Section 15 (the opened seeds, and the free
presentation `x ⊗ k ↦ (1 ⊗ x) k`).

For a carrier `P` on `Y`, its opening `F(P)` at a passing component and a vector `w` of `P` passed literally by the
reference, the opened seed `s_w : 1 → F(P)`, `x ↦ x ((Vᴴ η) ⊗ w)`, is read by the free presentation
`F(P) ⊗_K Z ≅ Y ⊗ Z` beside every bimodule `Z` as `w ⊗ 1` (`presentLeft_seed`), and by `Z ⊗_K F(P) ≅ Z ⊗ Y` as
`1 ⊗ w` (`presentRight_seed`): the vectors `1 ⊗ y` read the left action of the corner by the trace
(`unitTensor_seed`), and the trace of the basis expands the unit. For a cut `D ↪ F(P)` by a position `z` and a state
`η_D` of `D` whose image is the seed cut by `z`, the free presentations of the cut read `η_D` the same way
(`presentCut_unit`, `presentCutRight_unit`): the position acts trivially beside `Z`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory Matrix MulOpposite SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
open scoped Kronecker

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} (R : F.SlotResolution sort k) {r : ℕ} {V : Matrix (Fin k) (Fin r) ℂ}
  (hV : CornerData R.refAlg V) (hp : V * Vᴴ ∈ R.refAlg)
  {Y : Type} [Fintype Y] [DecidableEq Y] (P : F.Carrier Y) (Z : BimCat (cornerRefFrobenius hV))

variable {R hV} in
/-- The matrix of a map into a balanced product `D ⊗ W`, indexed by the coordinates of the product. -/
abbrev matBalL {X D W : BimCat (cornerRefFrobenius hV)} (f : X ⟶ D ⊗ W) :
    Matrix (Fin (BimCat.bc D W).d) X.bim.ι ℂ :=
  BimCat.mat f

/-- The opened seed vector is the vector read through the unit vectors `1 ⊗ y`. -/
theorem seedVec_eq_unitTensor (pP : CPass R V P) (w : Matrix Y Unit ℂ) :
    (carrierData R P hV hp pP).seedVec w = unitTensor R hV hp P pP * w := by
  have hu : ∀ (a : Fin r) (y y' : Y),
      unitTensor R hV hp P pP (a, y) y' = (Vᴴ * R.unitCol) a () * if y = y' then 1 else 0 :=
    fun _ _ _ => rfl
  have h : ∀ (a : Fin r) (y : Y), ((Vᴴ * R.unitCol) ⊗ₖ w) (a, y) ((), ()) =
      ∑ y', unitTensor R hV hp P pP (a, y) y' * w y' () := by
    intro a y
    simp only [hu]
    rw [Finset.sum_eq_single y (fun y' _ hy' => by simp [Ne.symm hy']) (by simp)]
    simp
  ext q u
  rw [Matrix.mul_apply]
  obtain ⟨a, y⟩ := q
  exact h a y

/-- **The unit vectors read the columns of the opened seed by the trace**: `ûᴴ s_w(b_j) = τ(b_j) w`. -/
theorem unitTensor_seed (pP : CPass R V P) {w : Matrix Y Unit ℂ}
    (hw : (carrierData R P hV hp pP).PassesLiterally w) :
    (unitTensor R hV hp P pP)ᴴ * BimCat.mat ((carrierData R P hV hp pP).seed hw) =
      Matrix.of fun (y : Y) (j : Fin (cornerRefFrobenius hV).k) =>
        (cornerRefFrobenius hV).τ ((cornerRefFrobenius hV).b j) * w y () := by
  have hm : BimCat.mat ((carrierData R P hV hp pP).seed hw) =
      Fine.unitColumns (cornerRefFrobenius hV) (FO R hV hp P pP).bim (unitTensor R hV hp P pP * w) := by
    rw [← seedVec_eq_unitTensor]
    rfl
  have hcol : ∀ (A : Matrix Y (FO R hV hp P pP).bim.ι ℂ) (v : Matrix (FO R hV hp P pP).bim.ι Unit ℂ),
      A * Fine.unitColumns (cornerRefFrobenius hV) (FO R hV hp P pP).bim v =
        Matrix.of fun (y : Y) (j : Fin (cornerRefFrobenius hV).k) =>
          (A * ((FO R hV hp P pP).bim.left ((cornerRefFrobenius hV).b j) * v)) y () := by
    intro A v
    ext y j
    simp only [Matrix.mul_apply, Fine.unitColumns, Matrix.of_apply]
  rw [hm, hcol]
  ext y j
  have hj := unitTensor_left R hV hp P pP ((cornerRefFrobenius hV).b j)
  have e : (unitTensor R hV hp P pP)ᴴ *
      ((FO R hV hp P pP).bim.left ((cornerRefFrobenius hV).b j) * (unitTensor R hV hp P pP * w)) =
        (cornerRefFrobenius hV).τ ((cornerRefFrobenius hV).b j) • w := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hj, Matrix.smul_mul, Matrix.one_mul]
  simp only [Matrix.of_apply, e, Matrix.smul_apply, smul_eq_mul]

/-- **The left free presentation reads the opened seed as its vector**: beside every bimodule `Z`,
`F(P) ⊗_K Z ≅ Y ⊗ Z` carries `(s_w ⊗ 1_Z) λ⁻¹` to `z ↦ w ⊗ z`. -/
theorem presentLeft_seed (pP : CPass R V P) {w : Matrix Y Unit ℂ}
    (hw : (carrierData R P hV hp pP).PassesLiterally w) :
    presentLeft R hV hp P Z pP * matBalL ((λ_ Z).inv ≫ ((carrierData R P hV hp pP).seed hw ▷ Z)) =
      Matrix.of fun (q : Y × Z.bim.ι) (z' : Z.bim.ι) => w q.1 () * if q.2 = z' then 1 else 0 := by
  have hA : (BimCat.unitObj (cornerRefFrobenius hV)).bim.balancing Z.bim (cornerRefFrobenius hV).toSeparability *
      (BimCat.actL Z)ᴴ = (BimCat.actL Z)ᴴ := by
    rw [← BimCat.actL_adj_mul, Matrix.mul_assoc, BimCat.actL_mul_adj, Matrix.mul_one]
  set s := (carrierData R P hV hp pP).seed hw
  set B := (FO R hV hp P pP).bim.balancing Z.bim (cornerRefFrobenius hV).toSeparability
  set B' := (BimCat.unitObj (cornerRefFrobenius hV)).bim.balancing Z.bim (cornerRefFrobenius hV).toSeparability
  set E := (BimCat.bc (FO R hV hp P pP) Z).E
  set E' := (BimCat.bc (BimCat.unitObj (cornerRefFrobenius hV)) Z).E
  have comm : B * (BimCat.mat s ⊗ₖ (1 : Matrix Z.bim.ι Z.bim.ι ℂ)) =
      (BimCat.mat s ⊗ₖ (1 : Matrix Z.bim.ι Z.bim.ι ℂ)) * B' :=
    RefBimodule.balancing_tensor_comm (cornerRefFrobenius hV).toSeparability s (𝟙 Z)
  have hB : B * B = B := (FO R hV hp P pP).bim.balancing_idem Z.bim (cornerRefFrobenius hV).toSeparability
  have hB' : B' * B' = B' :=
    (BimCat.unitObj (cornerRefFrobenius hV)).bim.balancing_idem Z.bim (cornerRefFrobenius hV).toSeparability
  have hE : E * Eᴴ = B := (BimCat.bc (FO R hV hp P pP) Z).range
  have hE' : E' * E'ᴴ = B' := (BimCat.bc (BimCat.unitObj (cornerRefFrobenius hV)) Z).range
  have hcomp : matBalL ((λ_ Z).inv ≫ (s ▷ Z)) =
      Eᴴ * (BimCat.mat s ⊗ₖ (1 : Matrix Z.bim.ι Z.bim.ι ℂ)) * E' * (E'ᴴ * (BimCat.actL Z)ᴴ) := by
    change BimCat.tmat (BimCat.mat s) (1 : Matrix Z.bim.ι Z.bim.ι ℂ) * (BimCat.actL Z * E')ᴴ = _
    rw [Matrix.conjTranspose_mul]
    rfl
  have hs := unitTensor_seed R hV hp P pP hw
  rw [hcomp]
  calc presentLeft R hV hp P Z pP * (Eᴴ * (BimCat.mat s ⊗ₖ (1 : Matrix Z.bim.ι Z.bim.ι ℂ)) * E' *
        (E'ᴴ * (BimCat.actL Z)ᴴ))
      = (unitTensor R hV hp P pP ⊗ₖ (1 : Matrix Z.bim.ι Z.bim.ι ℂ))ᴴ * B * (E * Eᴴ) *
          (BimCat.mat s ⊗ₖ (1 : Matrix Z.bim.ι Z.bim.ι ℂ)) * (E' * E'ᴴ) * (BimCat.actL Z)ᴴ := by
        unfold presentLeft presentMap
        simp only [Matrix.mul_assoc]
        rfl
    _ = (unitTensor R hV hp P pP ⊗ₖ (1 : Matrix Z.bim.ι Z.bim.ι ℂ))ᴴ *
          (BimCat.mat s ⊗ₖ (1 : Matrix Z.bim.ι Z.bim.ι ℂ)) * (BimCat.actL Z)ᴴ := by
        rw [hE, hE', Matrix.mul_assoc _ B B, hB, Matrix.mul_assoc _ B, comm]
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc B' B', hB', hA]
    _ = (((unitTensor R hV hp P pP)ᴴ * BimCat.mat s) ⊗ₖ (1 : Matrix Z.bim.ι Z.bim.ι ℂ)) *
          (BimCat.actL Z)ᴴ := by
        rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
          Matrix.one_mul]
    _ = _ := by
        rw [hs]
        ext ⟨y, z⟩ z'
        rw [Matrix.mul_apply, Fintype.sum_prod_type]
        simp only [Matrix.kroneckerMap_apply, Matrix.of_apply, Matrix.one_apply, Matrix.conjTranspose_apply,
          BimCat.actL, mul_ite, mul_one, mul_zero]
        rw [Finset.sum_comm]
        rw [Finset.sum_eq_single z (fun z'' _ hz => by simp [Ne.symm hz]) (by simp)]
        simp only [ite_true]
        have hexp := BimCat.left_expand Z (1 : cornerAlg hV)
        rw [map_one] at hexp
        have h1 := congrFun (congrFun hexp z) z'
        simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, mul_one] at h1
        have hsa : ∀ j, star ((Z.bim.left ((cornerRefFrobenius hV).b j)) z' z) =
            (Z.bim.left ((cornerRefFrobenius hV).b j)) z z' := by
          intro j
          rw [← Matrix.conjTranspose_apply, BimCat.left_b_adj]
        simp only [hsa]
        calc ∑ j, (cornerRefFrobenius hV).τ ((cornerRefFrobenius hV).b j) * w y () *
              (Z.bim.left ((cornerRefFrobenius hV).b j)) z z'
            = w y () * ∑ j, (cornerRefFrobenius hV).τ ((cornerRefFrobenius hV).b j) *
              (Z.bim.left ((cornerRefFrobenius hV).b j)) z z' := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun j _ => by ring
          _ = _ := by
              rw [← h1, Matrix.one_apply]
              split_ifs <;> simp

variable {R hV} in
/-- The matrix of a map into a balanced product `W ⊗ D`, indexed by the coordinates of the product. -/
abbrev matBalR {X D W : BimCat (cornerRefFrobenius hV)} (f : X ⟶ W ⊗ D) :
    Matrix (Fin (BimCat.bc W D).d) X.bim.ι ℂ :=
  BimCat.mat f

/-- **The right free presentation reads the opened seed as its vector**: beside every bimodule `Z`,
`Z ⊗_K F(P) ≅ Z ⊗ Y` carries `(1_Z ⊗ s_w) ρ⁻¹` to `z ↦ z ⊗ w`. -/
theorem presentRight_seed (pP : CPass R V P) {w : Matrix Y Unit ℂ}
    (hw : (carrierData R P hV hp pP).PassesLiterally w) :
    presentRight R hV hp P Z pP * matBalR ((ρ_ Z).inv ≫ (Z ◁ (carrierData R P hV hp pP).seed hw)) =
      Matrix.of fun (q : Z.bim.ι × Y) (z' : Z.bim.ι) => (if q.1 = z' then 1 else 0) * w q.2 () := by
  have hA : Z.bim.balancing (BimCat.unitObj (cornerRefFrobenius hV)).bim (cornerRefFrobenius hV).toSeparability *
      (BimCat.actR Z)ᴴ = (BimCat.actR Z)ᴴ := by
    rw [← BimCat.actR_adj_mul, Matrix.mul_assoc, BimCat.actR_mul_adj, Matrix.mul_one]
  set s := (carrierData R P hV hp pP).seed hw
  set B := Z.bim.balancing (FO R hV hp P pP).bim (cornerRefFrobenius hV).toSeparability
  set B' := Z.bim.balancing (BimCat.unitObj (cornerRefFrobenius hV)).bim (cornerRefFrobenius hV).toSeparability
  set E := (BimCat.bc Z (FO R hV hp P pP)).E
  set E' := (BimCat.bc Z (BimCat.unitObj (cornerRefFrobenius hV))).E
  have comm : B * ((1 : Matrix Z.bim.ι Z.bim.ι ℂ) ⊗ₖ BimCat.mat s) =
      ((1 : Matrix Z.bim.ι Z.bim.ι ℂ) ⊗ₖ BimCat.mat s) * B' :=
    RefBimodule.balancing_tensor_comm (cornerRefFrobenius hV).toSeparability (𝟙 Z) s
  have hB : B * B = B := Z.bim.balancing_idem (FO R hV hp P pP).bim (cornerRefFrobenius hV).toSeparability
  have hB' : B' * B' = B' :=
    Z.bim.balancing_idem (BimCat.unitObj (cornerRefFrobenius hV)).bim (cornerRefFrobenius hV).toSeparability
  have hE : E * Eᴴ = B := (BimCat.bc Z (FO R hV hp P pP)).range
  have hE' : E' * E'ᴴ = B' := (BimCat.bc Z (BimCat.unitObj (cornerRefFrobenius hV))).range
  have hcomp : matBalR ((ρ_ Z).inv ≫ (Z ◁ s)) =
      Eᴴ * ((1 : Matrix Z.bim.ι Z.bim.ι ℂ) ⊗ₖ BimCat.mat s) * E' * (E'ᴴ * (BimCat.actR Z)ᴴ) := by
    change BimCat.tmat (1 : Matrix Z.bim.ι Z.bim.ι ℂ) (BimCat.mat s) * (BimCat.actR Z * E')ᴴ = _
    rw [Matrix.conjTranspose_mul]
    rfl
  have hs := unitTensor_seed R hV hp P pP hw
  rw [hcomp]
  calc presentRight R hV hp P Z pP * (Eᴴ * ((1 : Matrix Z.bim.ι Z.bim.ι ℂ) ⊗ₖ BimCat.mat s) * E' *
        (E'ᴴ * (BimCat.actR Z)ᴴ))
      = ((1 : Matrix Z.bim.ι Z.bim.ι ℂ) ⊗ₖ unitTensor R hV hp P pP)ᴴ * B * (E * Eᴴ) *
          ((1 : Matrix Z.bim.ι Z.bim.ι ℂ) ⊗ₖ BimCat.mat s) * (E' * E'ᴴ) * (BimCat.actR Z)ᴴ := by
        unfold presentRight presentMapR
        simp only [Matrix.mul_assoc]
        rfl
    _ = ((1 : Matrix Z.bim.ι Z.bim.ι ℂ) ⊗ₖ unitTensor R hV hp P pP)ᴴ *
          ((1 : Matrix Z.bim.ι Z.bim.ι ℂ) ⊗ₖ BimCat.mat s) * (BimCat.actR Z)ᴴ := by
        rw [hE, hE', Matrix.mul_assoc _ B B, hB, Matrix.mul_assoc _ B, comm]
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc B' B', hB', hA]
    _ = ((1 : Matrix Z.bim.ι Z.bim.ι ℂ) ⊗ₖ ((unitTensor R hV hp P pP)ᴴ * BimCat.mat s)) *
          (BimCat.actR Z)ᴴ := by
        rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
          Matrix.one_mul]
    _ = _ := by
        rw [hs]
        ext ⟨z, y⟩ z'
        rw [Matrix.mul_apply, Fintype.sum_prod_type]
        simp only [Matrix.kroneckerMap_apply, Matrix.of_apply, Matrix.one_apply, Matrix.conjTranspose_apply,
          BimCat.actR, ite_mul, one_mul, zero_mul]
        rw [Finset.sum_eq_single z (fun z'' _ hz => by simp [Ne.symm hz]) (by simp)]
        simp only [ite_true]
        have hexp := BimCat.right_expand Z (1 : cornerAlg hV)
        rw [MulOpposite.op_one, map_one] at hexp
        have h1 := congrFun (congrFun hexp z) z'
        simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, mul_one] at h1
        have hsa : ∀ j, star ((Z.bim.right (op ((cornerRefFrobenius hV).b j))) z' z) =
            (Z.bim.right (op ((cornerRefFrobenius hV).b j))) z z' := by
          intro j
          rw [← Matrix.conjTranspose_apply, BimCat.right_b_adj]
        simp only [hsa]
        calc ∑ j, (cornerRefFrobenius hV).τ ((cornerRefFrobenius hV).b j) * w y () *
              (Z.bim.right (op ((cornerRefFrobenius hV).b j))) z z'
            = w y () * ∑ j, (cornerRefFrobenius hV).τ ((cornerRefFrobenius hV).b j) *
              (Z.bim.right (op ((cornerRefFrobenius hV).b j))) z z' := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun j _ => by ring
          _ = _ := by
              rw [← h1, Matrix.one_apply]
              split_ifs <;> simp

section Cut

variable {D : BimCat (cornerRefFrobenius hV)} {z : 𝟙_ (BimCat (cornerRefFrobenius hV)) ⟶ 𝟙_ (BimCat (cornerRefFrobenius hV))}

/-- **The free presentation of the cut reads the unit of the cut as the seed vector** (Lemma 15.16): for a
state `η_D` of the cut `D ↪ F(P)` whose image is the seed cut by the position `z`, beside every bimodule `Z` on which
`z` acts trivially on the left, `D ⊗_K Z ≅ Y ⊗ Z` carries `(η_D ⊗ 1_Z) λ⁻¹` to `z ↦ w ⊗ z`. -/
theorem presentCut_unit (pP : CPass R V P) (ι : D ⟶ FO R hV hp P pP) {w : Matrix Y Unit ℂ}
    (hw : (carrierData R P hV hp pP).PassesLiterally w) (ηD : 𝟙_ (BimCat (cornerRefFrobenius hV)) ⟶ D)
    (hD : ηD ≫ ι = (carrierData R P hV hp pP).seed hw ≫ unitLeft z (FO R hV hp P pP))
    (pF : UnitCommutes z (FO R hV hp P pP)) (hZ : unitLeft z Z = 𝟙 Z) :
    presentCut R hV hp P Z pP ι * matBalL ((λ_ Z).inv ≫ (ηD ▷ Z)) =
      Matrix.of fun (q : Y × Z.bim.ι) (z' : Z.bim.ι) => w q.1 () * if q.2 = z' then 1 else 0 := by
  have hcut : unitLeft z (FO R hV hp P pP) ▷ Z = 𝟙 _ := by
    rw [unitLeft_eq_unitRight pF, ← whiskerLeft_unitLeft, hZ, MonoidalCategory.whiskerLeft_id]
  have e : matBalL ((λ_ Z).inv ≫ ((carrierData R P hV hp pP).seed hw ▷ Z)) =
      BimCat.tmat (BimCat.mat ι) (1 : Matrix Z.bim.ι Z.bim.ι ℂ) * matBalL ((λ_ Z).inv ≫ (ηD ▷ Z)) := by
    change _ = BimCat.mat (ι ▷ Z) * BimCat.mat ((λ_ Z).inv ≫ (ηD ▷ Z))
    rw [← BimCat.mat_comp]
    congr 1
    rw [Category.assoc, ← comp_whiskerRight, hD, comp_whiskerRight, hcut, Category.comp_id]
  rw [presentCut, Matrix.mul_assoc, ← e, presentLeft_seed]

/-- **The right free presentation of the cut reads the unit of the cut as the seed vector**: beside every bimodule
`Z` on which `z` acts trivially on the right, `Z ⊗_K D ≅ Z ⊗ Y` carries `(1_Z ⊗ η_D) ρ⁻¹` to `z ↦ z ⊗ w`. -/
theorem presentCutRight_unit (pP : CPass R V P) (ι : D ⟶ FO R hV hp P pP) {w : Matrix Y Unit ℂ}
    (hw : (carrierData R P hV hp pP).PassesLiterally w) (ηD : 𝟙_ (BimCat (cornerRefFrobenius hV)) ⟶ D)
    (hD : ηD ≫ ι = (carrierData R P hV hp pP).seed hw ≫ unitLeft z (FO R hV hp P pP))
    (hZ : unitRight z Z = 𝟙 Z) :
    presentCutRight R hV hp P Z pP ι * matBalR ((ρ_ Z).inv ≫ (Z ◁ ηD)) =
      Matrix.of fun (q : Z.bim.ι × Y) (z' : Z.bim.ι) => (if q.1 = z' then 1 else 0) * w q.2 () := by
  have hcut : Z ◁ unitLeft z (FO R hV hp P pP) = 𝟙 _ := by
    rw [whiskerLeft_unitLeft, hZ, MonoidalCategory.id_whiskerRight]
  have e : matBalR ((ρ_ Z).inv ≫ (Z ◁ (carrierData R P hV hp pP).seed hw)) =
      BimCat.tmat (1 : Matrix Z.bim.ι Z.bim.ι ℂ) (BimCat.mat ι) * matBalR ((ρ_ Z).inv ≫ (Z ◁ ηD)) := by
    change _ = BimCat.mat (Z ◁ ι) * BimCat.mat ((ρ_ Z).inv ≫ (Z ◁ ηD))
    rw [← BimCat.mat_comp]
    congr 1
    rw [Category.assoc, ← MonoidalCategory.whiskerLeft_comp, hD, MonoidalCategory.whiskerLeft_comp, hcut,
      Category.comp_id]
  rw [presentCutRight, Matrix.mul_assoc, ← e, presentRight_seed]

end Cut
