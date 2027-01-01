module

public import SymPlGH.Evaluation.Odd.Codes.FrobCoproductPass
public import SymPlGH.Evaluation.Odd.Codes.FrobFramePassage
public import SymPlGH.Core.SuccessivePassageUnitarity
public import SymPlGH.Evaluation.Odd.Fine.RegularStandard

/-!
# The coproduct of the unit passes a carrier, and right multiplications by images pass a carrier (Theorem 13.16 and
Lemma 13.19)

Section 13 (naturality of a passage for the products, units and their adjoints), Lemma 13.19 (moving
`γ_i(d)` from the left to the right of `Y` by `c_Y` equals passing `d` through `Y` and merging it into that same
slot there).

* `successive_mul_coproductUnit`: for a passage `A` of a code through a space with the passage laws, passing the two
  legs of `v = m^* η` through the space, the left leg first, gives `v` beside the space;
  `successive_coproductUnit_apply` in entries, `sum_coproductUnit_smul_passageBlock` in blocks;
  `FrobPassLaws.cast`: the passage laws along an equality of codes.
* `carrierPass_mul_frobRight_image`: through the passage of the regular frame through a carrier, the right
  multiplication by the image `γ_j(e_h)` of a point becomes the sum over the points `h'` of the right
  multiplications by `γ_j(e_{h'})` after the block `h' ← h` of the passage of the code through the carrier;
  `frobRight_image_kron_one`: in the opened form `cᴴ (1 ⊗ R) c`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix SymPlGH.CopyPartition
open SymPlGH.Evaluation.Odd.Fine (frobRight)
open scoped Matrix Kronecker

/-- The passage across the empty cable is an isometry. -/
theorem unitCarrierPassage_conjTranspose_mul {H : Type} [Fintype H] [DecidableEq H] :
    (unitCarrierPassage (H := H))ᴴ * (unitCarrierPassage (H := H)) = 1 := by
  ext ⟨u, y⟩ ⟨u', y'⟩
  simp only [unitCarrierPassage, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply,
    Fintype.sum_prod_type, Matrix.one_apply]
  cases u
  cases u'
  by_cases h : y = y'
  · subst h
    simp
  · simp [h, Ne.symm h]

/-- **The coproduct of the unit passes a space through a passage with the passage laws** (Section 13): the successive
passage of the two legs of `m^* η` is `m^* η` beside the space. -/
theorem successive_mul_coproductUnit (K : FrobCode) {Y : Type} [Fintype Y] [DecidableEq Y]
    {A : Matrix (Y × K.H) (K.H × Y) ℂ} (L : FrobPassLaws K A) :
    successiveCablePassage A A * ((K.mᴴ * K.η) ⊗ₖ (1 : Matrix Y Y ℂ)) =
      ((1 : Matrix Y Y ℂ) ⊗ₖ (K.mᴴ * K.η)) * unitCarrierPassage (H := Y) := by
  have key := conjTranspose_successive_mul_coproductUnit K L
  have hS := (successiveCablePassage_unitary A A L.iso L.coiso L.iso L.coiso).2
  have e : (1 : Matrix Y Y ℂ) ⊗ₖ (K.mᴴ * K.η) =
      successiveCablePassage A A * ((K.mᴴ * K.η) ⊗ₖ (1 : Matrix Y Y ℂ)) * (unitCarrierPassage (H := Y))ᴴ := by
    rw [Matrix.mul_assoc, ← key, ← Matrix.mul_assoc, hS, Matrix.one_mul]
  rw [e, Matrix.mul_assoc _ _ (unitCarrierPassage (H := Y)), unitCarrierPassage_conjTranspose_mul, Matrix.mul_one]

/-- **The coproduct of the unit passes a space**, in entries: `∑_{h,h',y₁} v(h,h') A(y,h₁ ← h,y₁) A(y₁,h₂ ← h',y')
= v(h₁,h₂) δ(y,y')`. -/
theorem successive_coproductUnit_apply (K : FrobCode) {Y : Type} [Fintype Y] [DecidableEq Y]
    {A : Matrix (Y × K.H) (K.H × Y) ℂ} (L : FrobPassLaws K A) (y : Y) (h₁ h₂ : K.H) (y' : Y) :
    ∑ h, ∑ h', ∑ y₁, (K.mᴴ * K.η) (h, h') () * A (y, h₁) (h, y₁) * A (y₁, h₂) (h', y') =
      (K.mᴴ * K.η) (h₁, h₂) () * if y = y' then 1 else 0 := by
  have e := congrFun (congrFun (successive_mul_coproductUnit K L) (y, (h₁, h₂))) ((), y')
  generalize K.mᴴ * K.η = v at e ⊢
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
    successiveCablePassage, passageBlock, unitCarrierPassage, Matrix.submatrix_apply] at e
  simp only [Fintype.sum_unique, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true] at e
  calc ∑ h, ∑ h', ∑ y₁, v (h, h') () * A (y, h₁) (h, y₁) * A (y₁, h₂) (h', y')
      = ∑ h, ∑ h', (∑ y₁, A (y, h₁) (h, y₁) * A (y₁, h₂) (h', y')) * v (h, h') () := by
        refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun h' _ => ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun y₁ _ => by ring
    _ = _ := by
        rw [e]
        split_ifs <;> simp

/-- **The passage laws transport along an equality of codes**, on the cast coordinates. -/
theorem FrobPassLaws.cast {K₁ K₂ : FrobCode} (h : K₁ = K₂) {Y : Type} [Fintype Y] [DecidableEq Y]
    {A : Matrix (Y × K₁.H) (K₁.H × Y) ℂ} (L : FrobPassLaws K₁ A) :
    FrobPassLaws K₂ (A.submatrix (Prod.map id (_root_.cast (congrArg FrobCode.H h).symm))
      (Prod.map (_root_.cast (congrArg FrobCode.H h).symm) id)) := by
  subst h
  have e : A.submatrix (Prod.map id (_root_.cast (congrArg FrobCode.H (rfl : K₁ = K₁)).symm))
      (Prod.map (_root_.cast (congrArg FrobCode.H (rfl : K₁ = K₁)).symm) id) = A := by
    ext ⟨y, a⟩ ⟨a', y'⟩
    rfl
  rw [e]
  exact L

/-- **The coproduct of the unit passes a space, in blocks**: `∑_{h,h'} v(h,h') P_{h₁ h} P_{h₂ h'} = v(h₁,h₂) 1`. -/
theorem sum_coproductUnit_smul_passageBlock (K : FrobCode) {Y : Type} [Fintype Y] [DecidableEq Y]
    {A : Matrix (Y × K.H) (K.H × Y) ℂ} (L : FrobPassLaws K A) (h₁ h₂ : K.H) :
    ∑ h, ∑ h', (K.mᴴ * K.η) (h, h') () • (passageBlock A h₁ h * passageBlock A h₂ h') =
      (K.mᴴ * K.η) (h₁, h₂) () • (1 : Matrix Y Y ℂ) := by
  ext y y'
  have e := successive_coproductUnit_apply K L y h₁ h₂ y'
  generalize K.mᴴ * K.η = v at e ⊢
  rw [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, ← e, Matrix.sum_apply]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, passageBlock, Finset.mul_sum]
  exact Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun h' _ => Finset.sum_congr rfl fun y₁ _ => by ring

namespace FrobCodeFamily.Coords.FrameResolution

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : FrobCodeFamily σ} {C : F.Coords} {k : ℕ}
  (R : C.FrameResolution k) {Y : Type} [Fintype Y] [DecidableEq Y] (V : F.Carrier Y)

/-- **A merged line passes a carrier**, in entries at a sort: the image of `h` left of `y` is the sum over the points
`h'` of the passage of the code of the sort, times the image of `h'` right of `y'`. -/
theorem carrierPass_image_apply (s : σ) (h : (F.code s).H) (j : C.PlaceQ) (y y₁ : Y) (t : Fin k) :
    ∑ u, R.carrierPass V (y₁, t) (u, y) * R.image ⟨s, h⟩ j u () =
      ∑ h', V.pass s (y₁, h') (h, y) * R.image ⟨s, h'⟩ j t () := by
  have e := congrFun (congrFun (R.carrierPass_image V ⟨s, h⟩ j y) (y₁, t)) ()
  have hl : (R.carrierPass V * columnTensor (R.image ⟨s, h⟩ j) (SymPlGH.Evaluation.Odd.Chains.basisCol y)) (y₁, t) () =
      ∑ u, R.carrierPass V (y₁, t) (u, y) * R.image ⟨s, h⟩ j u () := by
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, columnTensor, Matrix.of_apply,
      SymPlGH.Evaluation.Odd.Chains.basisCol, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_comm]
    simp
  rw [← hl, e, Matrix.sum_apply, Finset.sum_eq_single y₁]
  · rw [Matrix.sum_apply, sum_sigma_of_ne s]
    · refine Finset.sum_congr rfl fun h' _ => ?_
      simp [V.linePassage_mk, columnTensor, SymPlGH.Evaluation.Odd.Chains.basisCol]
    · intro c hc
      simp [Carrier.linePassage_ne V (c' := c) (c := ⟨s, h⟩) hc]
  · intro y₂ _ hy
    simp [Matrix.sum_apply, columnTensor, SymPlGH.Evaluation.Odd.Chains.basisCol, Ne.symm hy]
  · simp

/-- The block `h' ← h` of the passage of the code of a sort through the carrier, beside the reference. -/
def passBlockOn (s : σ) (h' h : (F.code s).H) : Matrix (Fin k × Y) (Fin k × Y) ℂ :=
  (1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ passageBlock (V.pass s) h' h

/-- Entries of `M` times a passage block. -/
theorem mul_passBlockOn_apply (s : σ) (h' h : (F.code s).H) {P : Type} (M : Matrix P (Fin k × Y) ℂ) (p : P)
    (x : Fin k) (y : Y) :
    (M * passBlockOn (k := k) V s h' h) p (x, y) = ∑ y₂, M p (x, y₂) * V.pass s (y₂, h') (h, y) := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, passBlockOn, Matrix.kroneckerMap_apply, Matrix.one_apply,
    passageBlock, ite_mul, one_mul, zero_mul, mul_ite, mul_zero]
  rw [Finset.sum_eq_single x (fun b _ hb => by simp [hb]) (by simp)]
  simp

omit [Fintype Y] in
/-- Entries of `(1 ⊗ₖ A) * N`. -/
theorem one_kron_mul_apply [Fintype Y] {P : Type} (A : Matrix (Fin k) (Fin k) ℂ) (N : Matrix (Y × Fin k) P ℂ)
    (y' : Y) (v : Fin k) (q : P) :
    (((1 : Matrix Y Y ℂ) ⊗ₖ A) * N) (y', v) q = ∑ b, A v b * N (y', b) q := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, ite_mul,
    one_mul, zero_mul]
  rw [Finset.sum_eq_single y' (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  simp

/-- **The right multiplication by an image passes a carrier** (Lemma 13.19): `c (R_{γ_j(e_h)} ⊗ 1) =
∑_{h'} (1 ⊗ R_{γ_j(e_{h'})}) c (1 ⊗ P_{h' h})`, `P_{h' h}` the block of the passage of the code. -/
theorem carrierPass_mul_frobRight_image (s : σ) (h : (F.code s).H) (j : C.PlaceQ) :
    R.carrierPass V * (frobRight (C.compMul R.ι) (R.image ⟨s, h⟩ j) ⊗ₖ (1 : Matrix Y Y ℂ)) =
      ∑ h', ((1 : Matrix Y Y ℂ) ⊗ₖ frobRight (C.compMul R.ι) (R.image ⟨s, h'⟩ j)) * R.carrierPass V *
        passBlockOn (k := k) V s h' h := by
  ext ⟨y', v⟩ ⟨x, y⟩
  have hL : (R.carrierPass V * (frobRight (C.compMul R.ι) (R.image ⟨s, h⟩ j) ⊗ₖ (1 : Matrix Y Y ℂ))) (y', v) (x, y) =
      ∑ t, R.carrierPass V (y', v) (t, y) * ∑ u, C.compMul R.ι t (x, u) * R.image ⟨s, h⟩ j u () := by
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, frobRight,
      Matrix.of_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hR : (∑ h', ((1 : Matrix Y Y ℂ) ⊗ₖ frobRight (C.compMul R.ι) (R.image ⟨s, h'⟩ j)) * R.carrierPass V *
      passBlockOn (k := k) V s h' h) (y', v) (x, y) =
      ∑ h', ∑ t, ∑ y₁, (∑ s', C.compMul R.ι v (t, s') * R.image ⟨s, h'⟩ j s' ()) *
        R.carrierPass V (y', t) (x, y₁) * V.pass s (y₁, h') (h, y) := by
    rw [Matrix.sum_apply]
    refine Finset.sum_congr rfl fun h' _ => ?_
    rw [mul_passBlockOn_apply]
    simp_rw [one_kron_mul_apply, frobRight, Matrix.of_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
  rw [hL, hR]
  calc ∑ t, R.carrierPass V (y', v) (t, y) * ∑ u, C.compMul R.ι t (x, u) * R.image ⟨s, h⟩ j u ()
      = ∑ u, R.image ⟨s, h⟩ j u () * ∑ y₁, ∑ s', ∑ t, R.carrierPass V (y₁, s') (u, y) *
          R.carrierPass V (y', t) (x, y₁) * C.compMul R.ι v (t, s') := by
        rw [Finset.sum_congr rfl fun u _ => congrArg (R.image ⟨s, h⟩ j u () * ·)
          (R.carrierPass_mul V y' v x y u).symm]
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun u _ => by ring
    _ = ∑ y₁, ∑ s', ∑ t, (∑ u, R.carrierPass V (y₁, s') (u, y) * R.image ⟨s, h⟩ j u ()) *
          R.carrierPass V (y', t) (x, y₁) * C.compMul R.ι v (t, s') := by
        simp_rw [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y₁ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s' _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun u _ => by ring
    _ = ∑ y₁, ∑ s', ∑ t, ∑ h', V.pass s (y₁, h') (h, y) * R.image ⟨s, h'⟩ j s' () *
          R.carrierPass V (y', t) (x, y₁) * C.compMul R.ι v (t, s') := by
        refine Finset.sum_congr rfl fun y₁ _ => Finset.sum_congr rfl fun s' _ => Finset.sum_congr rfl fun t _ => ?_
        rw [R.carrierPass_image_apply V s h j y y₁ s', Finset.sum_mul, Finset.sum_mul]
    _ = ∑ h', ∑ t, ∑ y₁, ∑ s', V.pass s (y₁, h') (h, y) * R.image ⟨s, h'⟩ j s' () *
          R.carrierPass V (y', t) (x, y₁) * C.compMul R.ι v (t, s') := by
        have e1 : ∀ y₁ : Y, ∑ s' : Fin k, ∑ t : Fin k, ∑ h' : (F.code s).H,
            V.pass s (y₁, h') (h, y) * R.image ⟨s, h'⟩ j s' () * R.carrierPass V (y', t) (x, y₁) *
              C.compMul R.ι v (t, s') =
            ∑ h', ∑ t, ∑ s', V.pass s (y₁, h') (h, y) * R.image ⟨s, h'⟩ j s' () *
              R.carrierPass V (y', t) (x, y₁) * C.compMul R.ι v (t, s') := by
          intro y₁
          rw [Finset.sum_comm]
          refine (Finset.sum_congr rfl fun t _ => Finset.sum_comm).trans ?_
          rw [Finset.sum_comm]
        simp only [e1]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun h' _ => ?_
        rw [Finset.sum_comm]
    _ = _ := by
        refine Finset.sum_congr rfl fun h' _ => Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun y₁ _ => ?_
        rw [Finset.sum_mul, Finset.sum_mul]
        exact Finset.sum_congr rfl fun s' _ => by ring

/-- **The right multiplication by an image, opened through a carrier** (Lemma 13.19):
`R_{γ_j(e_h)} ⊗ 1 = ∑_{h'} cᴴ (1 ⊗ R_{γ_j(e_{h'})}) c (1 ⊗ P_{h' h})`. -/
theorem frobRight_image_kron_one (s : σ) (h : (F.code s).H) (j : C.PlaceQ) :
    frobRight (C.compMul R.ι) (R.image ⟨s, h⟩ j) ⊗ₖ (1 : Matrix Y Y ℂ) =
      ∑ h', (R.carrierPass V)ᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ frobRight (C.compMul R.ι) (R.image ⟨s, h'⟩ j)) *
        R.carrierPass V * passBlockOn (k := k) V s h' h := by
  have e := congrArg ((R.carrierPass V)ᴴ * ·) (R.carrierPass_mul_frobRight_image V s h j)
  simp only [← Matrix.mul_assoc, (R.carrierPass_unitary V).1, Matrix.one_mul, Matrix.mul_sum] at e
  exact e

end FrobCodeFamily.Coords.FrameResolution

end SymPlGH.Evaluation.Odd.Codes
