module

public import SymPlGH.Paper.Section15StepsBundlesPlacePartFree
public import SymPlGH.Paper.Section15StepsBundlesCoarseCrossYBAssembly

/-!
# Section 15.11, Lemma 15.59 at the front place: the passages through the strings

For a bundle `X̲` and the list algebra `𝒩' = 𝒪 ⊗ ℛ` with the place of `𝒪`, the isometry `W : X̲ ⊗ ℛ → 𝒩' ⊗ X̲` onto the
part of the bundle at the place carries the passage `R̲'` of the lift `X^♮` over `𝒩'` through a string `T`, read on
the free modules, to the passage of the bundle `𝒩' ⊗ X̲` through `T`:

  `(1_T ⊗ W) R̲' = Ξ_T (W ⊗ 1_T)`,  `Ξ_T = (c_{𝒩',T} ⊗ 1)(1_{𝒩'} ⊗ R̲_{X,T})`

(proof of Lemma 15.59).

* `bundlePassBlock`, `basePass_left`: over `𝒪`, the passage `R̲_{X,T}` of the bundle is left linear through `c_{𝒪,T}`;
* `bundleListPass`: the passage `Ξ_T` of `𝒩 ⊗ X̲` through a string;
* `frontW_pass_gen`: the passage clause for any map of carriers that is left linear over `𝒪`;
* `bundleListPass_apply`, `framePassage_front_apply`, `frontW_apply'`, `crossYB_inv_apply`: entries;
* `frontPart_pass`: the passage clause for the bundle.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Opened
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section BaseLeft

variable {F : CodeFamily Bool} (hM : MixedLiteral F) {Y : Type} [Fintype Y] [DecidableEq Y]
  {L : Type} [Fintype L] [DecidableEq L]

/-- **The block of the passage of `𝒪` through a wire** from the point `z` to the point `q`. -/
def bundlePassBlock (Q : F.Carrier Y) (q z : F.Tup bundleSort) : Matrix Y Y ℂ :=
  Matrix.of fun y y' => F.framePassage Q bundleSort (y, q) (z, y')

theorem bundlePassBlock_eq (Q : F.Carrier Y) (q z : F.Tup bundleSort) :
    bundlePassBlock Q q z =
      (pointInsR (F := F) bundleSort Y q)ᴴ * F.framePassage Q bundleSort * pointIns (F := F) bundleSort Y z := by
  ext y y'
  simp only [bundlePassBlock, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.conjTranspose_apply,
    pointInsR, pointIns, apply_ite star, star_one, star_zero, ite_and, ite_mul, one_mul, zero_mul, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel,
    Finset.sum_const_zero]

include hM in
theorem adjLeft_bpt_herm (q : F.Tup bundleSort) :
    (adjLeft (Y := Y) F bundleSort (bpt q))ᴴ = adjLeft (Y := Y) F bundleSort (bpt q) := by
  rw [adjLeft, conjTranspose_kronecker, conjTranspose_one, listLeft, bundle_leftMulM_single_herm hM q]

include hM in
theorem adjRight_bpt_herm (Q : F.Carrier Y) (q : F.Tup bundleSort) :
    (adjRight F bundleSort Q (bpt q))ᴴ = adjRight F bundleSort Q (bpt q) := by
  have hd : (listRight F bundleSort (bpt q))ᴴ = listRight F bundleSort (bpt q) := by
    rw [listRight_bundle hM, Matrix.diagonal_conjTranspose]
    congr 1
    funext z
    simp only [Pi.star_apply, bpt, Pi.single_apply]
    split_ifs <;> simp
  rw [adjRight_eq_conj, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_kronecker,
    conjTranspose_one, hd, Matrix.mul_assoc]

include hM in
/-- **Over `𝒪` the passage of the bundle through a string is left linear through the passage of `𝒪`** (proof of
Lemma 15.59): `(1_T ⊗ l(e_q)) R̲ = ∑_z (c_{q z} ⊗ 1) R̲ (l(e_z) ⊗ 1_T)`, `c_{q z}` the block of `c_{𝒪,T}`. -/
theorem basePass_left (Q : F.Carrier Y) {l r : (F.Tup bundleSort → ℂ) → Matrix L L ℂ}
    (hl : IsLeftActionOf bundleSort l) (hr : IsRightActionOf bundleSort r)
    (Rm : Matrix ((F.Tup bundleSort × Y) × L) (L × (F.Tup bundleSort × Y)) ℂ)
    (hs : Rmᴴ * Rm = balanceWith bundleSort r (adjLeft (Y := Y) F bundleSort))
    (ht : Rm * Rmᴴ = balanceWith bundleSort (adjRight F bundleSort Q) l)
    (hleft : ∀ η, Rm * (l η ⊗ₖ (1 : Matrix (F.Tup bundleSort × Y) (F.Tup bundleSort × Y) ℂ)) =
      (adjLeft (Y := Y) F bundleSort η ⊗ₖ (1 : Matrix L L ℂ)) * Rm)
    (q : F.Tup bundleSort) :
    ((1 : Matrix Y Y ℂ) ⊗ₖ l (bpt q)) * ((freeL Q l)ᴴ * Rm * freeR Y r) =
      ∑ z, (bundlePassBlock Q q z ⊗ₖ (1 : Matrix L L ℂ)) * ((freeL Q l)ᴴ * Rm * freeR Y r) *
        (l (bpt z) ⊗ₖ (1 : Matrix Y Y ℂ)) := by
  have hc : (freeL Q l)ᴴ * Rm * freeR Y r = (unitIns (F := F) bundleSort Y ⊗ₖ (1 : Matrix L L ℂ))ᴴ * Rm *
      ((1 : Matrix L L ℂ) ⊗ₖ unitIns (F := F) bundleSort Y) := by
    rw [freeL_eq_freeLA hM, freeR_eq_freeRA hM]
    exact free_corner bundleSort Q hr Rm hs ht
  rw [hc]
  set U := unitIns (F := F) bundleSort Y with hU
  have hRR : Rm * Rmᴴ * Rm = Rm := by
    rw [Matrix.mul_assoc]
    exact mul_gram_of_idem Rm (by rw [hs]; exact balanceWith_idem hr isLeftActionOf_adjLeft)
  have hlq : ∀ g : F.Tup bundleSort, ((1 : Matrix (F.Tup bundleSort × Y) (F.Tup bundleSort × Y) ℂ) ⊗ₖ l (bpt q)) *
      (adjRight F bundleSort Q (bpt g) ⊗ₖ l (bpt g)) =
      if q = g then adjRight F bundleSort Q (bpt q) ⊗ₖ l (bpt q) else 0 := by
    intro g
    rw [← mul_kronecker_mul, Matrix.one_mul, leftAct_single_mul hM hl]
    split_ifs with h
    · rw [h]
    · rw [kronecker_zero]
  have hrq : ∀ g : F.Tup bundleSort, (adjRight F bundleSort Q (bpt q) ⊗ₖ (1 : Matrix L L ℂ)) *
      (adjRight F bundleSort Q (bpt g) ⊗ₖ l (bpt g)) =
      if q = g then adjRight F bundleSort Q (bpt q) ⊗ₖ l (bpt q) else 0 := by
    intro g
    rw [← mul_kronecker_mul, Matrix.one_mul, rightAct_single_mul hM (isRightActionOf_adjRight Q)]
    split_ifs with h
    · rw [h]
    · rw [zero_kronecker]
  have hB : ((1 : Matrix (F.Tup bundleSort × Y) (F.Tup bundleSort × Y) ℂ) ⊗ₖ l (bpt q)) * Rm =
      (adjRight F bundleSort Q (bpt q) ⊗ₖ (1 : Matrix L L ℂ)) * Rm := by
    rw [← hRR, ht, balanceWith_bundle hM, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_sum, Matrix.mul_sum]
    simp only [hlq, hrq]
  have hUr : Uᴴ * adjRight F bundleSort Q (bpt q) = (pointInsR (F := F) bundleSort Y q)ᴴ * F.framePassage Q bundleSort := by
    rw [← adjRight_bpt_herm hM Q q, ← conjTranspose_mul, hU, bpt, adjRight_single_unitIns, conjTranspose_mul,
      conjTranspose_conjTranspose]
  have hUl : ∀ z : F.Tup bundleSort, Uᴴ * adjLeft (Y := Y) F bundleSort (bpt z) = (pointIns (F := F) bundleSort Y z)ᴴ := by
    intro z
    rw [← adjLeft_bpt_herm hM z, ← conjTranspose_mul, hU, bpt, adjLeft_single_unitIns]
  have hsum : ∑ z, bundlePassBlock Q q z * (pointIns (F := F) bundleSort Y z)ᴴ =
      (pointInsR (F := F) bundleSort Y q)ᴴ * F.framePassage Q bundleSort := by
    simp only [bundlePassBlock_eq, Matrix.mul_assoc, ← Matrix.mul_sum]
    rw [sum_pointIns_mul_adj, Matrix.mul_one]
  have lhs : ((1 : Matrix Y Y ℂ) ⊗ₖ l (bpt q)) * ((U ⊗ₖ (1 : Matrix L L ℂ))ᴴ * Rm * ((1 : Matrix L L ℂ) ⊗ₖ U)) =
      (((pointInsR (F := F) bundleSort Y q)ᴴ * F.framePassage Q bundleSort) ⊗ₖ (1 : Matrix L L ℂ)) * Rm *
        ((1 : Matrix L L ℂ) ⊗ₖ U) := by
    rw [conjTranspose_kronecker, conjTranspose_one, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← mul_kronecker_mul,
      Matrix.one_mul, Matrix.mul_one,
      show Uᴴ ⊗ₖ l (bpt q) = (Uᴴ ⊗ₖ (1 : Matrix L L ℂ)) *
        ((1 : Matrix (F.Tup bundleSort × Y) (F.Tup bundleSort × Y) ℂ) ⊗ₖ l (bpt q)) by
        rw [← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul],
      Matrix.mul_assoc _ _ Rm, hB, ← Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.mul_one, hUr]
  have term : ∀ z : F.Tup bundleSort, (bundlePassBlock Q q z ⊗ₖ (1 : Matrix L L ℂ)) *
      ((U ⊗ₖ (1 : Matrix L L ℂ))ᴴ * Rm * ((1 : Matrix L L ℂ) ⊗ₖ U)) * (l (bpt z) ⊗ₖ (1 : Matrix Y Y ℂ)) =
      ((bundlePassBlock Q q z * (pointIns (F := F) bundleSort Y z)ᴴ) ⊗ₖ (1 : Matrix L L ℂ)) * Rm *
        ((1 : Matrix L L ℂ) ⊗ₖ U) := by
    intro z
    have e1 : ((1 : Matrix L L ℂ) ⊗ₖ U) * (l (bpt z) ⊗ₖ (1 : Matrix Y Y ℂ)) =
        (l (bpt z) ⊗ₖ (1 : Matrix (F.Tup bundleSort × Y) (F.Tup bundleSort × Y) ℂ)) * ((1 : Matrix L L ℂ) ⊗ₖ U) := by
      rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one]
    have e2 : (U ⊗ₖ (1 : Matrix L L ℂ))ᴴ * (adjLeft (Y := Y) F bundleSort (bpt z) ⊗ₖ (1 : Matrix L L ℂ)) =
        (pointIns (F := F) bundleSort Y z)ᴴ ⊗ₖ (1 : Matrix L L ℂ) := by
      rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.mul_one, hUl]
    simp only [Matrix.mul_assoc, e1]
    rw [← Matrix.mul_assoc Rm, hleft]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (U ⊗ₖ (1 : Matrix L L ℂ))ᴴ, e2, ← Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.mul_one]
  rw [lhs, Finset.sum_congr rfl fun z _ => term z, ← Matrix.sum_mul, ← Matrix.sum_mul, sum_kron_const, hsum]

end BaseLeft

section Front

variable {F : CodeFamily Bool} (hM : MixedLiteral F) {Y : Type} [Fintype Y] [DecidableEq Y]
  {L : Type} [Fintype L] [DecidableEq L]

/-- **The passage `Ξ_T = (c_{𝒩,T} ⊗ 1)(1_𝒩 ⊗ R̲_{X,T})` of `𝒩 ⊗ X̲` through a string** `T`, for a passage
`R̲ : X̲ ⊗ T → T ⊗ X̲`. -/
def bundleListPass {N : ℕ} (s : Fin N → Bool) (Q : F.Carrier Y) (Rb : Matrix (Y × L) (L × Y) ℂ) :
    Matrix (Y × (F.Tup s × L)) ((F.Tup s × L) × Y) ℂ :=
  (F.framePassage Q s ⊗ₖ (1 : Matrix L L ℂ)).submatrix (Equiv.prodAssoc Y (F.Tup s) L).symm
      (Equiv.prodAssoc (F.Tup s) Y L).symm *
    ((1 : Matrix (F.Tup s) (F.Tup s) ℂ) ⊗ₖ Rb).submatrix id (Equiv.prodAssoc (F.Tup s) L Y)

theorem bundleListPass_apply {N : ℕ} (s : Fin N → Bool) (Q : F.Carrier Y) (Rb : Matrix (Y × L) (L × Y) ℂ)
    (y : Y) (n : F.Tup s) (x : L) (n' : F.Tup s) (x' : L) (y' : Y) :
    bundleListPass s Q Rb (y, (n, x)) ((n', x'), y') =
      ∑ y2, F.framePassage Q s (y, n) (n', y2) * Rb (y2, x) (x', y') := by
  simp only [bundleListPass, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.submatrix_apply, Equiv.prodAssoc_apply,
    Equiv.prodAssoc_symm_apply, id, Matrix.kroneckerMap_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [Finset.sum_eq_single n' (fun b _ hb => by simp [hb]) (by simp)]
  simp only [ite_true]
  exact Finset.sum_congr rfl fun y2 _ => by simp

/-- The cable of `𝒪 ⊗ ℛ` through a wire: `ℛ` first, then `𝒪`. -/
theorem framePassage_front_apply {Pt : ℕ} (t : Fin Pt → Bool) (Q : F.Carrier Y) (y : Y) (q : F.Tup bundleSort)
    (rr : F.Tup t) (z : F.Tup bundleSort) (zt : F.Tup t) (y' : Y) :
    F.framePassage Q (CodeFamily.appendSort t bundleSort) (y, F.tupJoin t bundleSort q rr)
        (F.tupJoin t bundleSort z zt, y') =
      ∑ m, F.framePassage Q bundleSort (y, q) (z, m) * F.framePassage Q t (m, rr) (zt, y') := by
  change cableBlocks (fun i => Q.pass (CodeFamily.appendSort t bundleSort i)) (F.tupJoin t bundleSort q rr)
    (F.tupJoin t bundleSort z zt) y y' = _
  rw [F.cableBlocks_appendSort (fun r => Q.pass r) t bundleSort, Matrix.mul_apply]
  rfl

/-- `W` at a point of `𝒪`, in entries. -/
theorem frontW_apply' {Pt : ℕ} (t : Fin Pt → Bool) (Bm : BimoduleWire (F.frameMul bundleSort) (F.frameUnit bundleSort) L)
    (Pc : F.Carrier L) (q : F.Tup bundleSort) (rr : F.Tup t) (y x : L) (r : F.Tup t) :
    frontW t Bm Pc (F.tupJoin t bundleSort q rr, y) (x, r) =
      ∑ x1, star (F.framePassage Pc t (x1, r) (rr, y)) * Bm.l (bpt q) x1 x := by
  rw [frontW_block]
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

variable {Pt : ℕ} (t : Fin Pt → Bool) (Bm : BimoduleWire (F.frameMul bundleSort) (F.frameUnit bundleSort) L)
  (Pc : F.Carrier L) (Q : F.Carrier Y) (Rb : Matrix (Y × L) (L × Y) ℂ)

/-- **The Yang–Baxter relation of a map of carriers with a list wire, inverted on the cable through `X̲`**:
`(c_{ℛ,T} ⊗ 1)(1_ℛ ⊗ R̲)(τ^* ⊗ 1_T) = (1_T ⊗ τ^*)(R̲ ⊗ 1_ℛ)(1_X ⊗ c_{ℛ,T})`, in entries. -/
theorem crossYB_inv_apply (hYB : CodeFamily.Carrier.Hom (Pc.tensor Q) (Q.tensor Pc) Rb) (y3 : Y) (rr : F.Tup t) (y : L)
    (x1 : L) (r : F.Tup t) (y0 : Y) :
    ∑ zt, ∑ y2, ∑ x', F.framePassage Q t (y3, rr) (zt, y2) * Rb (y2, y) (x', y0) *
        star (F.framePassage Pc t (x1, r) (zt, x')) =
      ∑ x3, ∑ r3, ∑ y4, star (F.framePassage Pc t (x3, r3) (rr, y)) * Rb (y3, x3) (x1, y4) *
        F.framePassage Q t (y4, r3) (r, y0) := by
  have hyb := crossYB_of_hom Rb hYB t
  set A := ((1 : Matrix Y Y ℂ) ⊗ₖ F.framePassage Pc t).submatrix (Equiv.prodAssoc Y L (F.Tup t)) id with hA
  set G := (F.framePassage Pc t ⊗ₖ (1 : Matrix Y Y ℂ)).submatrix (Equiv.prodAssoc L (F.Tup t) Y).symm
    (Equiv.prodAssoc (F.Tup t) L Y).symm with hG
  have hu := CodeFamily.cablePass_unitary (fun i => Pc.pass (t i)) (fun i => Pc.magic (t i))
  have hAA : Aᴴ * A = 1 := by
    rw [hA, conjTranspose_submatrix, submatrix_mul_equiv, conjTranspose_kronecker, conjTranspose_one,
      ← mul_kronecker_mul, Matrix.one_mul, hu.2, one_kronecker_one, Matrix.submatrix_id_id]
  have hGG : G * Gᴴ = 1 := by
    rw [hG, conjTranspose_submatrix, submatrix_mul_equiv, conjTranspose_kronecker, conjTranspose_one,
      ← mul_kronecker_mul, Matrix.one_mul, hu.1, one_kronecker_one, submatrix_one_equiv]
  have inv := congrArg (fun Z => Aᴴ * Z * Gᴴ) hyb
  simp only [Matrix.mul_assoc] at inv
  rw [← Matrix.mul_assoc Aᴴ A, hAA, Matrix.one_mul, hGG, Matrix.mul_one] at inv
  have e := congrFun (congrFun inv (y3, (rr, y))) (x1, (r, y0))
  simp only [hA, hG, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.submatrix_apply, Equiv.prodAssoc_apply,
    Equiv.prodAssoc_symm_apply, id, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    star_mul', apply_ite star, star_one, star_zero, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel,
    Finset.sum_const_zero] at e
  simp only [Finset.mul_sum, mul_assoc] at e ⊢
  exact e

/-- **The passage clause at the place of `𝒪` in `𝒪 ⊗ ℛ`**, for a passage `R̲` of `X̲` through a string that is a map of
carriers and is left linear over `𝒪` through `c_{𝒪,T}`: if `R̲'` is `(R̲ ⊗ 1_ℛ)(1_X ⊗ c_{ℛ,T})`, then
`(1_T ⊗ W) R̲' = Ξ_T (W ⊗ 1_T)`. -/
theorem frontW_pass_gen (hYB : CodeFamily.Carrier.Hom (Pc.tensor Q) (Q.tensor Pc) Rb)
    (hA2 : ∀ q, ((1 : Matrix Y Y ℂ) ⊗ₖ Bm.l (bpt q)) * Rb =
      ∑ z, (bundlePassBlock Q q z ⊗ₖ (1 : Matrix L L ℂ)) * Rb * (Bm.l (bpt z) ⊗ₖ (1 : Matrix Y Y ℂ)))
    (Rp : Matrix (Y × (L × F.Tup t)) ((L × F.Tup t) × Y) ℂ)
    (hRp : Rp.submatrix (Equiv.prodAssoc Y L (F.Tup t)) (Equiv.prodAssoc L (F.Tup t) Y).symm =
      (Rb ⊗ₖ (1 : Matrix (F.Tup t) (F.Tup t) ℂ)) *
        ((1 : Matrix L L ℂ) ⊗ₖ F.framePassage Q t).submatrix (Equiv.prodAssoc L Y (F.Tup t)) id) :
    ((1 : Matrix Y Y ℂ) ⊗ₖ frontW t Bm Pc) * Rp =
      bundleListPass (CodeFamily.appendSort t bundleSort) Q Rb * (frontW t Bm Pc ⊗ₖ (1 : Matrix Y Y ℂ)) := by
  have e2 : ∀ (y : Y) (x' : L) (r' : F.Tup t) (x : L) (r : F.Tup t) (y0 : Y),
      Rp (y, (x', r')) ((x, r), y0) = ∑ y'', Rb (y, x') (x, y'') * F.framePassage Q t (y'', r') (r, y0) := by
    intro y x' r' x r y0
    have e := congrFun (congrFun hRp ((y, x'), r')) (x, (r, y0))
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.submatrix_apply, Equiv.prodAssoc_apply,
      Equiv.prodAssoc_symm_apply, id, Matrix.kroneckerMap_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      Finset.sum_ite_irrel, Finset.sum_const_zero] at e
    exact e
  have e6 : ∀ (q : F.Tup bundleSort) (y3 : Y) (x3 x : L) (y4 : Y),
      ∑ x', Bm.l (bpt q) x3 x' * Rb (y3, x') (x, y4) =
        ∑ z, ∑ x1, (∑ m, F.framePassage Q bundleSort (y3, q) (z, m) * Rb (m, x3) (x1, y4)) * Bm.l (bpt z) x1 x := by
    intro q y3 x3 x y4
    have e := congrFun (congrFun (hA2 q) (y3, x3)) (x, y4)
    simp only [Matrix.mul_apply, Matrix.sum_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
      Matrix.one_apply, bundlePassBlock, Matrix.of_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel,
      Finset.sum_const_zero] at e
    exact e
  have e5 := crossYB_inv_apply t Pc Q Rb hYB
  ext ⟨y, ⟨n, x0⟩⟩ ⟨⟨x, r⟩, y0⟩
  rw [← F.tupJoin_tupSplit t bundleSort n]
  generalize (F.tupSplit t bundleSort n).1 = q
  generalize (F.tupSplit t bundleSort n).2 = rr
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, ite_mul,
    one_mul, zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
  rw [F.sum_tupJoin t bundleSort]
  simp only [bundleListPass_apply, framePassage_front_apply, frontW_apply', e2]
  calc _ = ∑ x3, ∑ r3, ∑ y4, (star (F.framePassage Pc t (x3, r3) (rr, x0)) * F.framePassage Q t (y4, r3) (r, y0)) *
        ∑ x', Bm.l (bpt q) x3 x' * Rb (y, x') (x, y4) := by
        simp only [Finset.sum_mul, Finset.mul_sum]
        conv_lhs => enter [2, a0, 2, a1]; rw [Finset.sum_comm]
        conv_lhs => enter [2, a0]; rw [Finset.sum_comm]
        conv_lhs => rw [Finset.sum_comm]
        conv_lhs => enter [2, a0]; rw [Finset.sum_comm]
        conv_lhs => enter [2, a0, 2, a1]; rw [Finset.sum_comm]
        iterate 4 refine Finset.sum_congr rfl fun _ _ => ?_
        ring
    _ = ∑ x3, ∑ r3, ∑ y4, (star (F.framePassage Pc t (x3, r3) (rr, x0)) * F.framePassage Q t (y4, r3) (r, y0)) *
        ∑ z, ∑ x1, (∑ m, F.framePassage Q bundleSort (y, q) (z, m) * Rb (m, x3) (x1, y4)) * Bm.l (bpt z) x1 x := by
        simp only [e6]
    _ = ∑ z, ∑ m, ∑ x1, (F.framePassage Q bundleSort (y, q) (z, m) * Bm.l (bpt z) x1 x) *
        ∑ x3, ∑ r3, ∑ y4, star (F.framePassage Pc t (x3, r3) (rr, x0)) * Rb (m, x3) (x1, y4) *
          F.framePassage Q t (y4, r3) (r, y0) := by
        simp only [Finset.sum_mul, Finset.mul_sum]
        conv_lhs => enter [2, a0, 2, a1]; rw [Finset.sum_comm]
        conv_lhs => enter [2, a0]; rw [Finset.sum_comm]
        conv_lhs => rw [Finset.sum_comm]
        conv_lhs => enter [2, a0, 2, a1, 2, a2, 2, a3]; rw [Finset.sum_comm]
        conv_lhs => enter [2, a0, 2, a1, 2, a2]; rw [Finset.sum_comm]
        conv_lhs => enter [2, a0, 2, a1]; rw [Finset.sum_comm]
        conv_lhs => enter [2, a0]; rw [Finset.sum_comm]
        conv_lhs => enter [2, a0, 2, a1, 2, a2, 2, a3]; rw [Finset.sum_comm]
        conv_lhs => enter [2, a0, 2, a1, 2, a2]; rw [Finset.sum_comm]
        conv_lhs => enter [2, a0, 2, a1]; rw [Finset.sum_comm]
        iterate 6 refine Finset.sum_congr rfl fun _ _ => ?_
        ring
    _ = ∑ z, ∑ m, ∑ x1, (F.framePassage Q bundleSort (y, q) (z, m) * Bm.l (bpt z) x1 x) *
        ∑ zt, ∑ y2, ∑ x', F.framePassage Q t (m, rr) (zt, y2) * Rb (y2, x0) (x', y0) *
          star (F.framePassage Pc t (x1, r) (zt, x')) := by
        simp only [e5]
    _ = _ := by
        simp only [Finset.sum_mul, Finset.mul_sum]
        conv_lhs => enter [2, a0, 2, a1]; rw [Finset.sum_comm]
        conv_lhs => enter [2, a0]; rw [Finset.sum_comm]
        conv_lhs => enter [2, a0, 2, a1, 2, a2, 2, a3]; rw [Finset.sum_comm]
        conv_lhs => enter [2, a0, 2, a1, 2, a2]; rw [Finset.sum_comm]
        conv_lhs => enter [2, a0, 2, a1]; rw [Finset.sum_comm]
        conv_lhs => enter [2, a0, 2, a1, 2, a2]; rw [Finset.sum_comm]
        conv_lhs => enter [2, a0, 2, a1, 2, a2, 2, a3]; rw [Finset.sum_comm]
        iterate 6 refine Finset.sum_congr rfl fun _ _ => ?_
        ring

end Front

section Bundle

open SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record
  SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine
open scoped ComplexOrder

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
    (d := d) hpc) {Pt : ℕ} (t : Fin (Pt + 1) → Bool)

/-- **Lemma 15.59 at the place of `𝒪` in `𝒪 ⊗ ℛ`, the passages through the strings**: the identification `W` of the
lift `X^♮` over `𝒩' = 𝒪 ⊗ ℛ` with the part of the bundle carries the passage of the lift through a string `T`, read on
the free modules, to the passage `Ξ_T = (c_{𝒩',T} ⊗ 1)(1_{𝒩'} ⊗ R̲_{X,T})` of the bundle:
`(1_T ⊗ W) R̲' = Ξ_T (W ⊗ 1_T)`. -/
theorem frontPart_pass (T : List Bool) :
    ((1 : Matrix (strType q T) (strType q T) ℂ) ⊗ₖ partW M xfer roots conj keep positive d B t) *
        ((freeLA (CodeFamily.appendSort t bundleSort) (strType q T) ((shoreKindCharts M).strCarrier T)
            (frontBim M xfer roots conj keep positive d B t).l)ᴴ * frontPass M xfer roots conj keep positive d B t T *
          freeRA (CodeFamily.appendSort t bundleSort) (strType q T) (frontBim M xfer roots conj keep positive d B t).r) =
      bundleListPass (CodeFamily.appendSort t bundleSort) ((shoreKindCharts M).strCarrier T)
          (show Matrix (strType q T × B.L) (B.L × strType q T) ℂ from bundlePass B.base T) *
        (partW M xfer roots conj keep positive d B t ⊗ₖ (1 : Matrix (strType q T) (strType q T) ℂ)) :=
  frontW_pass_gen t (partBim M xfer roots conj keep positive d B) (partCarrier M xfer roots conj keep positive d B)
    ((shoreKindCharts M).strCarrier T) _ (bundlePass_hom M xfer roots conj keep positive d B T)
    (fun q => basePass_left (shoreFamily_mixedLiteral (M := M)) ((shoreKindCharts M).strCarrier T)
      B.base.Λ.bim.isLeftActionOf B.base.Λ.bim.isRightActionOf (B.base.R T) (B.base.isPass T).1
      (B.base.isPass T).2.1 (B.base.isPass T).2.2.1 q)
    _ (frontLift_pass_free M xfer roots conj keep positive d B t T)

end Bundle

end SymPlGH.Paper.Section15Steps
