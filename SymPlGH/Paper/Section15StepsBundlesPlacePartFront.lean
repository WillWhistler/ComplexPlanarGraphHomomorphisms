module

public import SymPlGH.Paper.Section15StepsBundlesPlacePartBase
public import SymPlGH.Paper.Section15StepsBundlesLongerRealisations
public import SymPlGH.Paper.Section15StepsBundlesPlaces

/-!
# Section 15.11, Lemma 15.59 at the front place: the part of `(𝒪 ⊗ ℛ) ⊗ X̲` at the place of `𝒪` is `X̲ ⊗ ℛ`

For a bimodule `X̲` over `𝒪` (the functions on the pairs of coarse classes) with a carrier `P` of the codes for which
`w : x ↦ ∑_q e_q ⊗ l(e_q) x` is natural, and the list algebra `𝒩' = 𝒪 ⊗ ℛ` with the place of `𝒪`, the map

  `W = Γ^* (w ⊗ 1) : X̲ ⊗ ℛ → 𝒩' ⊗ X̲`,  `Γ` the passage of `ℛ` through `X̲` (`longOut`),

is an isometry onto the part `Θ(𝒩' ⊗ X̲)` where the labels of `X̲` are the entries of the list at the place
(`bundleTheta`), and it carries the two actions of `𝒩'` on `X̲ ⊗ ℛ` of Lemma 15.56 to those on `𝒩' ⊗ X̲`
(proof of Lemma 15.59).

* `bundleMk`, `bundlePoint_single`, `sum_bundleMk`, `bundleTheta_front_eq`: `Θ` as a sum over the points of `𝒪`;
* `listRight_front_apply`, `bundleTheta_front_apply`: its entries;
* `frontTheta`, `baseW_natural_front`: the naturality of `w` read at a point of `𝒪`;
* `frontW`, `frontW_apply`, `frontW_iso`, `frontW_range`, `frontW_left`, `frontW_right`.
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

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Opened
open SymPlGH.Paper.Section15 (tupCarrier)
open SymPlGH.Evaluation.Odd.Structure (leftMulM rightMulM rightActM)
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Points

variable {F : CodeFamily Bool}

/-- The pair of a coarse class of rows and a coarse class of columns, as a point of `𝒪`. -/
def bundleMk (a : F.X false) (b : F.X true) : F.Tup bundleSort
  | ⟨0, _⟩ => a
  | ⟨1, _⟩ => b

theorem bundleMk_eq_iff (a : F.X false) (b : F.X true) (z : F.Tup bundleSort) :
    z = bundleMk a b ↔ z 0 = a ∧ z 1 = b :=
  (bundleTup_eq_iff z (bundleMk a b)).trans Iff.rfl

theorem bundlePoint_single (a : F.X false) (b : F.X true) :
    bundlePoint a b = (Pi.single (bundleMk a b) 1 : F.Tup bundleSort → ℂ) := by
  rw [bundlePoint_eq]
  funext z
  simp only [SymPlGH.Evaluation.Odd.Codes.slotPoint, Pi.single_apply]
  by_cases h0 : z 0 = a
  · by_cases h1 : z 1 = b
    · rw [if_pos h0, if_pos h1, if_pos ((bundleMk_eq_iff a b z).2 ⟨h0, h1⟩), one_mul]
    · rw [if_neg h1, if_neg (fun h => h1 ((bundleMk_eq_iff a b z).1 h).2), mul_zero]
  · rw [if_neg h0, if_neg (fun h => h0 ((bundleMk_eq_iff a b z).1 h).1), zero_mul]

/-- The points of `𝒪` are the pairs. -/
def bundlePairEquiv : F.X false × F.X true ≃ F.Tup bundleSort where
  toFun p := bundleMk p.1 p.2
  invFun z := (z 0, z 1)
  left_inv p := rfl
  right_inv z := (bundleMk_eq_iff (z 0) (z 1) z).2 ⟨rfl, rfl⟩ |>.symm

theorem sum_bundleMk {Mm : Type} [AddCommMonoid Mm] (f : F.Tup bundleSort → Mm) :
    ∑ a : F.X false, ∑ b : F.X true, f (bundleMk a b) = ∑ q, f q := by
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv bundlePairEquiv _ _ fun _ => rfl

end Points

section Theta

variable {F : CodeFamily Bool} (hM : MixedLiteral F) {Pt : ℕ} (t : Fin Pt → Bool) {L : Type} [Fintype L]
  [DecidableEq L] (Bm : BimoduleWire (F.frameMul bundleSort) (F.frameUnit bundleSort) L)

/-- The first number of the place of `𝒪` in `𝒪 ⊗ ℛ` is of the kind of rows. -/
theorem frontSort_zero : CodeFamily.appendSort t bundleSort (longPos (P := Pt) (0 : Fin 2)) = false :=
  appendSort_longPos bundleSort t 0

/-- The second number of the place of `𝒪` in `𝒪 ⊗ ℛ` is of the kind of columns. -/
theorem frontSort_one : CodeFamily.appendSort t bundleSort (longPos (P := Pt) (1 : Fin 2)) = true :=
  appendSort_longPos bundleSort t 1

/-- **`Θ` at the place of `𝒪` in `𝒪 ⊗ ℛ`, as a sum over the points of `𝒪`.** -/
theorem bundleTheta_front_eq :
    bundleTheta (CodeFamily.appendSort t bundleSort) (longPos (P := Pt) (0 : Fin 2)) (longPos (P := Pt) (1 : Fin 2))
        (frontSort_zero t) (frontSort_one t) Bm =
      ∑ q, listRight F (CodeFamily.appendSort t bundleSort) (F.appendedConst t bundleSort (Pi.single q 1)) ⊗ₖ
        Bm.l (Pi.single q 1) := by
  rw [← sum_bundleMk]
  unfold bundleTheta
  refine (Fintype.sum_equiv (Equiv.cast (congrArg F.X (frontSort_zero t))) _ _ fun a => ?_)
  refine (Fintype.sum_equiv (Equiv.cast (congrArg F.X (frontSort_one t))) _ _ fun b => ?_)
  rw [place_longPos F bundleSort t 0 1 (cast (congrArg F.X (frontSort_zero t)) a)
    (cast (congrArg F.X (frontSort_one t)) b) a b (cast_heq _ _).symm (cast_heq _ _).symm, ← bundlePoint_single]
  rfl

include hM in
/-- The right multiplication by a point of `𝒪`, read in `𝒪 ⊗ ℛ`, in entries. -/
theorem listRight_front_apply (q z1 : F.Tup bundleSort) (zt : F.Tup t) (z2 : F.Tup bundleSort) (zt2 : F.Tup t) :
    listRight F (CodeFamily.appendSort t bundleSort) (F.appendedConst t bundleSort (Pi.single q 1))
        (F.tupJoin t bundleSort z1 zt) (F.tupJoin t bundleSort z2 zt2) =
      if z2 = z1 then F.tailCross t bundleSort z1 q zt zt2 else 0 := by
  simp only [listRight, rightMulM, Matrix.of_apply]
  rw [F.sum_tupJoin t bundleSort]
  simp only [CodeFamily.appendedConst, F.tupSplit_tupJoin, F.frameMul_appendSort, Pi.single_apply, mul_ite, mul_one,
    mul_zero]
  rw [Finset.sum_eq_single q (fun b _ hb => by simp [hb]) (by simp)]
  have e : ∀ w A, ∑ x : F.Tup t, F.frameMul bundleSort z1 (z2, w) * F.tailCross t bundleSort w q A zt2 *
      F.frameMul t zt (A, x) = if zt = A then F.frameMul bundleSort z1 (z2, w) * F.tailCross t bundleSort w q A zt2
        else 0 := by
    intro w A
    rw [← Finset.mul_sum, F.frame_mul_unit t zt A]
    simp
  simp only [ite_true]
  calc ∑ x : F.Tup t, ∑ w, ∑ A, F.frameMul bundleSort z1 (z2, w) * F.tailCross t bundleSort w q A zt2 *
        F.frameMul t zt (A, x)
      = ∑ w, ∑ A, ∑ x : F.Tup t, F.frameMul bundleSort z1 (z2, w) * F.tailCross t bundleSort w q A zt2 *
        F.frameMul t zt (A, x) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun w _ => Finset.sum_comm
    _ = ∑ w, F.frameMul bundleSort z1 (z2, w) * F.tailCross t bundleSort w q zt zt2 := by
          simp only [e, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    _ = _ := by
          simp only [frameMul_bundleSort hM]
          rw [Finset.sum_eq_single z1 (fun b _ hb => by simp [hb]) (by simp)]
          by_cases h : z2 = z1 <;> simp [h]

include hM in
/-- **The entries of `Θ` at the place of `𝒪` in `𝒪 ⊗ ℛ`**: the list on `𝒪` is kept, and the label of the bundle is
carried through `ℛ`. -/
theorem bundleTheta_front_apply (z1 : F.Tup bundleSort) (zt : F.Tup t) (y1 : L) (z2 : F.Tup bundleSort)
    (zt2 : F.Tup t) (y2 : L) :
    bundleTheta (CodeFamily.appendSort t bundleSort) (longPos (P := Pt) (0 : Fin 2)) (longPos (P := Pt) (1 : Fin 2))
        (frontSort_zero t) (frontSort_one t) Bm (F.tupJoin t bundleSort z1 zt, y1) (F.tupJoin t bundleSort z2 zt2, y2) =
      if z2 = z1 then ∑ q, F.tailCross t bundleSort z1 q zt zt2 * Bm.l (Pi.single q 1) y1 y2 else 0 := by
  rw [bundleTheta_front_eq, Matrix.sum_apply]
  simp only [Matrix.kroneckerMap_apply, listRight_front_apply hM]
  by_cases h : z2 = z1 <;> simp [h]

theorem sum3_rot_front {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ] (f : α → β → γ → ℂ) :
    ∑ a, ∑ b, ∑ c, f a b c = ∑ c, ∑ a, ∑ b, f a b c :=
  calc ∑ a, ∑ b, ∑ c, f a b c = ∑ a, ∑ c, ∑ b, f a b c := Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ b, f a b c := Finset.sum_comm

/-- **The part at a point `z` of `𝒪`**: `Θ_z = ∑_q C_{z q} ⊗ l(e_q)` on `ℛ ⊗ X̲`, `C_{z q}` the crossing of `ℛ` with the
point. -/
def frontTheta (z : F.Tup bundleSort) : Matrix (F.Tup t × L) (F.Tup t × L) ℂ :=
  Matrix.of fun p p' => ∑ q, F.tailCross t bundleSort z q p.1 p'.1 * Bm.l (Pi.single q 1) p.2 p'.2

include hM in
/-- **The naturality of `w` read at a point of `𝒪`**: `(l(e_z) ⊗ 1) P_{ℛ X̲} = P_{ℛ X̲} Θ_z`. -/
theorem baseW_natural_front (Pc : F.Carrier L)
    (hW : CodeFamily.Carrier.Hom Pc ((tupCarrier F bundleSort).tensor Pc) (baseW Bm.l)) (z : F.Tup bundleSort) :
    (Bm.l (Pi.single z 1) ⊗ₖ (1 : Matrix (F.Tup t) (F.Tup t) ℂ)) * F.framePassage Pc t =
      F.framePassage Pc t * frontTheta t Bm z := by
  have N := framePassage_natural_of_hom hW t
  ext ⟨y, r⟩ ⟨r2, x⟩
  have e := congrFun (congrFun N ((z, y), r)) (r2, x)
  have l1 : ((Bm.l (Pi.single z 1) ⊗ₖ (1 : Matrix (F.Tup t) (F.Tup t) ℂ)) * F.framePassage Pc t) (y, r) (r2, x) =
      ∑ x', Bm.l (Pi.single z 1) y x' * F.framePassage Pc t (x', r) (r2, x) := by
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite,
      mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have l2 : ((baseW Bm.l ⊗ₖ (1 : Matrix (F.Tup t) (F.Tup t) ℂ)) * F.framePassage Pc t) ((z, y), r) (r2, x) =
      ∑ x', Bm.l (Pi.single z 1) y x' * F.framePassage Pc t (x', r) (r2, x) := by
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, baseW_apply,
      mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true]
  have r1 : (F.framePassage ((tupCarrier F bundleSort).tensor Pc) t *
      ((1 : Matrix (F.Tup t) (F.Tup t) ℂ) ⊗ₖ baseW Bm.l)) ((z, y), r) (r2, x) =
      ∑ q, ∑ y'', ∑ H, F.framePassage (tupCarrier F bundleSort) t (z, H) (r2, q) *
        F.framePassage Pc t (y, r) (H, y'') * Bm.l (Pi.single q 1) y'' x := by
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, baseW_apply,
      ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      framePassage_tensor_apply, Finset.sum_mul, mul_ite, mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero]
  have r2' : (F.framePassage Pc t * frontTheta t Bm z) (y, r) (r2, x) =
      ∑ q, ∑ y'', ∑ H, F.framePassage (tupCarrier F bundleSort) t (z, H) (r2, q) *
        F.framePassage Pc t (y, r) (H, y'') * Bm.l (Pi.single q 1) y'' x := by
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, frontTheta, Matrix.of_apply, Finset.mul_sum,
      tailCross_swap_eq_blockPass F t bundleSort]
    rw [sum3_rot_front]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y'' _ => Finset.sum_congr rfl fun H _ => ?_
    ring
  rw [l1, ← l2, e, r1, r2']

end Theta

section FrontW

variable {F : CodeFamily Bool} (hM : MixedLiteral F) {Pt : ℕ} (t : Fin Pt → Bool) {L : Type} [Fintype L]
  [DecidableEq L] (Bm : BimoduleWire (F.frameMul bundleSort) (F.frameUnit bundleSort) L) (Pc : F.Carrier L)

/-- **The part at the place of `𝒪`**: `W = Γ^* (w ⊗ 1) : X̲ ⊗ ℛ → (𝒪 ⊗ ℛ) ⊗ X̲`, `Γ` the passage of `ℛ` through `X̲`. -/
def frontW : Matrix (F.Tup (CodeFamily.appendSort t bundleSort) × L) (L × F.Tup t) ℂ :=
  (longOut F bundleSort t Pc)ᴴ * (baseW Bm.l ⊗ₖ (1 : Matrix (F.Tup t) (F.Tup t) ℂ))

/-- **`W` at a point `z` of `𝒪`** is `P_{ℛ X̲}^* (l(e_z) ⊗ 1)`. -/
theorem frontW_block (z : F.Tup bundleSort) (zt : F.Tup t) (y1 : L) (c : L × F.Tup t) :
    frontW t Bm Pc (F.tupJoin t bundleSort z zt, y1) c =
      ((F.framePassage Pc t)ᴴ * (Bm.l (Pi.single z 1) ⊗ₖ (1 : Matrix (F.Tup t) (F.Tup t) ℂ))) (zt, y1) c := by
  obtain ⟨x, r⟩ := c
  unfold frontW
  rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [Matrix.conjTranspose_apply, longOut_apply, Matrix.kroneckerMap_apply, baseW_apply, Matrix.one_apply,
    star_mul', apply_ite star, star_one, star_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [Finset.sum_eq_single z (fun b _ hb => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => if_neg hb)
    (by simp)]
  simp only [if_pos rfl]
  rfl

include hM in
/-- **`W` is an isometry.** -/
theorem frontW_iso : (frontW t Bm Pc)ᴴ * frontW t Bm Pc = 1 := by
  have hu := longOut_unitary F bundleSort t Pc
  have hb := baseW_iso hM Bm.isLeftActionOf (fun q => bimod_l_point_herm hM Bm q)
  unfold frontW
  rw [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc, ← Matrix.mul_assoc (longOut F bundleSort t Pc),
    hu.1, Matrix.one_mul, conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, hb, Matrix.one_mul,
    one_kronecker_one]

include hM in
/-- **The range of `W` is the part `Θ` at the place of `𝒪`**, when `w` is natural for the codes. -/
theorem frontW_range (hW : CodeFamily.Carrier.Hom Pc ((tupCarrier F bundleSort).tensor Pc) (baseW Bm.l)) :
    frontW t Bm Pc * (frontW t Bm Pc)ᴴ =
      bundleTheta (CodeFamily.appendSort t bundleSort) (longPos (P := Pt) (0 : Fin 2)) (longPos (P := Pt) (1 : Fin 2))
        (frontSort_zero t) (frontSort_one t) Bm := by
  have hu := CodeFamily.cablePass_unitary (fun i => Pc.pass (t i)) (fun i => Pc.magic (t i))
  have hτ : (F.framePassage Pc t)ᴴ * F.framePassage Pc t = 1 := hu.2
  ext ⟨p, y1⟩ ⟨p', y2⟩
  rw [← F.tupJoin_tupSplit t bundleSort p, ← F.tupJoin_tupSplit t bundleSort p']
  generalize (F.tupSplit t bundleSort p).1 = z
  generalize (F.tupSplit t bundleSort p).2 = zt
  generalize (F.tupSplit t bundleSort p').1 = z2
  generalize (F.tupSplit t bundleSort p').2 = zt2
  rw [bundleTheta_front_apply hM, Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply, frontW_block]
  have hblk : ∀ z z2 : F.Tup bundleSort,
      ((F.framePassage Pc t)ᴴ * (Bm.l (Pi.single z 1) ⊗ₖ (1 : Matrix (F.Tup t) (F.Tup t) ℂ))) *
        ((F.framePassage Pc t)ᴴ * (Bm.l (Pi.single z2 1) ⊗ₖ (1 : Matrix (F.Tup t) (F.Tup t) ℂ)))ᴴ =
      if z = z2 then frontTheta t Bm z else 0 := by
    intro z z2
    rw [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_kronecker, conjTranspose_one,
      bimod_l_point_herm hM Bm z2, Matrix.mul_assoc, ← Matrix.mul_assoc (Bm.l (Pi.single z 1) ⊗ₖ _),
      ← mul_kronecker_mul, Matrix.one_mul, bundle_point_mul hM Bm.isLeftActionOf]
    split_ifs with h
    · rw [baseW_natural_front hM t Bm Pc hW z, ← Matrix.mul_assoc, hτ, Matrix.one_mul]
    · rw [zero_kronecker, Matrix.zero_mul, Matrix.mul_zero]
  have e := congrFun (congrFun (hblk z z2) (zt, y1)) (zt2, y2)
  rw [Matrix.mul_apply] at e
  simp only [Matrix.conjTranspose_apply] at e
  rw [e]
  by_cases h : z = z2
  · subst h; simp [frontTheta]
  · simp [h, Ne.symm h]

include hM in
/-- **`W` carries the left action of `𝒪 ⊗ ℛ` on `X̲ ⊗ ℛ`** (Lemma 15.56: `𝒪` acts as on `X̲`, `ℛ` through the passage of
`ℛ` through `X̲`) **to that on `(𝒪 ⊗ ℛ) ⊗ X̲`**. -/
theorem frontW_left (hW : CodeFamily.Carrier.Hom Pc ((tupCarrier F bundleSort).tensor Pc) (baseW Bm.l))
    (lW : (F.Tup (CodeFamily.appendSort t bundleSort) → ℂ) → Matrix (L × F.Tup t) (L × F.Tup t) ℂ)
    (hlW : IsLeftActionOf (F := F) (CodeFamily.appendSort t bundleSort) lW)
    (hApp : ∀ e, lW (F.appendedConst t bundleSort e) = Bm.l e ⊗ₖ (1 : Matrix (F.Tup t) (F.Tup t) ℂ))
    (hTail : ∀ e, lW (tailVec F bundleSort t e) = passLeftAct (F.frameMul t) (F.framePassage Pc t) e)
    (η : F.Tup (CodeFamily.appendSort t bundleSort) → ℂ) :
    frontW t Bm Pc * lW η = adjLeft (Y := L) F (CodeFamily.appendSort t bundleSort) η * frontW t Bm Pc := by
  have N := framePassage_natural_of_hom hW t
  rw [← longPhi_eq_framePassage] at N
  exact realBeside_left F bundleSort t Pc (baseW Bm.l) (F.framePassage Pc t) lW hlW Bm.l hApp hTail
    (baseW_left hM Bm.isLeftActionOf) N η

/-- **`W` carries the right action of `𝒪 ⊗ ℛ` on `X̲ ⊗ ℛ`** (`ℛ` by its product, `𝒪` through the further lists)
**to that on `(𝒪 ⊗ ℛ) ⊗ X̲`**, when `w` carries the right action of `𝒪`. -/
theorem frontW_right (hWr : ∀ e, baseW Bm.l * Bm.r e = adjRight F bundleSort Pc e * baseW Bm.l)
    (rW : (F.Tup (CodeFamily.appendSort t bundleSort) → ℂ) → Matrix (L × F.Tup t) (L × F.Tup t) ℂ)
    (hrW : IsRightActionOf (F := F) (CodeFamily.appendSort t bundleSort) rW)
    (hApp : ∀ e, rW (F.appendedConst t bundleSort e) = passRightAct F bundleSort t Bm.r e)
    (hTail : ∀ e, rW (tailVec F bundleSort t e) = (1 : Matrix L L ℂ) ⊗ₖ listRight F t e)
    (η : F.Tup (CodeFamily.appendSort t bundleSort) → ℂ) :
    frontW t Bm Pc * rW η = adjRight F (CodeFamily.appendSort t bundleSort) Pc η * frontW t Bm Pc :=
  realBeside_right F bundleSort t Pc (baseW Bm.l) rW hrW Bm.r hApp hTail hWr η

end FrontW

end SymPlGH.Paper.Section15Steps
