module

public import SymPlGH.Paper.Section15StepsBundlesTheta
public import SymPlGH.Paper.Section15StepsLiftsPassingRealisable
public import SymPlGH.Paper.Section15StepsStringsAppend

/-!
# Section 15.11, group D10: the free modules over the shortest lists (Lemma 15.57)

Over `𝒪 = 𝒞_L ⊗ 𝒞_R`, the list algebra with one number of each kind, the product is that of the functions on the pairs
of coarse classes (`frameMul_bundleSort`). The module `𝒪 ⊗ T` of a string `T` of legs is free over `𝒪` on either side, so
for a bimodule `X^♮` over `𝒪`

  `X^♮ ⊗_𝒪 (𝒪 ⊗ T) = X̲ ⊗ T`,  `(𝒪 ⊗ T) ⊗_𝒪 X^♮ = T ⊗ X̲`

(proof of Lemma 15.57). In coordinates:

* `bundleProd_single`, `bundleUnit_eq`, `coUnit_bundle`, `balanceWith_bundle`: the points `e_g` of `𝒪` are orthogonal
  idempotents with the sum `𝟙`, and `m^*(1) = ∑_g e_g ⊗ e_g`.
* `freeR r T`: the isometry `X̲ ⊗ T → X^♮ ⊗ (𝒪 ⊗ T)`, `x ⊗ t ↦ ∑_g r(e_g) x ⊗ e_g ⊗ t`, onto the product over `𝒪`
  (`freeR_iso`, `freeR_range`).
* `freeL P l`: the isometry `T ⊗ X̲ → (𝒪 ⊗ T) ⊗ X^♮`, `t ⊗ x ↦ ∑_g c^{-1}(t ⊗ e_g) ⊗ l(e_g) x`, `c` the passage of the
  list wire through `T`, onto the product over `𝒪` (`freeL_iso`, `freeL_range`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Free

variable {F : CodeFamily Bool} (hM : MixedLiteral F)

local notation "G" => F.Tup bundleSort

/-- The point `e_g` of `𝒪`. -/
abbrev bpt (g : G) : G → ℂ := Pi.single g 1

include hM in
/-- **The points of `𝒪` are orthogonal idempotents.** -/
theorem bundleProd_single (g h : G) :
    F.frameProd bundleSort (bpt g) (bpt h) = if g = h then bpt g else 0 := by
  rw [frameProd_single]
  funext z
  simp only [frameMul_bundleSort hM]
  by_cases hg : g = h
  · subst hg
    by_cases hz : g = z
    · subst hz; simp
    · simp [hz, Pi.single_apply, Ne.symm hz]
  · rw [if_neg hg]
    by_cases hz : g = z
    · subst hz; simp [Ne.symm hg]
    · simp [hz]

/-- **The unit of `𝒪` is the sum of the points.** -/
theorem bundleUnit_eq : F.frameUnit bundleSort = ∑ g : G, bpt g := by
  funext z
  simp [CodeFamily.frameUnit, Finset.sum_apply, Pi.single_apply]

include hM in
/-- **`m^*(1) = ∑_g e_g ⊗ e_g`** in `𝒪`. -/
theorem coUnit_bundle (p : G × G) :
    coUnit (F.frameMul bundleSort) (F.frameUnit bundleSort) p = if p.1 = p.2 then 1 else 0 := by
  rw [coUnit_apply]
  simp only [frameMul_bundleSort hM]
  by_cases h : p.1 = p.2
  · rw [if_pos h, Finset.sum_eq_single p.1 (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
    simp [h]
  · rw [if_neg h]
    refine Finset.sum_eq_zero fun z _ => ?_
    by_cases h1 : p.1 = z
    · have : ¬ p.2 = z := fun h2 => h (h1.trans h2.symm)
      simp [this]
    · simp [h1]

variable {X X' : Type} [Fintype X] [DecidableEq X] [Fintype X'] [DecidableEq X']

include hM in
/-- **The product over `𝒪`** is `∑_g r(e_g) ⊗ l(e_g)`. -/
theorem balanceWith_bundle (rX : (G → ℂ) → Matrix X X ℂ) (lX : (G → ℂ) → Matrix X' X' ℂ) :
    balanceWith bundleSort rX lX = ∑ g : G, rX (bpt g) ⊗ₖ lX (bpt g) := by
  unfold balanceWith
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Finset.sum_eq_single g (fun b _ hb => by rw [coUnit_bundle hM, if_neg (Ne.symm hb), zero_smul])
    (by simp), coUnit_bundle hM, if_pos rfl, one_smul]

include hM in
theorem leftAct_single_mul {lX : (G → ℂ) → Matrix X X ℂ} (hl : IsLeftActionOf bundleSort lX) (g h : G) :
    lX (bpt g) * lX (bpt h) = if g = h then lX (bpt g) else 0 := by
  rw [← hl.mul, bundleProd_single hM]
  split_ifs
  · rfl
  · have h0 := hl.expand 0
    simpa using h0

include hM in
theorem rightAct_single_mul {rX : (G → ℂ) → Matrix X X ℂ} (hr : IsRightActionOf bundleSort rX) (g h : G) :
    rX (bpt g) * rX (bpt h) = if g = h then rX (bpt g) else 0 := by
  rw [← hr.mul, bundleProd_single hM]
  by_cases e : h = g
  · subst e; simp
  · rw [if_neg e, if_neg (Ne.symm e)]
    have h0 := hr.expand 0
    simpa using h0

theorem leftAct_sum {lX : (G → ℂ) → Matrix X X ℂ} (hl : IsLeftActionOf bundleSort lX) :
    ∑ g : G, lX (bpt g) = 1 := by
  rw [← hl.unit, hl.expand (F.frameUnit bundleSort)]
  simp [CodeFamily.frameUnit]

theorem rightAct_sum {rX : (G → ℂ) → Matrix X X ℂ} (hr : IsRightActionOf bundleSort rX) :
    ∑ g : G, rX (bpt g) = 1 := by
  rw [← hr.unit, hr.expand (F.frameUnit bundleSort)]
  simp [CodeFamily.frameUnit]

include hM in
/-- In `𝒪` the right multiplication is diagonal. -/
theorem listRight_bundle (η : G → ℂ) : listRight F bundleSort η = Matrix.diagonal η := by
  ext k' k
  simp only [listRight, rightMulM, Matrix.of_apply, frameMul_bundleSort hM, Matrix.diagonal_apply]
  rw [Finset.sum_eq_single k']
  · by_cases h : k = k'
    · subst h; simp
    · simp [h, Ne.symm h]
  · intro b _ hb; simp [hb]
  · simp

/-! ### The insertions at a point -/

variable (Y : Type) [Fintype Y] [DecidableEq Y]

/-- `y ↦ e_g ⊗ y`. -/
def insH (g : G) : Matrix (G × Y) Y ℂ := Matrix.of fun p y => if p.1 = g ∧ p.2 = y then 1 else 0

/-- `y ↦ y ⊗ e_g`. -/
def insHR (g : G) : Matrix (Y × G) Y ℂ := Matrix.of fun p y => if p.1 = y ∧ p.2 = g then 1 else 0

variable {Y}

theorem insH_gram (g h : G) : (insH Y g)ᴴ * insH Y h = if g = h then 1 else 0 := by
  ext y y'
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [insH, Matrix.conjTranspose_apply, Matrix.of_apply]
  by_cases e : g = h
  · subst e
    rw [if_pos rfl, Matrix.one_apply]
    rw [Finset.sum_eq_single g (fun b _ hb => by simp [hb]) (by simp)]
    rw [Finset.sum_eq_single y (fun b _ hb => by simp [hb]) (by simp)]
    by_cases hy : y = y' <;> simp [hy]
  · rw [if_neg e, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
    by_cases ha : a = g
    · subst ha; simp [e]
    · simp [ha]

theorem insHR_gram (g h : G) : (insHR Y g)ᴴ * insHR Y h = if g = h then 1 else 0 := by
  ext y y'
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [insHR, Matrix.conjTranspose_apply, Matrix.of_apply]
  by_cases e : g = h
  · subst e
    rw [if_pos rfl, Matrix.one_apply]
    rw [Finset.sum_eq_single y (fun b _ hb => by simp [hb]) (by simp)]
    rw [Finset.sum_eq_single g (fun b _ hb => by simp [hb]) (by simp)]
    by_cases hy : y = y' <;> simp [hy]
  · rw [if_neg e, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
    by_cases hb : b = g
    · subst hb; simp [e]
    · simp [hb]

include hM in
theorem insH_proj (g : G) : insH Y g * (insH Y g)ᴴ = adjLeft (Y := Y) F bundleSort (bpt g) := by
  rw [adjLeft, listLeft, leftMulM_bundleSort hM]
  ext ⟨a, y⟩ ⟨b, y'⟩
  rw [Matrix.mul_apply]
  simp only [insH, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.kroneckerMap_apply,
    Matrix.diagonal_apply, Matrix.one_apply, Pi.single_apply]
  rw [Finset.sum_eq_single y (fun z _ hz => by simp [Ne.symm hz]) (by simp)]
  by_cases ha : a = g <;> by_cases hb : b = g <;> by_cases hy : y = y' <;> simp_all <;> first | exact fun h => hy h.symm | exact fun h => hb h.symm | skip

include hM in
theorem insHR_proj (g : G) :
    insHR Y g * (insHR Y g)ᴴ = (1 : Matrix Y Y ℂ) ⊗ₖ listRight F bundleSort (bpt g) := by
  rw [listRight_bundle hM]
  ext ⟨y, a⟩ ⟨y', b⟩
  rw [Matrix.mul_apply]
  simp only [insHR, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.kroneckerMap_apply,
    Matrix.diagonal_apply, Matrix.one_apply, Pi.single_apply]
  rw [Finset.sum_eq_single y (fun z _ hz => by simp [Ne.symm hz]) (by simp)]
  by_cases ha : a = g <;> by_cases hb : b = g <;> by_cases hy : y = y' <;> simp_all <;> first | exact fun h => hy h.symm | exact fun h => hb h.symm | skip

/-! ### The free modules -/

variable {L : Type} [Fintype L] [DecidableEq L]

variable (Y) in
/-- **`X̲ ⊗ T → X^♮ ⊗ (𝒪 ⊗ T)`**, `x ⊗ t ↦ ∑_g r(e_g) x ⊗ e_g ⊗ t`: the identification of `X̲ ⊗ T` with the product
`X^♮ ⊗_𝒪 (𝒪 ⊗ T)` (proof of Lemma 15.57). -/
def freeR (r : (G → ℂ) → Matrix L L ℂ) : Matrix (L × (G × Y)) (L × Y) ℂ :=
  ∑ g : G, r (bpt g) ⊗ₖ insH Y g

/-- **`T ⊗ X̲ → (𝒪 ⊗ T) ⊗ X^♮`**, `t ⊗ x ↦ ∑_g c^{-1}(t ⊗ e_g) ⊗ l(e_g) x`, `c` the passage of the list wire through
`T`: the identification of `T ⊗ X̲` with the product `(𝒪 ⊗ T) ⊗_𝒪 X^♮` (proof of Lemma 15.57). -/
def freeL (P : F.Carrier Y) (l : (G → ℂ) → Matrix L L ℂ) : Matrix ((G × Y) × L) (Y × L) ℂ :=
  ∑ g : G, ((F.framePassage P bundleSort)ᴴ * insHR Y g) ⊗ₖ l (bpt g)

theorem sum_kron_const {ι A B C D : Type} [Fintype ι] (U : ι → Matrix A B ℂ) (V : Matrix C D ℂ) :
    ∑ i, U i ⊗ₖ V = (∑ i, U i) ⊗ₖ V := by
  ext p q
  simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.sum_mul]

theorem const_kron_sum {ι A B C D : Type} [Fintype ι] (U : Matrix A B ℂ) (V : ι → Matrix C D ℂ) :
    ∑ i, U ⊗ₖ V i = U ⊗ₖ ∑ i, V i := by
  ext p q
  simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.mul_sum]

theorem sum_kron_adj_mul_sum_kron {ι A B C D E H : Type} [Fintype ι] [Fintype A] [Fintype C]
    (U : ι → Matrix A B ℂ) (V : ι → Matrix C D ℂ) (U' : ι → Matrix A E ℂ) (V' : ι → Matrix C H ℂ) :
    (∑ i, U i ⊗ₖ V i)ᴴ * (∑ j, U' j ⊗ₖ V' j) = ∑ i, ∑ j, ((U i)ᴴ * U' j) ⊗ₖ ((V i)ᴴ * V' j) := by
  rw [Matrix.conjTranspose_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [conjTranspose_kronecker, ← mul_kronecker_mul]

theorem sum_kron_mul_sum_kron_adj {ι A B C D E H : Type} [Fintype ι] [Fintype B] [Fintype D]
    (U : ι → Matrix A B ℂ) (V : ι → Matrix C D ℂ) (U' : ι → Matrix E B ℂ) (V' : ι → Matrix H D ℂ) :
    (∑ i, U i ⊗ₖ V i) * (∑ j, U' j ⊗ₖ V' j)ᴴ = ∑ i, ∑ j, (U i * (U' j)ᴴ) ⊗ₖ (V i * (V' j)ᴴ) := by
  rw [Matrix.conjTranspose_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [conjTranspose_kronecker, ← mul_kronecker_mul]

variable {r : (F.Tup bundleSort → ℂ) → Matrix L L ℂ} {l : (F.Tup bundleSort → ℂ) → Matrix L L ℂ}

include hM in
/-- **`X̲ ⊗ T → X^♮ ⊗ (𝒪 ⊗ T)` is an isometry.** -/
theorem freeR_iso (hr : IsRightActionOf bundleSort r) (rh : ∀ g, (r (bpt g))ᴴ = r (bpt g)) :
    (freeR Y r)ᴴ * freeR Y r = 1 := by
  rw [freeR, sum_kron_adj_mul_sum_kron]
  rw [show (∑ i : G, ∑ j : G, ((r (bpt i))ᴴ * r (bpt j)) ⊗ₖ ((insH Y i)ᴴ * insH Y j)) =
      ∑ i : G, r (bpt i) ⊗ₖ (1 : Matrix Y Y ℂ) from Finset.sum_congr rfl fun i _ => by
    rw [Finset.sum_eq_single i (fun j _ hj => by rw [insH_gram, if_neg (Ne.symm hj), kronecker_zero])
      (by simp), rh, rightAct_single_mul hM hr, if_pos rfl, insH_gram, if_pos rfl]]
  rw [sum_kron_const, rightAct_sum hr, one_kronecker_one]

include hM in
/-- **The range of `X̲ ⊗ T → X^♮ ⊗ (𝒪 ⊗ T)` is the product over `𝒪`.** -/
theorem freeR_range (hr : IsRightActionOf bundleSort r) (rh : ∀ g, (r (bpt g))ᴴ = r (bpt g)) :
    freeR Y r * (freeR Y r)ᴴ = balanceWith bundleSort r (adjLeft (Y := Y) F bundleSort) := by
  rw [freeR, sum_kron_mul_sum_kron_adj, balanceWith_bundle hM]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i (fun j _ hj => by
      rw [rh, rightAct_single_mul hM hr, if_neg (Ne.symm hj), zero_kronecker]) (by simp),
    rh, rightAct_single_mul hM hr, if_pos rfl, insH_proj hM]

theorem framePassage_mul_adj (P : F.Carrier Y) :
    F.framePassage P bundleSort * (F.framePassage P bundleSort)ᴴ = 1 :=
  (CodeFamily.cablePass_unitary (fun i => P.pass (bundleSort i)) fun i => P.magic _).1

theorem framePassage_adj_mul (P : F.Carrier Y) :
    (F.framePassage P bundleSort)ᴴ * F.framePassage P bundleSort = 1 :=
  (CodeFamily.cablePass_unitary (fun i => P.pass (bundleSort i)) fun i => P.magic _).2

include hM in
/-- **`T ⊗ X̲ → (𝒪 ⊗ T) ⊗ X^♮` is an isometry.** -/
theorem freeL_iso (P : F.Carrier Y) (hl : IsLeftActionOf bundleSort l) (lh : ∀ g, (l (bpt g))ᴴ = l (bpt g)) :
    (freeL P l)ᴴ * freeL P l = 1 := by
  rw [freeL, sum_kron_adj_mul_sum_kron]
  rw [show (∑ i : G, ∑ j : G, (((F.framePassage P bundleSort)ᴴ * insHR Y i)ᴴ *
        ((F.framePassage P bundleSort)ᴴ * insHR Y j)) ⊗ₖ ((l (bpt i))ᴴ * l (bpt j))) =
      ∑ i : G, (1 : Matrix Y Y ℂ) ⊗ₖ l (bpt i) from Finset.sum_congr rfl fun i _ => by
    rw [Finset.sum_eq_single i (fun j _ hj => by
        rw [lh, leftAct_single_mul hM hl, if_neg (Ne.symm hj), kronecker_zero]) (by simp),
      lh, leftAct_single_mul hM hl, if_pos rfl, conjTranspose_mul, conjTranspose_conjTranspose,
      Matrix.mul_assoc, ← Matrix.mul_assoc (F.framePassage P bundleSort), framePassage_mul_adj, Matrix.one_mul,
      insHR_gram, if_pos rfl]]
  rw [const_kron_sum, leftAct_sum hl, one_kronecker_one]

include hM in
/-- **The range of `T ⊗ X̲ → (𝒪 ⊗ T) ⊗ X^♮` is the product over `𝒪`.** -/
theorem freeL_range (P : F.Carrier Y) (hl : IsLeftActionOf bundleSort l) (lh : ∀ g, (l (bpt g))ᴴ = l (bpt g)) :
    freeL P l * (freeL P l)ᴴ = balanceWith bundleSort (adjRight F bundleSort P) l := by
  rw [freeL, sum_kron_mul_sum_kron_adj, balanceWith_bundle hM]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i (fun j _ hj => by
      rw [lh, leftAct_single_mul hM hl, if_neg (Ne.symm hj), kronecker_zero]) (by simp),
    lh, leftAct_single_mul hM hl, if_pos rfl, adjRight_eq_conj, conjTranspose_mul, conjTranspose_conjTranspose,
    Matrix.mul_assoc, ← Matrix.mul_assoc (insHR Y i), insHR_proj hM, Matrix.mul_assoc]

end Free

end SymPlGH.Paper.Section15Steps
