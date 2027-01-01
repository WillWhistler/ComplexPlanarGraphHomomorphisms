module

public import SymPlGH.Paper.Section15StepsListFullRows
public import SymPlGH.Paper.Section15StepsListFullPlaces
public import SymPlGH.Evaluation.Odd.Structure.OpenedOneLeg
public import SymPlGH.Evaluation.Odd.Structure.OuterPositionFull

@[expose] public section

attribute [local simp] Function.swap

/-!
# (15.oneleg) for lists

On `M_L = A ⊗ 𝒩` (Lemma 15.15 for lists, `rowListMul`), with `𝒩` a list algebra and `A` a wire of
functions, for a right number `𝔯` and `y = 𝟙 ⊗ p^R_𝔯` with `p^R_𝔯 = γ_𝔯(e_{csup})`,

  `m (R_y ⊗ 1) m^* = n_R^{-1} · 1`.                                             (15.oneleg)

The computation is that of the step *One leg*: `R_y = 1 ⊗ R_p` by (15.fourmult), `R_p = L_p` since
`p` is central, the passage carries `L_p` to `∑_J P_J ⊗ L_{γ_𝔯(e_J)}` with the blocks `P_J` of the
passage of the code of `𝔯` through `A` into `csup`, whose diagonal entries are all `1 / n_R`; the
copying product reads the diagonal, and `m_𝒩 m_𝒩^* = 1`, `∑_J γ_𝔯(e_J) = 1_𝒩`.

* `balance_copy_apply`, `balance_conj`, `copyOpened_oneLeg`: the computation for any passage `P` and
  any coisometric product `μ`.
* `oneLeg_lists`: **(15.oneleg) for lists**, for a point `x` at a number carried by the point flips
  whose blocks into `x` have the diagonal `h⁻¹`.
* `oneLeg_rows`: (15.oneleg) at the matrices of the shores, `M_L = L_0 ⊗ 𝒩`, `y = 𝟙 ⊗ γ_𝔯(e_{csup})`,
  with `n_R` the number of coarse classes of columns; `oneLeg_columns`: the mirror image,
  `M_R = R_0 ⊗ 𝒩`, `y = 𝟙 ⊗ γ_𝔩(e_{rsup})`, with `n_L` the number of coarse classes of rows.
* `ranks_rows`, `ranks_columns`: with (S3), `Tr(L_f L_y) = n_R^{-1} Tr(L_f)` (resp. `n_L^{-1}`) for every
  central `f`: the place idempotent has the trace `n_β / n_R` in every simple summand.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Codes
open scoped Matrix Kronecker

section Core

variable {R G : Type} [Fintype R] [DecidableEq R] [Fintype G] [DecidableEq G]

omit [Fintype G] in
/-- The balance of the copying product, in entries: `a = i` at the first factor. -/
theorem balance_copy_apply (P : Matrix (R × G) (G × R) ℂ) (p : (R × G) × G) (q : (R × G) × (R × G)) :
    openedBalance (coordinateCopy (C := R))ᴴ P p q =
      (if p.2 = q.2.2 then 1 else 0) * ((if q.1.1 = p.1.1 then 1 else 0) * P (p.1.1, p.1.2) (q.1.2, q.2.1)) := by
  obtain ⟨⟨i, y'⟩, y1⟩ := p
  obtain ⟨⟨a, y⟩, ⟨b, y2⟩⟩ := q
  simp only [openedBalance, Matrix.of_apply, Matrix.conjTranspose_apply, coordinateCopy, Prod.mk.injEq]
  congr 1
  rw [Finset.sum_eq_single i]
  · by_cases h : a = i
    · subst h; simp
    · simp [h]
  · intro s _ hs; simp [hs]
  · simp

/-- The balance of the copying product conjugates `(1 ⊗ R_z) ⊗ 1` to `h⁻¹` when the diagonal blocks
of `P (R_z ⊗ 1) P^*` are `h⁻¹`. -/
theorem balance_conj (P : Matrix (R × G) (G × R) ℂ) (Rz : Matrix G G ℂ) (h : ℂ)
    (hT : ∀ i y' y'_, (P * (Rz ⊗ₖ (1 : Matrix R R ℂ)) * Pᴴ) (i, y') (i, y'_) = if y' = y'_ then h⁻¹ else 0) :
    openedBalance (coordinateCopy (C := R))ᴴ P * (((1 : Matrix R R ℂ) ⊗ₖ Rz) ⊗ₖ (1 : Matrix (R × G) (R × G) ℂ)) *
      (openedBalance (coordinateCopy (C := R))ᴴ P)ᴴ = h⁻¹ • 1 := by
  ext ⟨⟨i, y'⟩, y1⟩ ⟨⟨i', y'_⟩, y1'⟩
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, balance_copy_apply, Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul, Prod.mk.injEq]
  have hT' : ∀ i y' y'_, ∑ y_, ∑ b, ∑ y, P (i, y') (y, b) * Rz y y_ * star (P (i, y'_) (y_, b)) =
      if y' = y'_ then h⁻¹ else 0 := by
    intro i y' y'_
    have e := hT i y' y'_
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
      Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.sum_ite_eq,
      Finset.mem_univ, ite_true, Finset.sum_mul] at e
    exact e
  simp only [star_mul', apply_ite star, star_one, star_zero, ite_mul, mul_ite, one_mul, mul_one, zero_mul,
    mul_zero, ite_and, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel,
    Finset.sum_const_zero, Finset.sum_mul]
  by_cases hi : i' = i
  · subst hi
    rw [hT']
    by_cases h1 : y1 = y1' <;> by_cases h2 : y' = y'_ <;> simp [h1, h2]
  · simp [hi, Ne.symm hi]

/-- **The one-leg computation for the copying product**: if the diagonal blocks of `P (R_z ⊗ 1) P^*`
are `h⁻¹` and `μ μ^* = 1`, then `m ((1 ⊗ R_z) ⊗ 1) m^* = h⁻¹` for `m = (μ_A ⊗ μ)(1 ⊗ P ⊗ 1)`. -/
theorem copyOpened_oneLeg (P : Matrix (R × G) (G × R) ℂ) (μ : Matrix G (G × G) ℂ) (Rz : Matrix G G ℂ) (h : ℂ)
    (special : μ * μᴴ = 1)
    (hT : ∀ i y' y'_, (P * (Rz ⊗ₖ (1 : Matrix R R ℂ)) * Pᴴ) (i, y') (i, y'_) = if y' = y'_ then h⁻¹ else 0) :
    openedMul (coordinateCopy (C := R))ᴴ P μ * (((1 : Matrix R R ℂ) ⊗ₖ Rz) ⊗ₖ (1 : Matrix (R × G) (R × G) ℂ)) *
      (openedMul (coordinateCopy (C := R))ᴴ P μ)ᴴ = h⁻¹ • 1 := by
  have hLP : openedLetterProduct (G := R) μ * (openedLetterProduct (G := R) μ)ᴴ = 1 := by
    have e := openedLetterProduct_conj (G := R) μ (1 : Matrix R R ℂ) (1 : Matrix G G ℂ)
    rw [Matrix.one_kronecker_one, Matrix.one_kronecker_one, Matrix.mul_one, Matrix.one_kronecker_one,
      Matrix.mul_one, special, Matrix.one_kronecker_one] at e
    exact e
  rw [openedMul_eq_balance, Matrix.conjTranspose_mul]
  calc openedLetterProduct (G := R) μ * openedBalance (coordinateCopy (C := R))ᴴ P *
        (((1 : Matrix R R ℂ) ⊗ₖ Rz) ⊗ₖ (1 : Matrix (R × G) (R × G) ℂ)) *
        ((openedBalance (coordinateCopy (C := R))ᴴ P)ᴴ * (openedLetterProduct (G := R) μ)ᴴ)
      = openedLetterProduct (G := R) μ * (openedBalance (coordinateCopy (C := R))ᴴ P *
          (((1 : Matrix R R ℂ) ⊗ₖ Rz) ⊗ₖ (1 : Matrix (R × G) (R × G) ℂ)) *
          (openedBalance (coordinateCopy (C := R))ᴴ P)ᴴ) * (openedLetterProduct (G := R) μ)ᴴ := by
        simp only [Matrix.mul_assoc]
    _ = h⁻¹ • 1 := by
        rw [balance_conj P Rz h hT, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hLP]

end Core

/-! ### (15.oneleg) for lists -/

section Lists

variable (F : CodeFamily Bool) {R : Type} [Fintype R] [DecidableEq R] (A : F.Carrier R)
  (magic : ∀ t, CarrierMagic (A.pass t)) (rowU : ∀ t, CarrierRowUnit (A.pass t))

include rowU in
/-- **(15.oneleg) for lists**: on `M_L = A ⊗ 𝒩`, for a point `x` at the number `𝔯` carried by the
point flips, whose blocks `P_J` of the passage of the code of `𝔯` through `A` into `x` have every
diagonal entry `h⁻¹`, the element `y = 𝟙 ⊗ γ_𝔯(e_x)` satisfies `m (R_y ⊗ 1) m^* = h⁻¹ · 1`. -/
theorem oneLeg_lists {n : ℕ} (sort : Fin (n + 2) → Bool) (r : Fin (n + 2)) (x : F.X (sort r))
    (flips : F.PointFlips (sort r) x) (h : ℂ)
    (hd : ∀ (a' : F.X (sort r)) (i : R), passageBlock (A.pass (sort r)) a' x i i = h⁻¹) :
    rowListMul (F.framePassage A sort) (F.frameMul sort) *
        (frobeniusRightAction (rowListMul (F.framePassage A sort) (F.frameMul sort))
          (columnTensor (onesCol R) (listCol F (placeOne F sort r x))) ⊗ₖ (1 : Matrix (R × F.Tup sort) (R × F.Tup sort) ℂ)) *
        (rowListMul (F.framePassage A sort) (F.frameMul sort))ᴴ = h⁻¹ • 1 := by
  have u := listPass_unitary F A sort
  have laws := list_specialDaggerFrobenius F sort
  have hR : frobeniusRightAction (rowListMul (F.framePassage A sort) (F.frameMul sort))
      (columnTensor (onesCol R) (listCol F (placeOne F sort r x))) =
      (1 : Matrix R R ℂ) ⊗ₖ frobeniusLeftAction (F.frameMul sort) (listCol F (placeOne F sort r x)) := by
    rw [frobeniusRightAction, rowList_rightMul_list _ _ u.2 (listPass_carrierRowUnit F A rowU sort),
      ← frobeniusRightAction, ← listRight_eq, ← listLeft_eq, placeOne_central F sort r x flips]
  rw [hR]
  refine copyOpened_oneLeg _ _ _ h laws.special fun i y' y'_ => ?_
  have passMul := Evaluation.Odd.Codes.FrameChain.framePassage_productLaw F sort A
  have hpass := pass_leftAction (m := F.frameMul sort) passMul (framePassage_slotPoint_col F A sort r x)
  have e : F.framePassage A sort * (frobeniusLeftAction (F.frameMul sort) (listCol F (placeOne F sort r x)) ⊗ₖ
      (1 : Matrix R R ℂ)) * (F.framePassage A sort)ᴴ =
      ∑ b, passageBlock (A.pass (sort r)) b x ⊗ₖ frobeniusLeftAction (F.frameMul sort) (listCol F (listGamma F sort r b)) := by
    rw [hpass, Matrix.mul_assoc, u.2, Matrix.mul_one]
  rw [e]
  have hsum : ∑ b, frobeniusLeftAction (F.frameMul sort) (listCol F (listGamma F sort r b)) = 1 := by
    rw [← frobeniusLeftAction_sum (F.frameMul sort) Finset.univ, sum_listCol_slotPoint]
    exact laws.leftUnit
  have := congrFun (congrFun hsum y') y'_
  simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, hd, Matrix.one_apply] at this ⊢
  rw [← Finset.mul_sum, this]
  split_ifs <;> simp

end Lists

/-! ### At the matrices of the shores -/

section Shores

open SymPlGH.TwoSorted SymPlGH.Evaluation.Odd

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}

/-- **(15.oneleg) for lists at the matrices of the shores**: on `M_L = L_0 ⊗ 𝒩` (the functions on the
rows `M.AL` with the list algebra of a list of at least two numbers), for every number `𝔯` of the right
kind and `y = 𝟙 ⊗ γ_𝔯(e_{csup})`, `m (R_y ⊗ 1) m^* = n_R^{-1} · 1`, `n_R` the number of coarse classes
of columns. -/
theorem oneLeg_rows (M : pair.ShoreMatrices C finite charts) {n : ℕ} (sort : Fin (n + 2) → Bool)
    (r : Fin (n + 2)) (hr : sort r = true) (x : (outerCodeFamily _ _ M.hL M.hR).X (sort r))
    (hx : HEq x charts.right.referenceClass) :
    rowListMul ((outerCodeFamily _ _ M.hL M.hR).framePassage M.AL sort) ((outerCodeFamily _ _ M.hL M.hR).frameMul sort) *
        (frobeniusRightAction (rowListMul ((outerCodeFamily _ _ M.hL M.hR).framePassage M.AL sort)
            ((outerCodeFamily _ _ M.hL M.hR).frameMul sort))
          (columnTensor (onesCol (Fin q)) (listCol _ (placeOne _ sort r x))) ⊗ₖ
            (1 : Matrix (Fin q × (outerCodeFamily _ _ M.hL M.hR).Tup sort) (Fin q × (outerCodeFamily _ _ M.hL M.hR).Tup sort) ℂ)) *
        (rowListMul ((outerCodeFamily _ _ M.hL M.hR).framePassage M.AL sort)
          ((outerCodeFamily _ _ M.hL M.hR).frameMul sort))ᴴ =
      ((Fintype.card ((outerCodeFamily _ _ M.hL M.hR).X true) : ℂ))⁻¹ • 1 := by
  have key : ∀ (s : Bool) (hs : s = true) (x : (outerCodeFamily _ _ M.hL M.hR).X s),
      HEq x charts.right.referenceClass →
      (outerCodeFamily _ _ M.hL M.hR).PointFlips s x ∧
        ∀ (a' : (outerCodeFamily _ _ M.hL M.hR).X s) (i : Fin q),
          passageBlock (M.AL.pass s) a' x i i = ((Fintype.card ((outerCodeFamily _ _ M.hL M.hR).X true) : ℂ))⁻¹ := by
    intro s hs x hx
    subst hs
    obtain rfl := eq_of_heq hx
    refine ⟨M.flipsR, fun a' i => ?_⟩
    rw [M.AL_true]
    exact (MaskedDoubleHadamardForm.neutralBlock_diag charts.rightForm M.hadamard a' charts.right.referenceClass i)
  obtain ⟨flips, hd⟩ := key (sort r) hr x hx
  exact oneLeg_lists _ M.AL M.AL_rowUnit sort r x flips _ hd

/-- **(15.oneleg) for lists at the matrices of the shores, the mirror image**: on `M_R = R_0 ⊗ 𝒩` (the
functions on the columns `M.AR`), for every number `𝔩` of the left kind and `y = 𝟙 ⊗ γ_𝔩(e_{rsup})`,
`m (R_y ⊗ 1) m^* = n_L^{-1} · 1`, `n_L` the number of coarse classes of rows. -/
theorem oneLeg_columns (M : pair.ShoreMatrices C finite charts) {n : ℕ} (sort : Fin (n + 2) → Bool)
    (l : Fin (n + 2)) (hl : sort l = false) (x : (outerCodeFamily _ _ M.hL M.hR).X (sort l))
    (hx : HEq x charts.left.referenceClass) :
    rowListMul ((outerCodeFamily _ _ M.hL M.hR).framePassage M.AR sort) ((outerCodeFamily _ _ M.hL M.hR).frameMul sort) *
        (frobeniusRightAction (rowListMul ((outerCodeFamily _ _ M.hL M.hR).framePassage M.AR sort)
            ((outerCodeFamily _ _ M.hL M.hR).frameMul sort))
          (columnTensor (onesCol (Fin q)) (listCol _ (placeOne _ sort l x))) ⊗ₖ
            (1 : Matrix (Fin q × (outerCodeFamily _ _ M.hL M.hR).Tup sort) (Fin q × (outerCodeFamily _ _ M.hL M.hR).Tup sort) ℂ)) *
        (rowListMul ((outerCodeFamily _ _ M.hL M.hR).framePassage M.AR sort)
          ((outerCodeFamily _ _ M.hL M.hR).frameMul sort))ᴴ =
      ((Fintype.card ((outerCodeFamily _ _ M.hL M.hR).X false) : ℂ))⁻¹ • 1 := by
  have key : ∀ (s : Bool) (hs : s = false) (x : (outerCodeFamily _ _ M.hL M.hR).X s),
      HEq x charts.left.referenceClass →
      (outerCodeFamily _ _ M.hL M.hR).PointFlips s x ∧
        ∀ (a' : (outerCodeFamily _ _ M.hL M.hR).X s) (i : Fin q),
          passageBlock (M.AR.pass s) a' x i i = ((Fintype.card ((outerCodeFamily _ _ M.hL M.hR).X false) : ℂ))⁻¹ := by
    intro s hs x hx
    subst hs
    obtain rfl := eq_of_heq hx
    refine ⟨M.flipsL, fun a' i => ?_⟩
    rw [M.AR_false, mul_zero]
    exact (MaskedDoubleHadamardForm.neutralBlock_diag charts.leftForm M.hadamard.transpose a'
      charts.left.referenceClass i)
  obtain ⟨flips, hd⟩ := key (sort l) hl x hx
  exact oneLeg_lists _ M.AR M.AR_rowUnit sort l x flips _ hd

/-- **The ranks of the right places in `M_L`** (step *Ranks* of the proof of Theorem 15.11(f), with
lists): by (15.oneleg) and (S3), for every central `f` of `M_L = L_0 ⊗ 𝒩` and `y = 𝟙 ⊗ γ_𝔯(e_{csup})`,
`Tr(L_f L_y) = n_R^{-1} Tr(L_f)`; for `f` the unit of a simple summand `β` this says that `y` has the
trace `n_β / n_R` there. -/
theorem ranks_rows (M : pair.ShoreMatrices C finite charts) {n : ℕ} (sort : Fin (n + 2) → Bool)
    (r : Fin (n + 2)) (hr : sort r = true) (x : (outerCodeFamily _ _ M.hL M.hR).X (sort r))
    (hx : HEq x charts.right.referenceClass)
    (f : Matrix (Fin q × (outerCodeFamily _ _ M.hL M.hR).Tup sort) Unit ℂ)
    (central : frobeniusLeftAction (rowListMul ((outerCodeFamily _ _ M.hL M.hR).framePassage M.AL sort)
        ((outerCodeFamily _ _ M.hL M.hR).frameMul sort)) f =
      frobeniusRightAction (rowListMul ((outerCodeFamily _ _ M.hL M.hR).framePassage M.AL sort)
        ((outerCodeFamily _ _ M.hL M.hR).frameMul sort)) f) :
    (frobeniusLeftAction (rowListMul ((outerCodeFamily _ _ M.hL M.hR).framePassage M.AL sort)
        ((outerCodeFamily _ _ M.hL M.hR).frameMul sort)) f *
      frobeniusLeftAction (rowListMul ((outerCodeFamily _ _ M.hL M.hR).framePassage M.AL sort)
        ((outerCodeFamily _ _ M.hL M.hR).frameMul sort))
        (columnTensor (onesCol (Fin q)) (listCol _ (placeOne _ sort r x)))).trace =
      ((Fintype.card ((outerCodeFamily _ _ M.hL M.hR).X true) : ℂ))⁻¹ *
        (frobeniusLeftAction (rowListMul ((outerCodeFamily _ _ M.hL M.hR).framePassage M.AL sort)
          ((outerCodeFamily _ _ M.hL M.hR).frameMul sort)) f).trace := by
  have : Nonempty ((outerCodeFamily _ _ M.hL M.hR).X true) := ⟨charts.right.referenceClass⟩
  exact (row_functions_lists_rows M sort).2.2.2.2.2.2.S3 _ f _
    (inv_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)) central (oneLeg_rows M sort r hr x hx)

/-- **The ranks of the left places in `M_R`** (the mirror image): for every central `f` of
`M_R = R_0 ⊗ 𝒩` and `y = 𝟙 ⊗ γ_𝔩(e_{rsup})`, `Tr(L_f L_y) = n_L^{-1} Tr(L_f)`. -/
theorem ranks_columns (M : pair.ShoreMatrices C finite charts) {n : ℕ} (sort : Fin (n + 2) → Bool)
    (l : Fin (n + 2)) (hl : sort l = false) (x : (outerCodeFamily _ _ M.hL M.hR).X (sort l))
    (hx : HEq x charts.left.referenceClass)
    (f : Matrix (Fin q × (outerCodeFamily _ _ M.hL M.hR).Tup sort) Unit ℂ)
    (central : frobeniusLeftAction (rowListMul ((outerCodeFamily _ _ M.hL M.hR).framePassage M.AR sort)
        ((outerCodeFamily _ _ M.hL M.hR).frameMul sort)) f =
      frobeniusRightAction (rowListMul ((outerCodeFamily _ _ M.hL M.hR).framePassage M.AR sort)
        ((outerCodeFamily _ _ M.hL M.hR).frameMul sort)) f) :
    (frobeniusLeftAction (rowListMul ((outerCodeFamily _ _ M.hL M.hR).framePassage M.AR sort)
        ((outerCodeFamily _ _ M.hL M.hR).frameMul sort)) f *
      frobeniusLeftAction (rowListMul ((outerCodeFamily _ _ M.hL M.hR).framePassage M.AR sort)
        ((outerCodeFamily _ _ M.hL M.hR).frameMul sort))
        (columnTensor (onesCol (Fin q)) (listCol _ (placeOne _ sort l x)))).trace =
      ((Fintype.card ((outerCodeFamily _ _ M.hL M.hR).X false) : ℂ))⁻¹ *
        (frobeniusLeftAction (rowListMul ((outerCodeFamily _ _ M.hL M.hR).framePassage M.AR sort)
          ((outerCodeFamily _ _ M.hL M.hR).frameMul sort)) f).trace := by
  have : Nonempty ((outerCodeFamily _ _ M.hL M.hR).X false) := ⟨charts.left.referenceClass⟩
  exact (row_functions_lists_columns M sort).2.2.2.2.2.2.S3 _ f _
    (inv_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)) central (oneLeg_columns M sort l hl x hx)

end Shores

end SymPlGH.Paper.Section15Steps
