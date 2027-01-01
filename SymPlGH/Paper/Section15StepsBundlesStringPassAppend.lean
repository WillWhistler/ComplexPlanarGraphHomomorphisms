module

public import SymPlGH.Paper.Section15StepsBundlesStringPass

/-!
# Section 15.11, group D10: the passage of a bundle through a string is made letter by letter (Lemma 15.57)

By (L1) the passage of a lift through `T T'` is made letter by letter; read on the free modules over `𝒪`, so is the
passage of the bundle:

  `R̲_{X,T T'} = (1 ⊗ R̲_{X,T'}) (R̲_{X,T} ⊗ 1)`  on  `X̲ ⊗ T ⊗ T'`

(proof of Lemma 15.57).

* `freeMid`: `(𝒪 ⊗ T) ⊗ T' → (𝒪 ⊗ T) ⊗_𝒪 (𝒪 ⊗ T')`, the free module on the second string.
* `strConcat_freeMid`: the concatenation of the two strings, read on it, is the identification of coordinates.
* `strConcat_passage`: the concatenation carries the passages of the list wire through `T` and through `T'`, with the
  lists multiplied, to the passage through `T T'`.
* `bundlePass_append`: **`R̲_{X,T T'} = (1 ⊗ R̲_{X,T'}) (R̲_{X,T} ⊗ 1)`**.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Reassoc

variable {a a' b b' c c' : Type}

/-- The Kronecker product is associative, up to the reassociation of the indices. -/
theorem bundleKron_assoc (A : Matrix a a' ℂ) (B : Matrix b b' ℂ) (C : Matrix c c' ℂ) :
    (A ⊗ₖ B) ⊗ₖ C = (A ⊗ₖ (B ⊗ₖ C)).submatrix (Equiv.prodAssoc a b c) (Equiv.prodAssoc a' b' c') := by
  ext ⟨⟨i, j⟩, k⟩ ⟨⟨i', j'⟩, k'⟩
  simp only [Matrix.kroneckerMap_apply, Matrix.submatrix_apply, Equiv.prodAssoc_apply, mul_assoc]

theorem bundle_mul_submatrix_id {m n p n' : Type} [Fintype n] [Fintype n'] [DecidableEq n'] (A : Matrix m n ℂ)
    (B : Matrix n p ℂ) (e : n' → p) : A * B.submatrix id e = (A * B).submatrix id e := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, id]

theorem bundle_submatrix_id_mul {m n p m' : Type} [Fintype n] (A : Matrix m n ℂ) (B : Matrix n p ℂ) (e : m' → m) :
    A.submatrix e id * B = (A * B).submatrix e id := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, id]

theorem bundleKron_assoc_symm (A : Matrix a a' ℂ) (B : Matrix b b' ℂ) (C : Matrix c c' ℂ) :
    ((A ⊗ₖ B) ⊗ₖ C).submatrix (Equiv.prodAssoc a b c).symm (Equiv.prodAssoc a' b' c').symm = A ⊗ₖ (B ⊗ₖ C) := by
  ext ⟨i, j, k⟩ ⟨i', j', k'⟩
  simp only [Matrix.kroneckerMap_apply, Matrix.submatrix_apply, Equiv.prodAssoc_symm_apply, mul_assoc]

theorem bundle_sum_submatrix {ι m n m' n' : Type} [Fintype ι] (X : ι → Matrix m n ℂ) (e : m' → m) (f : n' → n) :
    (∑ i, X i).submatrix e f = ∑ i, (X i).submatrix e f := by
  ext i j
  simp only [Matrix.submatrix_apply, Matrix.sum_apply]

end Reassoc

section Generic

variable {l r : ℕ} {Pr : Presentation l r} {R : ResiduePalette Pr} {F : CodeFamily Bool} {q : ℕ}
  (K : KindCharts R F q) (hM : MixedLiteral F)

/-- **`(𝒪 ⊗ T) ⊗ T' → (𝒪 ⊗ T) ⊗ (𝒪 ⊗ T')`**, `u ⊗ t' ↦ ∑_k u e_k ⊗ e_k ⊗ t'`: the free module on the second string, as a
right module over `𝒪` on the first. -/
def freeMid (T T' : List Bool) :
    Matrix ((F.Tup bundleSort × strType q T) × (F.Tup bundleSort × strType q T'))
      ((F.Tup bundleSort × strType q T) × strType q T') ℂ :=
  ∑ k : F.Tup bundleSort, adjRight F bundleSort (K.strCarrier T) (bpt k) ⊗ₖ insH (strType q T') k

include hM in
theorem adjLeft_insH (h k : F.Tup bundleSort) {Y : Type} [Fintype Y] [DecidableEq Y] :
    adjLeft (Y := Y) F bundleSort (bpt h) * insH Y k = if h = k then insH Y k else 0 := by
  rw [← insH_proj hM, Matrix.mul_assoc, insH_gram]
  split_ifs with e
  · subst e; rw [Matrix.mul_one]
  · rw [Matrix.mul_zero]

include hM in
/-- **The product over `𝒪` of the two strings fixes the free module.** -/
theorem balMid_freeMid (T T' : List Bool) :
    balanceWith bundleSort (adjRight F bundleSort (K.strCarrier T)) (adjLeft (Y := strType q T') F bundleSort) *
      freeMid K T T' = freeMid K T T' := by
  rw [balanceWith_bundle hM, freeMid, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [Matrix.mul_sum, Finset.sum_eq_single h (fun k _ hk => by
      rw [← mul_kronecker_mul, adjLeft_insH hM, if_neg (Ne.symm hk), kronecker_zero]) (by simp),
    ← mul_kronecker_mul, adjLeft_insH hM, if_pos rfl,
    rightAct_single_mul hM (isRightActionOf_adjRight _), if_pos rfl]

/-- The column of all ones on `𝒪`, beside a string: `t' ↦ 𝟙 ⊗ t'`. -/
theorem sum_insH {Y : Type} [Fintype Y] [DecidableEq Y] :
    ∑ k : F.Tup bundleSort, insH Y k = Matrix.of fun (p : F.Tup bundleSort × Y) (y : Y) => if p.2 = y then 1 else 0 := by
  ext ⟨g, y'⟩ y
  simp only [Matrix.sum_apply, insH, Matrix.of_apply]
  rw [Finset.sum_eq_single g (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  simp

include hM in
/-- **The concatenation, read on the free module of the second string, is the identification of coordinates**
`𝒪 ⊗ T T' = (𝒪 ⊗ T) ⊗ T'`. -/
theorem strConcat_freeMid (T T' : List Bool) :
    strConcat K bundleSort T T' * freeMid K T T' =
      (1 : Matrix ((F.Tup bundleSort × strType q T) × strType q T') _ ℂ).submatrix (strSplit bundleSort T T') id := by
  have e1 : strConcat K bundleSort T T' * freeMid K T T' =
      strConcat K bundleSort T T' * ((1 : Matrix (F.Tup bundleSort × strType q T) _ ℂ) ⊗ₖ
        ∑ k : F.Tup bundleSort, insH (strType q T') k) := by
    rw [freeMid, Matrix.mul_sum, ← const_kron_sum, Matrix.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [show adjRight F bundleSort (K.strCarrier T) (bpt k) ⊗ₖ insH (strType q T') k =
        (adjRight F bundleSort (K.strCarrier T) (bpt k) ⊗ₖ (1 : Matrix (F.Tup bundleSort × strType q T') _ ℂ)) *
          ((1 : Matrix (F.Tup bundleSort × strType q T) _ ℂ) ⊗ₖ insH (strType q T') k) by
        rw [← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul],
      ← Matrix.mul_assoc, ← strConcat_balance, Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul,
      adjLeft_insH hM, if_pos rfl]
  rw [e1, sum_insH, strConcat_eq_submatrix, bundle_submatrix_id_mul]
  congr 1
  have hs := rightAct_sum (isRightActionOf_adjRight (sort := bundleSort) (F := F) (K.strCarrier T))
  ext ⟨u, s'⟩ ⟨u', t'⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [concatSplit_apply, Matrix.kroneckerMap_apply, Matrix.of_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single u' (fun b _ hb => by simp [hb]) (by simp)]
  simp only [if_true, one_mul]
  rw [Fintype.sum_prod_type]
  have hsum : ∀ (x : F.Tup bundleSort), ∑ y : strType q T',
      adjRight F bundleSort (K.strCarrier T) (Pi.single x 1) u u' * (if s' = y then (1 : ℂ) else 0) *
        (if y = t' then 1 else 0) =
      adjRight F bundleSort (K.strCarrier T) (Pi.single x 1) u u' * (if s' = t' then 1 else 0) := by
    intro x
    rw [Finset.sum_eq_single s' (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
    simp
  simp only [hsum, ← Finset.sum_mul]
  have := congrFun (congrFun hs u) u'
  rw [Matrix.sum_apply] at this
  rw [this]
  by_cases h1 : u = u' <;> by_cases h2 : s' = t' <;> simp [h1, h2, Prod.ext_iff, Matrix.one_apply]

include hM in
theorem adjRight_framePassage_insHR {Y : Type} [Fintype Y] [DecidableEq Y] (Pc : F.Carrier Y) (h : F.Tup bundleSort) :
    adjRight F bundleSort Pc (bpt h) * ((F.framePassage Pc bundleSort)ᴴ * insHR Y h) =
      (F.framePassage Pc bundleSort)ᴴ * insHR Y h := by
  rw [adjRight_eq_conj]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (F.framePassage Pc bundleSort) (F.framePassage Pc bundleSort)ᴴ, framePassage_mul_adj,
    Matrix.one_mul, ← insHR_proj hM, Matrix.mul_assoc, insHR_gram, if_pos rfl, Matrix.mul_one]

include hM in
/-- **The concatenation carries the passages through the two strings to the passage through their juxtaposition**:
`ε_{T,T'} ∑_h (c_T^{-1}(· ⊗ e_h) ⊗ l(e_h) c_{T'}^{-1}(· ⊗ e_k)) = c_{T T'}^{-1}(· ⊗ e_k)`. -/
theorem strConcat_passage (T T' : List Bool) (k : F.Tup bundleSort) :
    strConcat K bundleSort T T' *
        (∑ h : F.Tup bundleSort, ((F.framePassage (K.strCarrier T) bundleSort)ᴴ * insHR (strType q T) h) ⊗ₖ
          (adjLeft (Y := strType q T') F bundleSort (bpt h) *
            ((F.framePassage (K.strCarrier T') bundleSort)ᴴ * insHR (strType q T') k))) =
      ((F.framePassage (K.strCarrier (T ++ T')) bundleSort)ᴴ * insHR (strType q (T ++ T')) k).submatrix id
        (strAppendEquiv T T').symm := by
  rw [strConcat_eq_submatrix, bundle_submatrix_id_mul]
  ext ⟨g0, s⟩ ⟨t0, t0'⟩
  simp only [Matrix.submatrix_apply, id]
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  -- the left side
  have hA : ∀ (h : F.Tup bundleSort) (p : F.Tup bundleSort × strType q T),
      ∑ q' : F.Tup bundleSort × strType q T, adjRight F bundleSort (K.strCarrier T) (bpt h) p q' *
        ((F.framePassage (K.strCarrier T) bundleSort)ᴴ * insHR (strType q T) h) q' t0 =
      ((F.framePassage (K.strCarrier T) bundleSort)ᴴ * insHR (strType q T) h) p t0 := by
    intro h p
    have := congrFun (congrFun (adjRight_framePassage_insHR hM (K.strCarrier T) h) p) t0
    rw [Matrix.mul_apply] at this
    exact this
  have hB : ∀ (h : F.Tup bundleSort) (g' : F.Tup bundleSort) (t' : strType q T'),
      (adjLeft (Y := strType q T') F bundleSort (bpt h) *
          ((F.framePassage (K.strCarrier T') bundleSort)ᴴ * insHR (strType q T') k)) (g', t') t0' =
        (if g' = h then 1 else 0) *
          ((F.framePassage (K.strCarrier T') bundleSort)ᴴ * insHR (strType q T') k) (g', t') t0' := by
    intro h g' t'
    rw [adjLeft, listLeft, leftMulM_bundleSort hM, Matrix.mul_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single g' (fun b _ hb => Finset.sum_eq_zero fun y _ => by
      simp [Matrix.kroneckerMap_apply, Matrix.diagonal_apply, Ne.symm hb]) (by simp)]
    rw [Finset.sum_eq_single t' (fun b _ hb => by
      simp [Matrix.kroneckerMap_apply, Matrix.one_apply, Ne.symm hb]) (by simp)]
    simp [Matrix.kroneckerMap_apply, Matrix.diagonal_apply, Pi.single_apply, eq_comm]
  have hins : ∀ {Y : Type} [Fintype Y] [DecidableEq Y] (Pc : F.Carrier Y) (h : F.Tup bundleSort)
      (p : F.Tup bundleSort × Y) (y : Y),
      ((F.framePassage Pc bundleSort)ᴴ * insHR Y h) p y = star (F.framePassage Pc bundleSort (y, h) p) := by
    intro Y _ _ Pc h p y
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single y (fun b _ hb => Finset.sum_eq_zero fun c _ => by simp [insHR, hb]) (by simp)]
    rw [Finset.sum_eq_single h (fun b _ hb => by simp [insHR, hb]) (by simp)]
    simp [insHR, Matrix.conjTranspose_apply]
  -- evaluate the concatenation
  have lhs : ∀ (a : F.Tup bundleSort × strType q T) (g' : F.Tup bundleSort) (t' : strType q T'),
      concatSplit K bundleSort T T' (strSplit bundleSort T T' (g0, s)) (a, (g', t')) *
        (∑ h : F.Tup bundleSort, ((F.framePassage (K.strCarrier T) bundleSort)ᴴ * insHR (strType q T) h) ⊗ₖ
          (adjLeft (Y := strType q T') F bundleSort (bpt h) *
            ((F.framePassage (K.strCarrier T') bundleSort)ᴴ * insHR (strType q T') k))) (a, (g', t')) (t0, t0') =
      adjRight F bundleSort (K.strCarrier T) (bpt g') (g0, (strAppendEquiv T T' s).1) a *
        ((F.framePassage (K.strCarrier T) bundleSort)ᴴ * insHR (strType q T) g') a t0 *
        (if (strAppendEquiv T T' s).2 = t' then 1 else 0) *
        ((F.framePassage (K.strCarrier T') bundleSort)ᴴ * insHR (strType q T') k) (g', t') t0' := by
    intro a g' t'
    have hsplit : strSplit bundleSort T T' (g0, s) = ((g0, (strAppendEquiv T T' s).1), (strAppendEquiv T T' s).2) :=
      rfl
    rw [hsplit, concatSplit_apply, Matrix.sum_apply]
    simp only [Matrix.kroneckerMap_apply, hB]
    rw [Finset.sum_eq_single g' (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
    simp only [if_true, one_mul]
    ring
  simp only [lhs]
  rw [Finset.sum_comm]
  rw [Fintype.sum_prod_type]
  have step : ∀ g' : F.Tup bundleSort, ∑ t' : strType q T', ∑ a : F.Tup bundleSort × strType q T,
      adjRight F bundleSort (K.strCarrier T) (bpt g') (g0, (strAppendEquiv T T' s).1) a *
        ((F.framePassage (K.strCarrier T) bundleSort)ᴴ * insHR (strType q T) g') a t0 *
        (if (strAppendEquiv T T' s).2 = t' then 1 else 0) *
        ((F.framePassage (K.strCarrier T') bundleSort)ᴴ * insHR (strType q T') k) (g', t') t0' =
      star (F.framePassage (K.strCarrier T) bundleSort (t0, g') (g0, (strAppendEquiv T T' s).1)) *
        star (F.framePassage (K.strCarrier T') bundleSort (t0', k) (g', (strAppendEquiv T T' s).2)) := by
    intro g'
    rw [Finset.sum_eq_single (strAppendEquiv T T' s).2 (fun b _ hb => Finset.sum_eq_zero fun a _ => by
      simp [Ne.symm hb]) (by simp)]
    simp only [if_true, mul_one]
    rw [← Finset.sum_mul, hA g' _, hins, hins]
  rw [Finset.sum_congr rfl fun g' _ => step g', hins, framePassage_append K bundleSort T T']
  simp only [Equiv.apply_symm_apply, star_sum, star_mul']

theorem insH_kron_split (T T' : List Bool) (g : F.Tup bundleSort) :
    (insH (strType q T) g ⊗ₖ (1 : Matrix (strType q T') (strType q T') ℂ)).submatrix
        (strSplit (F := F) bundleSort T T') id =
      (insH (strType q (T ++ T')) g).submatrix id (fun p => (strAppendEquiv T T').symm p) := by
  ext ⟨g0, s⟩ ⟨t, t'⟩
  have hs : strSplit (F := F) bundleSort T T' (g0, s) =
      ((g0, (strAppendEquiv T T' s).1), (strAppendEquiv T T' s).2) := rfl
  simp only [Matrix.submatrix_apply, hs, Matrix.kroneckerMap_apply, insH, Matrix.of_apply, Matrix.one_apply, id]
  have e : s = (strAppendEquiv T T').symm (t, t') ↔ (strAppendEquiv T T' s).1 = t ∧ (strAppendEquiv T T' s).2 = t' := by
    rw [Equiv.eq_symm_apply, Prod.ext_iff]
  by_cases h1 : g0 = g <;> by_cases h2 : (strAppendEquiv T T' s).1 = t <;>
    by_cases h3 : (strAppendEquiv T T' s).2 = t' <;> simp_all

include hM in
/-- The left action on the first string commutes with the free module on the second. -/
theorem adjLeft_freeMid (T T' : List Bool) (g : F.Tup bundleSort) :
    (adjLeft (Y := strType q T) F bundleSort (bpt g) ⊗ₖ
        (1 : Matrix (F.Tup bundleSort × strType q T') (F.Tup bundleSort × strType q T') ℂ)) * freeMid K T T' =
      freeMid K T T' * (adjLeft (Y := strType q T) F bundleSort (bpt g) ⊗ₖ (1 : Matrix (strType q T') _ ℂ)) := by
  rw [freeMid, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, adjLeft_adjRight_comm]

end Generic

section Lift

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts}

local notation "G" => CodeFamily.Tup (shoreFamily M) bundleSort

variable (hM : MixedLiteral (shoreFamily M)) {pc : CodeFamily.Tup (shoreFamily M) bundleSort → ℂ} {Xo : Type}
  [Fintype Xo] [DecidableEq Xo]
  {cX : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) bundleSort × strType q (padded T)) × Xo)
    (Xo × (CodeFamily.Tup (shoreFamily M) bundleSort × strType q (padded T))) ℂ}
  (Y : PlaceLift (M := M) (sort := bundleSort) (pc := pc) Xo cX)

/-- **`X̲ ⊗ T ⊗ T' → X^♮ ⊗_𝒪 (𝒪 ⊗ T) ⊗_𝒪 (𝒪 ⊗ T')`**, `x ⊗ t ⊗ t' ↦ x ⊗ (𝟙 ⊗ t) ⊗ (𝟙 ⊗ t')` balanced. -/
def bundleFree2 (T T' : List Bool) :
    Matrix (Y.Λ.L × ((G × strType q T) × (G × strType q T'))) (Y.Λ.L × (strType q T × strType q T')) ℂ :=
  ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ freeMid (shoreKindCharts M) T T') *
    (freeR (strType q T) Y.Λ.bim.r ⊗ₖ (1 : Matrix (strType q T') (strType q T') ℂ)).submatrix
      (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm

include hM in
theorem bundle_balance_freeR (T : List Bool) :
    balanceWith bundleSort Y.Λ.bim.r (adjLeft (Y := strType q T) (shoreFamily M) bundleSort) *
      freeR (strType q T) Y.Λ.bim.r = freeR (strType q T) Y.Λ.bim.r := by
  rw [← freeR_range hM Y.Λ.bim.isRightActionOf (bimod_r_single_herm hM Y.Λ.bim), Matrix.mul_assoc,
    bundle_freeR_iso hM Y T, Matrix.mul_one]

include hM in
theorem bundle_balance_kron_freeMid (T T' : List Bool) :
    (balanceWith bundleSort Y.Λ.bim.r (adjLeft (Y := strType q T) (shoreFamily M) bundleSort) ⊗ₖ
        (1 : Matrix (G × strType q T') (G × strType q T') ℂ)).submatrix
        (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm *
      ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ freeMid (shoreKindCharts M) T T') =
    ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ freeMid (shoreKindCharts M) T T') *
      (balanceWith bundleSort Y.Λ.bim.r (adjLeft (Y := strType q T) (shoreFamily M) bundleSort) ⊗ₖ
        (1 : Matrix (strType q T') (strType q T') ℂ)).submatrix
        (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm := by
  rw [balanceWith_bundle hM, ← sum_kron_const, ← sum_kron_const, bundle_sum_submatrix, bundle_sum_submatrix, Matrix.sum_mul,
    Matrix.mul_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [bundleKron_assoc_symm, bundleKron_assoc_symm, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one,
    Matrix.one_mul, adjLeft_freeMid (shoreKindCharts M) hM]

include hM in
/-- **The balanced vectors `x ⊗ (𝟙 ⊗ t) ⊗ (𝟙 ⊗ t')` lie in the product over `𝒪`.** -/
theorem liftDom_bundleFree2 (T T' : List Bool) : liftDom Y T T' * bundleFree2 Y T T' = bundleFree2 Y T T' := by
  unfold liftDom bundleFree2
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ _), ← mul_kronecker_mul, Matrix.one_mul,
    balMid_freeMid (shoreKindCharts M) hM, ← Matrix.mul_assoc, bundle_balance_kron_freeMid hM Y T T',
    Matrix.mul_assoc, Matrix.submatrix_mul_equiv, ← mul_kronecker_mul, Matrix.one_mul, bundle_balance_freeR hM Y T]

include hM in
/-- **The concatenation of the two strings, on the balanced vectors**, is `X̲ ⊗ T ⊗ T' → X^♮ ⊗_𝒪 (𝒪 ⊗ T T')`. -/
theorem concat_bundleFree2 (T T' : List Bool) :
    ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ strConcat (shoreKindCharts M) bundleSort T T') * bundleFree2 Y T T' =
      (freeR (strType q (T ++ T')) Y.Λ.bim.r).submatrix id (fun p => (p.1, (strAppendEquiv T T').symm p.2)) := by
  unfold bundleFree2
  rw [← Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul, strConcat_freeMid (shoreKindCharts M) hM, freeR, freeR,
    ← sum_kron_const, bundle_sum_submatrix, Matrix.mul_sum, bundle_sum_submatrix]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [bundleKron_assoc_symm, ← mul_kronecker_mul, Matrix.one_mul, bundle_submatrix_id_mul, Matrix.one_mul,
    insH_kron_split]
  ext ⟨x, g0, s⟩ ⟨x', t, t'⟩
  simp only [Matrix.kroneckerMap_apply, Matrix.submatrix_apply, id]

/-- `(1 ⊗ r(e_k)) ⊗ (e_k ⊗ ·)`, summed: the free module on the second string, beside `(𝒪 ⊗ T) ⊗ X^♮`. -/
def bundleMidR (T T' : List Bool) :
    Matrix (((G × strType q T) × Y.Λ.L) × (G × strType q T')) (((G × strType q T) × Y.Λ.L) × strType q T') ℂ :=
  ∑ k : G, (((1 : Matrix (G × strType q T) (G × strType q T) ℂ) ⊗ₖ Y.Λ.bim.r (bpt k)) ⊗ₖ insH (strType q T') k)

/-- **The passage through the first string, on the balanced vectors** (proof of Lemma 15.57). -/
theorem passFirst_bundleFree2 (T T' : List Bool) :
    (Y.R T ⊗ₖ (1 : Matrix (G × strType q T') (G × strType q T') ℂ)).submatrix id
        (Equiv.prodAssoc Y.Λ.L (G × strType q T) (G × strType q T')).symm * bundleFree2 Y T T' =
      (bundleMidR Y T T' * ((Y.R T * freeR (strType q T) Y.Λ.bim.r) ⊗ₖ
        (1 : Matrix (strType q T') (strType q T') ℂ))).submatrix id
        (Equiv.prodAssoc Y.Λ.L (strType q T) (strType q T')).symm := by
  unfold bundleFree2 bundleMidR
  rw [freeMid, ← const_kron_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, bundle_sum_submatrix]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← bundleKron_assoc_symm (1 : Matrix Y.Λ.L Y.Λ.L ℂ), ← Matrix.mul_assoc, Matrix.submatrix_mul_equiv,
    Matrix.submatrix_mul_equiv]
  congr 1
  rw [← mul_kronecker_mul, Matrix.one_mul, (Y.isPass T).2.2.2.1 (bpt k), ← mul_kronecker_mul, Matrix.mul_one,
    ← mul_kronecker_mul, Matrix.mul_one]
  congr 1
  exact Matrix.mul_assoc _ _ _

/-- **The passage through the second string, beside the first** (proof of Lemma 15.57). -/
theorem passSecond_bundleMidR (T T' : List Bool) :
    ((1 : Matrix (G × strType q T) (G × strType q T) ℂ) ⊗ₖ Y.R T').submatrix id
        (Equiv.prodAssoc (G × strType q T) Y.Λ.L (G × strType q T')) * bundleMidR Y T T' =
      ((1 : Matrix (G × strType q T) (G × strType q T) ℂ) ⊗ₖ (Y.R T' * freeR (strType q T') Y.Λ.bim.r)).submatrix id
        (Equiv.prodAssoc (G × strType q T) Y.Λ.L (strType q T')) := by
  have e : bundleMidR Y T T' = ((1 : Matrix (G × strType q T) (G × strType q T) ℂ) ⊗ₖ
      freeR (strType q T') Y.Λ.bim.r).submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) := by
    unfold bundleMidR freeR
    rw [← const_kron_sum, bundle_sum_submatrix]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [bundleKron_assoc]
  rw [e, Matrix.submatrix_mul_equiv, ← mul_kronecker_mul, Matrix.one_mul]

include hM in
/-- The left action of `𝒪` passes `R̲_{X,T}` as the left action on `(𝒪 ⊗ T) ⊗_𝒪 X^♮`. -/
theorem freeL_bundlePass_left (T : List Bool) (h : G) :
    freeL ((shoreKindCharts M).strCarrier T) Y.Λ.bim.l * bundlePass Y T *
        (Y.Λ.bim.l (bpt h) ⊗ₖ (1 : Matrix (strType q T) (strType q T) ℂ)) =
      (adjLeft (Y := strType q T) (shoreFamily M) bundleSort (bpt h) ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) *
        (freeL ((shoreKindCharts M).strCarrier T) Y.Λ.bim.l * bundlePass Y T) := by
  rw [← liftR_freeR hM Y T, Matrix.mul_assoc, freeR_natural (Y.Λ.bim.l (bpt h)) (fun η => Y.Λ.bim.comm _ _),
    ← Matrix.mul_assoc, (Y.isPass T).2.2.1 (bpt h)]
  exact Matrix.mul_assoc _ _ _

/-- `∑_h c_T^{-1}(· ⊗ e_h) ⊗ (l(e_h) ⊗ 1) freeL_{T'}`: the free module `T ⊗ T' ⊗ X̲` inside
`(𝒪 ⊗ T) ⊗_𝒪 (𝒪 ⊗ T') ⊗_𝒪 X^♮`. -/
def bundleFreeL2 (T T' : List Bool) :
    Matrix ((G × strType q T) × ((G × strType q T') × Y.Λ.L)) (strType q T × (strType q T' × Y.Λ.L)) ℂ :=
  ∑ h : G, (((shoreFamily M).framePassage ((shoreKindCharts M).strCarrier T) bundleSort)ᴴ * insHR (strType q T) h) ⊗ₖ
    ((adjLeft (Y := strType q T') (shoreFamily M) bundleSort (bpt h) ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) *
      freeL ((shoreKindCharts M).strCarrier T') Y.Λ.bim.l)

include hM in
/-- **The two passages, on the free modules** (proof of Lemma 15.57). -/
theorem passBoth_free (T T' : List Bool) :
    ((1 : Matrix (G × strType q T) (G × strType q T) ℂ) ⊗ₖ (Y.R T' * freeR (strType q T') Y.Λ.bim.r)).submatrix id
        (Equiv.prodAssoc (G × strType q T) Y.Λ.L (strType q T')) *
      ((Y.R T * freeR (strType q T) Y.Λ.bim.r) ⊗ₖ (1 : Matrix (strType q T') (strType q T') ℂ)) =
    bundleFreeL2 Y T T' * ((1 : Matrix (strType q T) (strType q T) ℂ) ⊗ₖ bundlePass Y T').submatrix id
        (Equiv.prodAssoc (strType q T) Y.Λ.L (strType q T')) *
      (bundlePass Y T ⊗ₖ (1 : Matrix (strType q T') (strType q T') ℂ)) := by
  rw [liftR_freeR hM Y T, liftR_freeR hM Y T',
    show (freeL ((shoreKindCharts M).strCarrier T) Y.Λ.bim.l * bundlePass Y T) ⊗ₖ
        (1 : Matrix (strType q T') (strType q T') ℂ) =
      (freeL ((shoreKindCharts M).strCarrier T) Y.Λ.bim.l ⊗ₖ (1 : Matrix (strType q T') (strType q T') ℂ)) *
        (bundlePass Y T ⊗ₖ (1 : Matrix (strType q T') (strType q T') ℂ)) by
      rw [← mul_kronecker_mul, Matrix.one_mul],
    ← Matrix.mul_assoc]
  congr 1
  have hfL : freeL ((shoreKindCharts M).strCarrier T) Y.Λ.bim.l = ∑ g : G,
      (((shoreFamily M).framePassage ((shoreKindCharts M).strCarrier T) bundleSort)ᴴ * insHR (strType q T) g) ⊗ₖ
        Y.Λ.bim.l (bpt g) := rfl
  rw [hfL, ← sum_kron_const, Matrix.mul_sum, bundleFreeL2, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [bundleKron_assoc, Matrix.submatrix_mul_equiv, bundle_mul_submatrix_id, ← mul_kronecker_mul, ← mul_kronecker_mul,
    Matrix.one_mul, Matrix.mul_one, freeL_bundlePass_left hM Y T' h]
  congr 2
  exact (Matrix.mul_assoc _ _ _).symm

include hM in
/-- **The concatenation of the two strings carries the free module `T ⊗ T' ⊗ X̲` to `(𝒪 ⊗ T T') ⊗_𝒪 X^♮`** (proof of
Lemma 15.57). -/
theorem concat_bundleFreeL2 (T T' : List Bool) :
    (strConcat (shoreKindCharts M) bundleSort T T' ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)).submatrix id
        (Equiv.prodAssoc (G × strType q T) (G × strType q T') Y.Λ.L).symm * bundleFreeL2 Y T T' =
      (freeL ((shoreKindCharts M).strCarrier (T ++ T')) Y.Λ.bim.l).submatrix id
        (fun p : strType q T × (strType q T' × Y.Λ.L) => ((strAppendEquiv T T').symm (p.1, p.2.1), p.2.2)) := by
  have e1 : bundleFreeL2 Y T T' = ∑ k : G,
      ((∑ h : G, (((shoreFamily M).framePassage ((shoreKindCharts M).strCarrier T) bundleSort)ᴴ *
          insHR (strType q T) h) ⊗ₖ
        (adjLeft (Y := strType q T') (shoreFamily M) bundleSort (bpt h) *
          (((shoreFamily M).framePassage ((shoreKindCharts M).strCarrier T') bundleSort)ᴴ *
            insHR (strType q T') k))) ⊗ₖ Y.Λ.bim.l (bpt k)).submatrix
        (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm := by
    unfold bundleFreeL2 freeL
    have e2 : ∀ h : G, (((shoreFamily M).framePassage ((shoreKindCharts M).strCarrier T) bundleSort)ᴴ *
          insHR (strType q T) h) ⊗ₖ
        ((adjLeft (Y := strType q T') (shoreFamily M) bundleSort (bpt h) ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) *
          ∑ k : G, (((shoreFamily M).framePassage ((shoreKindCharts M).strCarrier T') bundleSort)ᴴ *
            insHR (strType q T') k) ⊗ₖ Y.Λ.bim.l (bpt k)) =
        ∑ k : G, (((((shoreFamily M).framePassage ((shoreKindCharts M).strCarrier T) bundleSort)ᴴ *
          insHR (strType q T) h) ⊗ₖ
        (adjLeft (Y := strType q T') (shoreFamily M) bundleSort (bpt h) *
          (((shoreFamily M).framePassage ((shoreKindCharts M).strCarrier T') bundleSort)ᴴ *
            insHR (strType q T') k))) ⊗ₖ Y.Λ.bim.l (bpt k)).submatrix
          (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm := by
      intro h
      rw [Matrix.mul_sum, ← const_kron_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [bundleKron_assoc_symm, ← mul_kronecker_mul, Matrix.one_mul]
    rw [Finset.sum_congr rfl fun h _ => e2 h, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← bundle_sum_submatrix, sum_kron_const]
  rw [e1, Matrix.mul_sum, freeL, bundle_sum_submatrix]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.submatrix_mul_equiv, ← mul_kronecker_mul, Matrix.one_mul,
    strConcat_passage (shoreKindCharts M) hM T T' k]
  ext ⟨g0, s⟩ ⟨t, t', x⟩
  simp only [Matrix.kroneckerMap_apply, Matrix.submatrix_apply, id, Equiv.prodAssoc_symm_apply]

/-- **`(1 ⊗ R̲_{X,T'}) (R̲_{X,T} ⊗ 1)`**, read on `X̲ ⊗ T T' → T T' ⊗ X̲`. -/
def bundleAppendPass (T T' : List Bool) : Matrix (strType q (T ++ T') × Y.Λ.L) (Y.Λ.L × strType q (T ++ T')) ℂ :=
  (((1 : Matrix (strType q T) (strType q T) ℂ) ⊗ₖ bundlePass Y T').submatrix id
      (Equiv.prodAssoc (strType q T) Y.Λ.L (strType q T')) *
    (bundlePass Y T ⊗ₖ (1 : Matrix (strType q T') (strType q T') ℂ)).submatrix id
      (Equiv.prodAssoc Y.Λ.L (strType q T) (strType q T')).symm).submatrix
    (fun p => ((strAppendEquiv T T' p.1).1, ((strAppendEquiv T T' p.1).2, p.2)))
    (fun p => (p.1, strAppendEquiv T T' p.2))

include hM in
/-- **Lemma 15.57: the passage of the bundle through a string of legs is made letter by letter**, by (L1):
`R̲_{X,T T'} = (1 ⊗ R̲_{X,T'}) (R̲_{X,T} ⊗ 1)`. -/
theorem bundlePass_append (hL1 : rule_L1 Y) (T T' : List Bool) :
    bundlePass Y (T ++ T') = bundleAppendPass Y T T' := by
  have h2 := congrArg (· * bundleFree2 Y T T') (hL1 T T')
  simp only at h2
  rw [Matrix.mul_assoc _ (liftDom Y T T'), liftDom_bundleFree2 hM Y T T', Matrix.mul_assoc _ (liftDom Y T T'),
    liftDom_bundleFree2 hM Y T T'] at h2
  conv_rhs at h2 => rw [Matrix.mul_assoc _ _ (bundleFree2 Y T T'), concat_bundleFree2 hM Y T T', bundle_mul_submatrix_id,
    liftR_freeR hM Y (T ++ T')]
  conv_lhs at h2 => rw [Matrix.mul_assoc _ _ (bundleFree2 Y T T'), passFirst_bundleFree2, bundle_mul_submatrix_id,
    ← Matrix.mul_assoc _ (bundleMidR Y T T'), Matrix.mul_assoc _ _ (bundleMidR Y T T'), passSecond_bundleMidR,
    Matrix.mul_assoc, passBoth_free hM Y T T', ← Matrix.mul_assoc, ← Matrix.mul_assoc, concat_bundleFreeL2 hM Y T T']
  -- `h2 : (freeL'' ∘ eR) * B2 * (R̲ ⊗ 1) ∘ β = (freeL'' * R̲'') ∘ e`
  have h3 := congrArg (fun Z => (freeL ((shoreKindCharts M).strCarrier (T ++ T')) Y.Λ.bim.l)ᴴ * Z) h2
  simp only at h3
  conv_rhs at h3 => rw [bundle_mul_submatrix_id, ← Matrix.mul_assoc, bundle_freeL_iso hM Y (T ++ T'), Matrix.one_mul]
  conv_lhs at h3 => rw [bundle_mul_submatrix_id (freeL ((shoreKindCharts M).strCarrier (T ++ T')) Y.Λ.bim.l)ᴴ, ← Matrix.mul_assoc (freeL ((shoreKindCharts M).strCarrier (T ++ T')) Y.Λ.bim.l)ᴴ,
    ← Matrix.mul_assoc (freeL ((shoreKindCharts M).strCarrier (T ++ T')) Y.Λ.bim.l)ᴴ, bundle_mul_submatrix_id (freeL ((shoreKindCharts M).strCarrier (T ++ T')) Y.Λ.bim.l)ᴴ (freeL ((shoreKindCharts M).strCarrier (T ++ T')) Y.Λ.bim.l), bundle_freeL_iso hM Y (T ++ T')]
  ext r ⟨x, s⟩
  have h4 := congrFun (congrFun h3 r) (x, strAppendEquiv T T' s)
  simp only [Matrix.submatrix_apply, id, Equiv.symm_apply_apply] at h4
  rw [← h4, bundleAppendPass, Matrix.submatrix_apply, Matrix.mul_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [Matrix.submatrix_apply, id]
  congr 1
  rw [Matrix.mul_apply, Finset.sum_eq_single ((strAppendEquiv T T' r.1).1, ((strAppendEquiv T T' r.1).2, r.2))]
  · simp only [Matrix.submatrix_apply, Matrix.one_apply, id]
    rw [if_pos (by ext <;> simp), one_mul]
  · intro b _ hb
    rw [Matrix.submatrix_apply, Matrix.one_apply, if_neg, zero_mul]
    intro e
    apply hb
    obtain ⟨b1, b2, b3⟩ := b
    have e1 : (strAppendEquiv T T').symm (b1, b2) = r.1 := (congrArg Prod.fst e).symm
    have e2 : b3 = r.2 := (congrArg Prod.snd e).symm
    have e3 : (b1, b2) = strAppendEquiv T T' r.1 := by rw [← e1, Equiv.apply_symm_apply]
    rw [← e3, e2]
  · simp

end Lift

end SymPlGH.Paper.Section15Steps
