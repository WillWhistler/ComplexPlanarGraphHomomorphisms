module

public import SymPlGH.Paper.Section15StepsDoubledPlaceReturn
public import SymPlGH.Paper.Section15StepsDoubled
public import SymPlGH.Evaluation.Odd.Record.CellPin.CellPinClassPairs

@[expose] public section

attribute [local simp] Function.swap

/-!
# Lemma 15.61: the doubled wire at a place, `(V Vᵛ)^c = p_c 𝒩 ⊗ 𝖢` and `(Vᵛ V)^c = p_c 𝒩 ⊗ 𝖢̄`

At the matrices of the shores of a support pair, with lists of the coarse classes of both sides adjoined, let
`c = (𝔩, 𝔯)` be a place: a number `𝔩` of the left kind and a number `𝔯` of the right kind, at the distinguished
classes. Write `z_(ℐ,𝒥) = P_ℐ Q_𝒥` for the class-pair units (`fineClassPair`), the orthogonal projections with the sum
`1` of Lemma 15.61, and `𝖢 = ⊕ z_(ℐ,𝒥) End(V) z_(ℐ,𝒥)` (`doubledAlgebra`).

* `doubled_block_rows`, `doubled_block_cols`: the passages of the coarse classes of rows and of columns through
  `V Vᵛ` at their distinguished classes are `Σ_ℐ P_ℐ ⊗ P_ℐᵀ` and `Σ_𝒥 Q_𝒥 ⊗ Q_𝒥ᵀ`, read on the matrices `Y ↦ P_ℐ Y P_ℐ`
  and `Y ↦ Q_𝒥 Y Q_𝒥`; `dual_block_rows`, `dual_block_cols` the same through `Vᵛ V`, with the transposes on the other
  leg.
* `classPairSuper`, `classPairSuperBar`: `Σ_c z_c ⊗ z_cᵀ` and `Σ_c z_cᵀ ⊗ z_c`; the first reads on the matrices as
  `Y ↦ Σ_c z_c Y z_c` (`classPairSuper_mulVec`), an orthogonal projection whose fixed vectors are the matrices of `𝖢`,
  the second as `Y ↦ Σ_c z̄_c Y z̄_c`, fixing the entrywise conjugates of the matrices of `𝖢`.
* `doubledWire_at_place`: **Lemma 15.61, the doubled wire at a place**: the projection of the string `V Vᵛ` returning
  to the place is `L_{p_c} ⊗ Σ_c z_c ⊗ z_cᵀ`, so `(V Vᵛ)^c = p_c 𝒩 ⊗ 𝖢`; and that of `Vᵛ V` is
  `L_{p_c} ⊗ Σ_c z_cᵀ ⊗ z_c`, so `(Vᵛ V)^c = p_c 𝒩 ⊗ 𝖢̄`.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport]

section Super

variable (charts)

/-- **`Σ_c z_c ⊗ z_cᵀ`**, the class-pair units read on the matrices: `Y ↦ Σ_c z_c Y z_c`. -/
def classPairSuper : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ :=
  ∑ c, fineClassPair charts.right charts.left c ⊗ₖ (fineClassPair charts.right charts.left c)ᵀ

/-- **`Σ_c z_cᵀ ⊗ z_c`**, the class-pair units on the dual order of the legs. -/
def classPairSuperBar : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ :=
  ∑ c, (fineClassPair charts.right charts.left c)ᵀ ⊗ₖ fineClassPair charts.right charts.left c

/-- The vector of the entries of a matrix, `vec Y (i, j) = Y i j`. -/
def mat_vec (Y : Matrix (Fin q) (Fin q) ℂ) : Fin q × Fin q → ℂ := fun ij => Y ij.1 ij.2

theorem kronecker_mulVec_matVec (A B Y : Matrix (Fin q) (Fin q) ℂ) :
    (A ⊗ₖ B) *ᵥ mat_vec Y = mat_vec (A * Y * Bᵀ) := by
  funext ⟨i, j⟩
  simp only [mat_vec, mulVec, dotProduct, kroneckerMap_apply, Fintype.sum_prod_type, Matrix.mul_apply,
    transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  ring

theorem matVec_sum {ι : Type} (s : Finset ι) (Y : ι → Matrix (Fin q) (Fin q) ℂ) :
    mat_vec (∑ i ∈ s, Y i) = ∑ i ∈ s, mat_vec (Y i) := by
  funext ij
  simp only [mat_vec, Finset.sum_apply, Matrix.sum_apply]

theorem matVec_injective : Function.Injective (mat_vec (q := q)) := fun Y Y' h => by
  ext i j
  exact congrFun h (i, j)

/-- **`Σ_c z_c ⊗ z_cᵀ` reads on the matrices as `Y ↦ Σ_c z_c Y z_c`.** -/
theorem classPairSuper_mulVec (Y : Matrix (Fin q) (Fin q) ℂ) :
    classPairSuper charts *ᵥ mat_vec Y =
      mat_vec (∑ c, fineClassPair charts.right charts.left c * Y * fineClassPair charts.right charts.left c) := by
  rw [classPairSuper, Matrix.sum_mulVec, matVec_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [kronecker_mulVec_matVec, transpose_transpose]

/-- **`Σ_c z_cᵀ ⊗ z_c` reads on the matrices as `Y ↦ Σ_c z̄_c Y z̄_c`**, `z̄_c = z_cᵀ` the entrywise conjugate. -/
theorem classPairSuperBar_mulVec (Y : Matrix (Fin q) (Fin q) ℂ) :
    classPairSuperBar charts *ᵥ mat_vec Y =
      mat_vec (∑ c, (fineClassPair charts.right charts.left c)ᵀ * Y * (fineClassPair charts.right charts.left c)ᵀ) := by
  rw [classPairSuperBar, Matrix.sum_mulVec, matVec_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [kronecker_mulVec_matVec]

end Super

variable (M : pair.ShoreMatrices C finite charts)

include M in
theorem leftOuter_transpose (l : Fin (Fintype.card (Fin q) / pair.leftSupport.card)) :
    (fineLeftOuter charts.right charts.left l)ᵀ = fineLeftOuter charts.right charts.left l := by
  have hC := (pair.classRefinement M.hadamard charts).2.2.1
  ext x z
  rw [Matrix.transpose_apply, fineLeftOuter_apply hC, fineLeftOuter_apply hC]
  by_cases h : x = z
  · subst h; rfl
  · simp [h, Ne.symm h]

/-- **The passage of the coarse classes of rows through `V Vᵛ` at the distinguished class** is `Σ_ℐ P_ℐ ⊗ P_ℐᵀ`. -/
theorem doubled_block_rows :
    passageBlock ((M.L1.tensor M.Lv).pass false) charts.left.referenceClass charts.left.referenceClass =
      ∑ l, fineLeftOuter charts.right charts.left l ⊗ₖ (fineLeftOuter charts.right charts.left l)ᵀ := by
  erw [Carrier.passageBlock_tensor]
  refine Finset.sum_congr rfl fun l _ => ?_
  erw [M.Lv_mate false, M.L1_leftBlock_ref l]

/-- **The passage of the coarse classes of columns through `V Vᵛ` at the distinguished class** is
`Σ_𝒥 Q_𝒥 ⊗ Q_𝒥ᵀ`. -/
theorem doubled_block_cols :
    passageBlock ((M.L1.tensor M.Lv).pass true) charts.right.referenceClass charts.right.referenceClass =
      ∑ r, fineRightOuter charts.right charts.left r ⊗ₖ (fineRightOuter charts.right charts.left r)ᵀ := by
  obtain ⟨σ, hσ⟩ := M.exists_L1_rightBlock_ref
  erw [Carrier.passageBlock_tensor]
  have e : ∀ r : Fin (Fintype.card (Fin q) / pair.rightSupport.card),
      passageBlock (M.L1.pass true) r charts.right.referenceClass ⊗ₖ
        passageBlock (M.Lv.pass true) charts.right.referenceClass r =
      fineRightOuter charts.right charts.left (σ r) ⊗ₖ (fineRightOuter charts.right charts.left (σ r))ᵀ := by
    intro r
    erw [M.Lv_mate true, hσ r]
  refine (Finset.sum_congr rfl fun r _ => e r).trans ?_
  exact Equiv.sum_comp σ (fun r => fineRightOuter charts.right charts.left r ⊗ₖ
    (fineRightOuter charts.right charts.left r)ᵀ)

/-- **The passage of the coarse classes of rows through `Vᵛ V` at the distinguished class** is
`Σ_ℐ P_ℐᵀ ⊗ P_ℐ`. -/
theorem dual_block_rows :
    passageBlock ((M.Lv.tensor M.L1).pass false) charts.left.referenceClass charts.left.referenceClass =
      ∑ l, (fineLeftOuter charts.right charts.left l)ᵀ ⊗ₖ fineLeftOuter charts.right charts.left l := by
  obtain ⟨-, entL⟩ := pair.complexEntrance_of_cyclic C finite charts
  obtain ⟨σ, hσ⟩ := charts.left.exists_perm_passageBlock_ref_out charts.leftForm M.hadamard.transpose
    (fun k _ _ h => entL.pointBlock_offDiag k h)
  have hC := (pair.classRefinement M.hadamard charts).2.2.1
  erw [Carrier.passageBlock_tensor]
  have e : ∀ l : Fin (Fintype.card (Fin q) / pair.leftSupport.card),
      passageBlock (M.Lv.pass false) l charts.left.referenceClass ⊗ₖ
        passageBlock (M.L1.pass false) charts.left.referenceClass l =
      (fineLeftOuter charts.right charts.left (σ l))ᵀ ⊗ₖ fineLeftOuter charts.right charts.left (σ l) := by
    intro l
    have hL : passageBlock (M.L1.pass false) charts.left.referenceClass l =
        fineLeftOuter charts.right charts.left (σ l) := by
      erw [M.L1_leftBlock, hσ l, Matrix.diagonal_transpose]
      ext x z
      rw [fineLeftOuter_apply hC, Matrix.diagonal_apply]
      by_cases h : x = z
      · subst h; simp
      · simp [h]
    erw [M.Lv_mate false, hL]
  refine (Finset.sum_congr rfl fun l _ => e l).trans ?_
  exact Equiv.sum_comp σ (fun l => (fineLeftOuter charts.right charts.left l)ᵀ ⊗ₖ
    fineLeftOuter charts.right charts.left l)

/-- **The passage of the coarse classes of columns through `Vᵛ V` at the distinguished class** is
`Σ_𝒥 Q_𝒥ᵀ ⊗ Q_𝒥`. -/
theorem dual_block_cols :
    passageBlock ((M.Lv.tensor M.L1).pass true) charts.right.referenceClass charts.right.referenceClass =
      ∑ r, (fineRightOuter charts.right charts.left r)ᵀ ⊗ₖ fineRightOuter charts.right charts.left r := by
  have hD := (pair.classRefinement M.hadamard charts).2.2.2.1
  erw [Carrier.passageBlock_tensor]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hR : passageBlock (M.L1.pass true) charts.right.referenceClass r = fineRightOuter charts.right charts.left r := by
    erw [M.L1_rightBlock, charts.right.passageBlock_chargedPassage_ref_into charts.rightForm M.hadamard r,
      OddSupportPair.ShoreMatrices.transport_classDiag_eq_fineRightOuter hD]
  erw [M.Lv_mate true, hR]

include M in
theorem fineClassPair_eq_rev (l : Fin (Fintype.card (Fin q) / pair.leftSupport.card))
    (r : Fin (Fintype.card (Fin q) / pair.rightSupport.card)) :
    fineRightOuter charts.right charts.left r * fineLeftOuter charts.right charts.left l =
      fineClassPair charts.right charts.left (l, r) := by
  have hD := (pair.classRefinement M.hadamard charts).2.2.2.1
  rw [fineClassPair, fineLeftOuter_comm_rightOuter charts.right charts.left hD charts.rightForm]

/-- **Lemma 15.61, the doubled wire at a place**: with lists of the coarse classes of both sides adjoined, at a place
`c = (𝔩, 𝔯)` of the distinguished classes the projection of the string `V Vᵛ` returning to the place is
`L_{p_c} ⊗ Σ_c z_c ⊗ z_cᵀ`, and `Σ_c z_c ⊗ z_cᵀ` is the orthogonal projection onto the matrices of `𝖢`: so
`(V Vᵛ)^c = p_c 𝒩 ⊗ 𝖢`. The projection of `Vᵛ V` returning to the place is `L_{p_c} ⊗ Σ_c z_cᵀ ⊗ z_c`, the orthogonal
projection onto the entrywise conjugates of the matrices of `𝖢`: so `(Vᵛ V)^c = p_c 𝒩 ⊗ 𝖢̄`. -/
theorem doubledWire_at_place {N : ℕ} (sort : Fin N → Bool) (lnum rnum : Fin N) (hl : sort lnum = false)
    (hr : sort rnum = true) (a : (outerCodeFamily _ _ M.hL M.hR).X (sort lnum))
    (b : (outerCodeFamily _ _ M.hL M.hR).X (sort rnum)) (ha : HEq a charts.left.referenceClass)
    (hb : HEq b charts.right.referenceClass) :
    returnProj (outerCodeFamily _ _ M.hL M.hR) sort (M.L1.tensor M.Lv) (place _ sort lnum rnum a b) =
      listLeft (outerCodeFamily _ _ M.hL M.hR) sort (place _ sort lnum rnum a b) ⊗ₖ classPairSuper charts ∧
    returnProj (outerCodeFamily _ _ M.hL M.hR) sort (M.Lv.tensor M.L1) (place _ sort lnum rnum a b) =
      listLeft (outerCodeFamily _ _ M.hL M.hR) sort (place _ sort lnum rnum a b) ⊗ₖ classPairSuperBar charts ∧
    (classPairSuper charts)ᴴ = classPairSuper charts ∧
    classPairSuper charts * classPairSuper charts = classPairSuper charts ∧
    (∀ Y, classPairSuper charts *ᵥ mat_vec Y =
      mat_vec (∑ c, fineClassPair charts.right charts.left c * Y * fineClassPair charts.right charts.left c)) ∧
    (∀ Y, classPairSuper charts *ᵥ mat_vec Y = mat_vec Y ↔ Y ∈ Section15Steps.doubledAlgebra charts.right charts.left) ∧
    (∀ v, (∃ w, classPairSuper charts *ᵥ w = v) ↔
      ∃ Y ∈ Section15Steps.doubledAlgebra charts.right charts.left, v = mat_vec Y) ∧
    (∀ Y, classPairSuperBar charts *ᵥ mat_vec Y = mat_vec Y ↔
      Y.map star ∈ Section15Steps.doubledAlgebra charts.right charts.left) := by
  have hC := (pair.classRefinement M.hadamard charts).2.2.1
  have hD := (pair.classRefinement M.hadamard charts).2.2.2.1
  have hFh : ∀ c, (fineClassPair charts.right charts.left c)ᴴ = fineClassPair charts.right charts.left c :=
    fun c => fineClassPair_conjTranspose charts.right charts.left hC hD charts.rightForm c
  have hFm : ∀ c c', fineClassPair charts.right charts.left c * fineClassPair charts.right charts.left c' =
      if c = c' then fineClassPair charts.right charts.left c else 0 :=
    fun c c' => fineClassPair_mul charts.right charts.left hC hD charts.rightForm M.hadamard c c'
  have hPh : ∀ l, (fineLeftOuter charts.right charts.left l)ᴴ = fineLeftOuter charts.right charts.left l :=
    fun l => fineLeftOuter_conjTranspose charts.right charts.left hC l
  have hQh : ∀ r, (fineRightOuter charts.right charts.left r)ᴴ = fineRightOuter charts.right charts.left r :=
    fun r => fineRightOuter_conjTranspose charts.right charts.left r
  have hTh : ∀ X : Matrix (Fin q) (Fin q) ℂ, Xᴴ = X → (Xᵀ)ᴴ = Xᵀ := fun X hX => by
    ext i j
    have := congrFun (congrFun hX j) i
    simpa [conjTranspose_apply] using this
  -- the flips and the blocks at the two labels
  have keyL : ∀ (s : Bool) (_ : s = false) (x : (outerCodeFamily _ _ M.hL M.hR).X s),
      HEq x charts.left.referenceClass →
      (outerCodeFamily _ _ M.hL M.hR).PointFlips s x ∧
      passageBlock ((M.L1.tensor M.Lv).pass s) x x =
        ∑ l, fineLeftOuter charts.right charts.left l ⊗ₖ (fineLeftOuter charts.right charts.left l)ᵀ ∧
      passageBlock ((M.Lv.tensor M.L1).pass s) x x =
        ∑ l, (fineLeftOuter charts.right charts.left l)ᵀ ⊗ₖ fineLeftOuter charts.right charts.left l := by
    intro s hs x hx
    subst hs
    obtain rfl := eq_of_heq hx
    exact ⟨M.flipsL, doubled_block_rows M, dual_block_rows M⟩
  have keyR : ∀ (s : Bool) (_ : s = true) (x : (outerCodeFamily _ _ M.hL M.hR).X s),
      HEq x charts.right.referenceClass →
      (outerCodeFamily _ _ M.hL M.hR).PointFlips s x ∧
      passageBlock ((M.L1.tensor M.Lv).pass s) x x =
        ∑ r, fineRightOuter charts.right charts.left r ⊗ₖ (fineRightOuter charts.right charts.left r)ᵀ ∧
      passageBlock ((M.Lv.tensor M.L1).pass s) x x =
        ∑ r, (fineRightOuter charts.right charts.left r)ᵀ ⊗ₖ fineRightOuter charts.right charts.left r := by
    intro s hs x hx
    subst hs
    obtain rfl := eq_of_heq hx
    exact ⟨M.flipsR, doubled_block_cols M, dual_block_cols M⟩
  obtain ⟨fa, ba, ba'⟩ := keyL (sort lnum) hl a ha
  obtain ⟨fb, bb, bb'⟩ := keyR (sort rnum) hr b hb
  -- the products of the two blocks
  have e1 : (∑ r, fineRightOuter charts.right charts.left r ⊗ₖ (fineRightOuter charts.right charts.left r)ᵀ)ᴴ *
      (∑ l, fineLeftOuter charts.right charts.left l ⊗ₖ (fineLeftOuter charts.right charts.left l)ᵀ)ᴴ =
      classPairSuper charts := by
    simp only [conjTranspose_sum, conjTranspose_kronecker, hQh, hPh, hTh _ (hQh _), hTh _ (hPh _), Finset.sum_mul,
      Finset.mul_sum, ← Matrix.mul_kronecker_mul, ← Matrix.transpose_mul]
    rw [classPairSuper, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun r _ => ?_
    rw [fineClassPair_eq_rev M l r]
    rfl
  have e2 : (∑ r, (fineRightOuter charts.right charts.left r)ᵀ ⊗ₖ fineRightOuter charts.right charts.left r)ᴴ *
      (∑ l, (fineLeftOuter charts.right charts.left l)ᵀ ⊗ₖ fineLeftOuter charts.right charts.left l)ᴴ =
      classPairSuperBar charts := by
    simp only [conjTranspose_sum, conjTranspose_kronecker, hQh, hPh, hTh _ (hQh _), hTh _ (hPh _), Finset.sum_mul,
      Finset.mul_sum, ← Matrix.mul_kronecker_mul, ← Matrix.transpose_mul]
    rw [classPairSuperBar, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun r _ => ?_
    rw [fineClassPair_eq_rev M l r]
    rfl
  have hfix : ∀ Y, classPairSuper charts *ᵥ mat_vec Y = mat_vec Y ↔
      Y ∈ Section15Steps.doubledAlgebra charts.right charts.left := by
    intro Y
    rw [classPairSuper_mulVec]
    exact ⟨fun h => matVec_injective h, fun h => congrArg mat_vec h⟩
  refine ⟨?_, ?_, ?_, ?_, classPairSuper_mulVec charts, hfix, ?_, ?_⟩
  · rw [returnProj_place₂ sort _ lnum rnum a b fa fb, bb, ba, e1]
  · rw [returnProj_place₂ sort _ lnum rnum a b fa fb, bb', ba', e2]
  · simp only [classPairSuper, conjTranspose_sum, conjTranspose_kronecker, hFh, hTh _ (hFh _)]
  · simp only [classPairSuper, Finset.sum_mul, Finset.mul_sum, ← Matrix.mul_kronecker_mul, ← Matrix.transpose_mul]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_eq_single c]
    · rw [hFm c c, if_pos rfl]
    · intro c' _ hc'
      rw [hFm c c', hFm c' c, if_neg (Ne.symm hc'), if_neg hc', Matrix.zero_kronecker]
    · simp
  · intro v
    constructor
    · rintro ⟨w, rfl⟩
      refine ⟨∑ c, fineClassPair charts.right charts.left c * Matrix.of (fun i j => w (i, j)) *
        fineClassPair charts.right charts.left c, ?_, ?_⟩
      · change ∑ c, fineClassPair charts.right charts.left c * (∑ c', fineClassPair charts.right charts.left c' *
          Matrix.of (fun i j => w (i, j)) * fineClassPair charts.right charts.left c') *
            fineClassPair charts.right charts.left c = _
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_eq_single c]
        · rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hFm c c, if_pos rfl, Matrix.mul_assoc, hFm c c, if_pos rfl]
        · intro c' _ hc'
          rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hFm c c', if_neg (Ne.symm hc'), Matrix.zero_mul,
            Matrix.zero_mul, Matrix.zero_mul]
        · simp
      · have : w = mat_vec (Matrix.of fun i j => w (i, j)) := by funext ⟨i, j⟩; rfl
        conv_lhs => rw [this]
        rw [classPairSuper_mulVec]
    · rintro ⟨Y, hY, rfl⟩
      exact ⟨mat_vec Y, (hfix Y).mpr hY⟩
  · intro Y
    have hT : ∀ c, (fineClassPair charts.right charts.left c)ᵀ = (fineClassPair charts.right charts.left c).map star :=
      fun c => by
        ext i j
        have := congrFun (congrFun (hFh c) j) i
        simp only [conjTranspose_apply] at this
        simp only [transpose_apply, Matrix.map_apply, ← this]
    have hstar : ∀ A B : Matrix (Fin q) (Fin q) ℂ, (A * B).map star = A.map star * B.map star := fun A B => by
      ext i j
      simp only [Matrix.map_apply, Matrix.mul_apply, star_sum, star_mul']
    have hss : ∀ A : Matrix (Fin q) (Fin q) ℂ, (A.map star).map star = A := fun A => by
      ext i j; simp
    have hsum : ∀ X : Fin (Fintype.card (Fin q) / pair.leftSupport.card) × Fin (Fintype.card (Fin q) / pair.rightSupport.card) → Matrix (Fin q) (Fin q) ℂ, (∑ c, X c).map star = ∑ c, (X c).map star := fun X => by
      ext i j
      simp only [Matrix.map_apply, Matrix.sum_apply, star_sum]
    have hconj : ∑ c, (fineClassPair charts.right charts.left c)ᵀ * Y * (fineClassPair charts.right charts.left c)ᵀ =
        (∑ c, fineClassPair charts.right charts.left c * Y.map star * fineClassPair charts.right charts.left c).map
          star := by
      rw [hsum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [hT c, hstar, hstar, hss]
    rw [classPairSuperBar_mulVec, hconj]
    change _ ↔ ∑ c, fineClassPair charts.right charts.left c * Y.map star * fineClassPair charts.right charts.left c =
      Y.map star
    constructor
    · intro h
      have h' := congrArg (fun Z : Matrix (Fin q) (Fin q) ℂ => Z.map star) (matVec_injective h)
      simpa only [hss] using h'
    · intro h
      rw [h, hss]


/-- **Lemma 15.61, the doubled wire at a place, with the numbering adjoined**: restricted to the numberings (the
orthonormal coordinates `ι` of the regular range of a slot resolution), the projections of the strings `V Vᵛ` and
`Vᵛ V` returning to the place are `ι^* L_{p_c} ι ⊗ Σ_c z_c ⊗ z_cᵀ` and `ι^* L_{p_c} ι ⊗ Σ_c z_cᵀ ⊗ z_c`. -/
theorem doubledWire_at_place_numbering {n : ℕ} (sort : Fin (n + 2) → Bool) {k : ℕ}
    (R : (outerCodeFamily _ _ M.hL M.hR).SlotResolution sort k) (lnum rnum : Fin (n + 2))
    (hl : sort lnum = false) (hr : sort rnum = true) (a : (outerCodeFamily _ _ M.hL M.hR).X (sort lnum))
    (b : (outerCodeFamily _ _ M.hL M.hR).X (sort rnum)) (ha : HEq a charts.left.referenceClass)
    (hb : HEq b charts.right.referenceClass) :
    (R.ιᴴ ⊗ₖ (1 : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ)) *
        returnProj (outerCodeFamily _ _ M.hL M.hR) sort (M.L1.tensor M.Lv) (place _ sort lnum rnum a b) *
        (R.ι ⊗ₖ (1 : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ)) =
      (R.ιᴴ * listLeft (outerCodeFamily _ _ M.hL M.hR) sort (place _ sort lnum rnum a b) * R.ι) ⊗ₖ
        classPairSuper charts ∧
    (R.ιᴴ ⊗ₖ (1 : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ)) *
        returnProj (outerCodeFamily _ _ M.hL M.hR) sort (M.Lv.tensor M.L1) (place _ sort lnum rnum a b) *
        (R.ι ⊗ₖ (1 : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ)) =
      (R.ιᴴ * listLeft (outerCodeFamily _ _ M.hL M.hR) sort (place _ sort lnum rnum a b) * R.ι) ⊗ₖ
        classPairSuperBar charts := by
  obtain ⟨h1, h2, -⟩ := doubledWire_at_place M sort lnum rnum hl hr a b ha hb
  rw [h1, h2, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one]
  exact ⟨rfl, rfl⟩

end SymPlGH.Paper.Section15Steps
