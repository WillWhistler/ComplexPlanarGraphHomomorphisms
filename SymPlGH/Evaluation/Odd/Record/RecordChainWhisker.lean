module

public import SymPlGH.Evaluation.Odd.Record.RecordChainCable
public import SymPlGH.Evaluation.Odd.Fine.OpenedBimodule

/-!
# Products of tensored maps of openings, a passage passing a copy, and values at the unit (Lemma 13.19)

Lemma 13.19 (the passage of the frame through a carrier, moving `γ_i(d)` from the left to the right of
`Y`), Lemma 13.25 (the tensor rule: the second branch carried past the first word by its passage); Lemma 15.17
(the copy `(γ_i ⊗ 1)(m^* η)` of the centre).

* `openWhiskerRight_mul`, `openWhiskerLeft_mul`: tensoring with an identity on the right, and on the left through a
  unitary passage, is multiplicative; both are linear.
* `leftLin_one_kronecker`, `leftLin_submatrix_prodMap`: maps of words beside the reference, and reindexings of the
  words, commute with the left multiplications.
* `besideSwap`, `swapShape`: maps of the opening of a letter read from the letter after a word to the letter before
  it; `besideSwap_mul_openWhiskerRight`, `openWhiskerLeft_mul_besideSwap`; `sum_swapShape_coproduct`: moving the two
  legs of `v` through a letter, the first by right multiplications and the second by blocks of a passage through
  which `v` passes, is the opened first leg beside the unmoved second.
* `RefChain.realizeMat_one_kronecker`, `RefChain.realizeMat_submatrix_prodMap`, `RefChain.realizeMat_sum`: the
  realization along a column chain keeps maps of words beside the reference, reindexings and sums;
  `RefChain.realizeMat_mul_whiskerRight_copy`: a realized map moving columns past a letter as a passage of a code passes
  the realized copy `r ∑_{h,h'} v(h,h') real(col h') (R_h ⊗ 1)`.
* `RecordDatum.map_atUnit_otensor_oid`, `RecordDatum.map_atUnit_oid_otensor`: the tensor products with the identity of
  a word, read in `ℂ` at the unit; `RecordDatum.ocomp_otensor_oid_single`: a left-linear passage through a letter
  passes a state, `P (A ⊗ 1) = 1 ⊗ A`, when its matrix at the unit does.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix SymPlGH.CopyPartition
open scoped Kronecker

variable {X : Type} [Fintype X] [DecidableEq X] {Y Z W T : Type} [Fintype Y] [DecidableEq Y] [Fintype Z]
  [DecidableEq Z] [Fintype W] [DecidableEq W] [Fintype T] [DecidableEq T]

/-- Tensoring on the right with an identity is the Kronecker product with the identity, reassociated. -/
theorem openWhiskerRight_eq_kronecker (f : Matrix (X × Z) (X × Y) ℂ) :
    openWhiskerRight T f =
      (f ⊗ₖ (1 : Matrix T T ℂ)).submatrix (Equiv.prodAssoc X Z T).symm (Equiv.prodAssoc X Y T).symm := by
  ext ⟨x, z, t⟩ ⟨x', y, t'⟩
  simp [openWhiskerRight, Matrix.kroneckerMap_apply, Matrix.one_apply]

/-- **Tensoring on the right with an identity is multiplicative.** -/
theorem openWhiskerRight_mul (f : Matrix (X × Z) (X × Y) ℂ) (g : Matrix (X × W) (X × Z) ℂ) :
    openWhiskerRight T (g * f) = openWhiskerRight T g * openWhiskerRight T f := by
  rw [openWhiskerRight_eq_kronecker, openWhiskerRight_eq_kronecker, openWhiskerRight_eq_kronecker,
    Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, Matrix.one_mul]

/-- The open right whiskering commutes with scalar multiplication. -/
theorem openWhiskerRight_smul (c : ℂ) (f : Matrix (X × Z) (X × Y) ℂ) :
    openWhiskerRight T (c • f) = c • openWhiskerRight T f := by
  ext p q
  simp only [openWhiskerRight, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, mul_assoc]

/-- The open right whiskering commutes with finite sums. -/
theorem openWhiskerRight_sum {ι : Type} (s : Finset ι) (f : ι → Matrix (X × Z) (X × Y) ℂ) :
    openWhiskerRight T (∑ i ∈ s, f i) = ∑ i ∈ s, openWhiskerRight T (f i) := by
  ext p q
  simp only [openWhiskerRight, Matrix.of_apply, Matrix.sum_apply, Finset.sum_mul]

/-- The passage of the reference through the first carrier of a pair is the Kronecker product of the passage with the
identity, reassociated. -/
theorem passFirstC_eq_kronecker (c : Matrix (T × X) (X × T) ℂ) :
    passFirstC c Y = (c ⊗ₖ (1 : Matrix Y Y ℂ)).submatrix (Equiv.prodAssoc T X Y).symm (Equiv.prodAssoc X T Y).symm := by
  ext ⟨t, x, y⟩ ⟨x', t', y'⟩
  simp [passFirstC, Matrix.kroneckerMap_apply, Matrix.one_apply]

/-- The passage of the reference through the first carrier of a pair is coisometric with the passage. -/
theorem passFirstC_mul_conjTranspose {c : Matrix (T × X) (X × T) ℂ} (hc : c * cᴴ = 1) :
    passFirstC c Y * (passFirstC c Y)ᴴ = 1 := by
  rw [passFirstC_eq_kronecker, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
    Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, hc, Matrix.one_mul,
    Matrix.one_kronecker_one, Matrix.submatrix_one_equiv]

/-- **Tensoring on the left with an identity through a unitary passage is multiplicative.** -/
theorem openWhiskerLeft_mul {c : Matrix (T × X) (X × T) ℂ} (hc : c * cᴴ = 1) (f : Matrix (X × Z) (X × Y) ℂ)
    (g : Matrix (X × W) (X × Z) ℂ) : openWhiskerLeft c (g * f) = openWhiskerLeft c g * openWhiskerLeft c f := by
  unfold openWhiskerLeft
  rw [← onSecondC_mul]
  have h := passFirstC_mul_conjTranspose (Y := Z) hc
  calc (passFirstC c W)ᴴ * (onSecondC T g * onSecondC T f) * passFirstC c Y
      = (passFirstC c W)ᴴ * onSecondC T g * (passFirstC c Z * (passFirstC c Z)ᴴ) * onSecondC T f *
          passFirstC c Y := by rw [h]; simp only [Matrix.mul_one, Matrix.mul_assoc]
    _ = _ := by simp only [Matrix.mul_assoc]

/-- The open left whiskering commutes with scalar multiplication. -/
theorem openWhiskerLeft_smul (c : Matrix (T × X) (X × T) ℂ) (a : ℂ) (g : Matrix (X × Z) (X × Y) ℂ) :
    openWhiskerLeft c (a • g) = a • openWhiskerLeft c g := by
  unfold openWhiskerLeft
  have e : onSecondC T (a • g) = a • onSecondC T g := by
    ext p q
    simp only [onSecondC, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, mul_ite, mul_zero]
  rw [e, Matrix.mul_smul, Matrix.smul_mul]

/-- The open left whiskering commutes with finite sums. -/
theorem openWhiskerLeft_sum (c : Matrix (T × X) (X × T) ℂ) {ι : Type} (s : Finset ι)
    (g : ι → Matrix (X × Z) (X × Y) ℂ) : openWhiskerLeft c (∑ i ∈ s, g i) = ∑ i ∈ s, openWhiskerLeft c (g i) := by
  unfold openWhiskerLeft
  have e : onSecondC T (∑ i ∈ s, g i) = ∑ i ∈ s, onSecondC T (g i) := by
    ext p q
    simp only [onSecondC, Matrix.of_apply, Matrix.sum_apply]
    split_ifs <;> simp
  rw [e, Matrix.mul_sum, Matrix.sum_mul]

/-- **A map of words beside the reference commutes with the left multiplications.** -/
theorem leftLin_one_kronecker (m : Matrix X (X × X) ℂ) (M : Matrix Z Y ℂ) :
    LeftLin m ((1 : Matrix X X ℂ) ⊗ₖ M) := by
  intro a
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul,
    Matrix.mul_one]

omit [Fintype Y] [Fintype Z] in
/-- Entries of `M (L ⊗ 1)` are sums of entries of `M` against those of `L`. -/
theorem mul_kronecker_one_apply [Fintype Y] {P : Type} (M : Matrix P (X × Y) ℂ) (L : Matrix X X ℂ) (p : P) (x : X)
    (y : Y) : (M * (L ⊗ₖ (1 : Matrix Y Y ℂ))) p (x, y) = ∑ x₂, M p (x₂, y) * L x₂ x := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

omit [Fintype Y] [Fintype Z] in
/-- Entries of `(L ⊗ 1) M` are sums of entries of `L` against those of `M`. -/
theorem kronecker_one_mul_apply [Fintype Z] {P : Type} (M : Matrix (X × Z) P ℂ) (L : Matrix X X ℂ) (x : X) (z : Z)
    (q : P) : ((L ⊗ₖ (1 : Matrix Z Z ℂ)) * M) (x, z) q = ∑ x₂, L x x₂ * M (x₂, z) q := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite,
    mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- **Reindexing the words keeps the commutation with the left multiplications.** -/
theorem leftLin_submatrix_prodMap {m : Matrix X (X × X) ℂ} {Y' Z' : Type} [Fintype Y'] [DecidableEq Y']
    [Fintype Z'] [DecidableEq Z'] {f : Matrix (X × Z) (X × Y) ℂ} (hf : LeftLin m f) (ez : Z' → Z) (ey : Y' → Y) :
    LeftLin m (f.submatrix (Prod.map id ez) (Prod.map id ey)) := by
  intro a
  ext ⟨x, z⟩ ⟨x', y⟩
  have e := congrFun (congrFun (hf a) (x, ez z)) (x', ey y)
  rw [mul_kronecker_one_apply, kronecker_one_mul_apply] at e
  rw [mul_kronecker_one_apply, kronecker_one_mul_apply]
  simpa only [Matrix.submatrix_apply, Prod.map, id] using e

variable (X) in
/-- A map of a carrier beside the reference, from the carrier after a word to the carrier before it. -/
def besideSwap (W : Type) (M : Matrix T T ℂ) : Matrix (X × (T × W)) (X × (W × T)) ℂ :=
  (1 : Matrix X X ℂ) ⊗ₖ Matrix.of fun p q => M p.1 q.2

/-- The swap beside a factor is left linear for every product. -/
theorem leftLin_besideSwap (m : Matrix X (X × X) ℂ) (M : Matrix T T ℂ) : LeftLin m (besideSwap X W M) :=
  leftLin_one_kronecker m _

/-- A map of the opening of a carrier, read from the carrier after a word to the carrier before it. -/
def swapShape (W : Type) (Q : Matrix (X × T) (X × T) ℂ) : Matrix (X × (T × W)) (X × (W × T)) ℂ :=
  Matrix.of fun p q => Q (p.1, p.2.1) (q.1, q.2.2)

omit [Fintype T] in
/-- The swap shape is additive. -/
theorem swapShape_add (Q Q' : Matrix (X × T) (X × T) ℂ) :
    swapShape W (Q + Q') = swapShape W Q + swapShape W Q' := by
  ext p q
  simp [swapShape]

omit [Fintype T] in
/-- The swap shape commutes with scalar multiplication. -/
theorem swapShape_smul (a : ℂ) (Q : Matrix (X × T) (X × T) ℂ) : swapShape W (a • Q) = a • swapShape W Q := by
  ext p q
  simp [swapShape]

omit [Fintype T] in
/-- The swap shape commutes with finite sums. -/
theorem swapShape_sum {ι : Type} (s : Finset ι) (Q : ι → Matrix (X × T) (X × T) ℂ) :
    swapShape W (∑ i ∈ s, Q i) = ∑ i ∈ s, swapShape W (Q i) := by
  ext p q
  simp [swapShape, Matrix.sum_apply]

/-- **A map of the carrier beside the reference after a right multiplication tensored with the identity.** -/
theorem besideSwap_mul_openWhiskerRight (M : Matrix T T ℂ) (Rm : Matrix X X ℂ) :
    besideSwap X W M * openWhiskerRight T (Rm ⊗ₖ (1 : Matrix W W ℂ)) = swapShape W (Rm ⊗ₖ M) := by
  ext ⟨x, t', w⟩ ⟨x', w', t⟩
  simp only [besideSwap, swapShape, openWhiskerRight, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_one,
    mul_zero]
  rw [Finset.sum_eq_single x (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  simp only [ite_true]
  rw [Finset.sum_eq_single w' (fun b _ hb => by simp [hb]) (by simp)]
  rw [Finset.sum_eq_single t (fun b _ hb => by simp [hb]) (by simp)]
  simp [mul_comm]

omit [Fintype T] in
/-- Entries of `M` times the swap beside the identity sum `M` over the swapped index. -/
theorem mul_besideSwap_one_apply [Fintype T] {P : Type} (M : Matrix P (X × (T × W)) ℂ) (p : P) (x' : X) (w' : W)
    (t'' : T) : (M * besideSwap X W (1 : Matrix T T ℂ)) p (x', (w', t'')) = ∑ y, M p (x', (t'', y)) := by
  simp only [besideSwap, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Matrix.of_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single x' (fun b _ hb => by simp [hb]) (by simp)]
  simp only [ite_true]
  rw [Finset.sum_eq_single t'' (fun b _ hb => by simp [hb]) (by simp)]
  simp

/-- **A right multiplication tensored on the left through a passage, read from the carrier after a word to the
carrier before it**: the opened right multiplication `cᴴ (1 ⊗ R) c`. -/
theorem openWhiskerLeft_mul_besideSwap (c : Matrix (T × X) (X × T) ℂ) (Rm : Matrix X X ℂ) :
    openWhiskerLeft c (Rm ⊗ₖ (1 : Matrix W W ℂ)) * besideSwap X W (1 : Matrix T T ℂ) =
      swapShape W (cᴴ * ((1 : Matrix T T ℂ) ⊗ₖ Rm) * c) := by
  ext ⟨r, t', z⟩ ⟨x', w', t''⟩
  rw [mul_besideSwap_one_apply]
  simp only [openWhiskerLeft_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero,
    ite_mul, zero_mul]
  rw [Finset.sum_eq_single z (fun w _ hw => by simp [Ne.symm hw]) (by simp)]
  simp only [ite_true]
  calc ∑ y, ∑ x_1, ∑ x_2, star (c (y, x_1) (r, t')) * Rm x_1 x_2 * c (y, x_2) (x', t'')
    _ = _ := by
        simp only [swapShape, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.conjTranspose_apply,
          Matrix.kroneckerMap_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_zero, Finset.sum_mul]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x_1 _ => ?_
        rw [Finset.sum_eq_single y (fun b _ hb => by simp [hb]) (by simp)]
        simp

/-- **The coproduct of the unit moved through a carrier on its two legs, in the opened coordinates**: if each right
multiplication `R_h ⊗ 1` is the sum over `h'` of the opened right multiplications `O_{h'}` after the blocks `P_{h' h}`
of a passage through which `v` passes (`∑_{h,h'} v(h,h') P_{h₁ h} P_{h₂ h'} = v(h₁,h₂) 1`), then moving the first leg
by `R` and the second by the blocks is the opened first leg beside the unmoved second. -/
theorem sum_swapShape_coproduct {H P : Type} [Fintype H] [Fintype P]
    (O : H → Matrix (X × T) (X × T) ℂ) (Rm : H → Matrix X X ℂ) (pb : H → H → Matrix T T ℂ) (v : H → H → ℂ)
    (Xc : H → Matrix P (X × (T × W)) ℂ)
    (hR : ∀ h, Rm h ⊗ₖ (1 : Matrix T T ℂ) = ∑ h', O h' * ((1 : Matrix X X ℂ) ⊗ₖ pb h' h))
    (hv : ∀ h₁ h₂, ∑ h, ∑ h', v h h' • (pb h₁ h * pb h₂ h') = v h₁ h₂ • (1 : Matrix T T ℂ)) :
    ∑ h, ∑ h', v h h' • ∑ a, Xc a * swapShape W (Rm h ⊗ₖ pb a h') =
      ∑ h, ∑ h', v h h' • (Xc h' * swapShape W (O h)) := by
  let F : H → H → Matrix T T ℂ →ₗ[ℂ] Matrix P (X × (W × T)) ℂ := fun a h₁ =>
    { toFun := fun Mt => Xc a * swapShape W (O h₁ * ((1 : Matrix X X ℂ) ⊗ₖ Mt))
      map_add' := fun M₁ M₂ => by
        rw [Matrix.kronecker_add, Matrix.mul_add, swapShape_add, Matrix.mul_add]
      map_smul' := fun c M₁ => by
        rw [Matrix.kronecker_smul, Matrix.mul_smul, swapShape_smul, Matrix.mul_smul, RingHom.id_apply] }
  have hsplit : ∀ h a h', Rm h ⊗ₖ pb a h' = ∑ h₁, O h₁ * ((1 : Matrix X X ℂ) ⊗ₖ (pb h₁ h * pb a h')) := by
    intro h a h'
    have e : Rm h ⊗ₖ pb a h' = (Rm h ⊗ₖ (1 : Matrix T T ℂ)) * ((1 : Matrix X X ℂ) ⊗ₖ pb a h') := by
      rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
    rw [e, hR, Finset.sum_mul]
    refine Finset.sum_congr rfl fun h₁ _ => ?_
    rw [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  have hL : ∑ h, ∑ h', v h h' • ∑ a, Xc a * swapShape W (Rm h ⊗ₖ pb a h') =
      ∑ a, ∑ h₁, F a h₁ (∑ h, ∑ h', v h h' • (pb h₁ h * pb a h')) := by
    simp only [map_sum, map_smul]
    simp only [hsplit, swapShape_sum, Matrix.mul_sum, Finset.smul_sum]
    refine (Finset.sum_congr rfl fun h _ => Finset.sum_comm).trans ?_
    refine Finset.sum_comm.trans ?_
    refine (Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun h _ => Finset.sum_comm).trans ?_
    refine (Finset.sum_congr rfl fun a _ => Finset.sum_comm).trans ?_
    rfl
  rw [hL]
  simp only [hv, map_smul]
  have hF : ∀ a h₁, F a h₁ 1 = Xc a * swapShape W (O h₁) := fun a h₁ => by
    show Xc a * swapShape W (O h₁ * ((1 : Matrix X X ℂ) ⊗ₖ (1 : Matrix T T ℂ))) = _
    rw [Matrix.one_kronecker_one, Matrix.mul_one]
  simp only [hF]
  exact Finset.sum_comm

namespace RefChain

open SymPlGH.Evaluation.Frames

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ} {k : ℕ}
  {R : F.SlotResolution sort k} {k' : ℕ} {m' : Matrix (Fin k') (Fin k' × Fin k') ℂ} {η' : Matrix (Fin k') Unit ℂ}
  (C : RefChain R m' η')

/-- **A map of words beside the reference is realized as itself.** -/
theorem realizeMat_one_kronecker (M : Matrix Z Y ℂ) :
    C.realizeMat ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ M) = (1 : Matrix (Fin k') (Fin k') ℂ) ⊗ₖ M := by
  ext ⟨i, z⟩ ⟨j, y⟩
  have hb : fcol R.unitCol ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ M) z y = M z y • R.unitCol := by
    ext x u
    simp [fcol, blockAt, Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, mul_comm]
  rw [realizeMat, indMat_apply, hb, Matrix.mul_smul, C.unit, frobRight_smul, frobRight_unit C.laws]
  simp [Matrix.kroneckerMap_apply, Matrix.one_apply, mul_comm]

omit [Fintype Y] [Fintype Z] [DecidableEq Z] in
/-- The column of a sum is the sum of the columns. -/
theorem fcol_add [Fintype Y] (η : Matrix X Unit ℂ) (f g : Matrix (X × Z) (X × Y) ℂ) (z : Z) (y : Y) :
    fcol η (f + g) z y = fcol η f z y + fcol η g z y := by
  ext x u
  simp [fcol, blockAt, Matrix.mul_apply, add_mul, Finset.sum_add_distrib]

/-- **The realization is additive.** -/
theorem realizeMat_add (f g : Matrix (Fin k × Z) (Fin k × Y) ℂ) :
    C.realizeMat (f + g) = C.realizeMat f + C.realizeMat g := by
  ext ⟨i, z⟩ ⟨j, y⟩
  rw [Matrix.add_apply, realizeMat, realizeMat, realizeMat, indMat_apply, indMat_apply, indMat_apply, fcol_add,
    Matrix.mul_add, frobRight_add, Matrix.add_apply]

/-- The realisation of zero is zero. -/
theorem realizeMat_zero : C.realizeMat (0 : Matrix (Fin k × Z) (Fin k × Y) ℂ) = 0 := by
  have h := C.realizeMat_add (0 : Matrix (Fin k × Z) (Fin k × Y) ℂ) 0
  rw [add_zero] at h
  exact left_eq_add.mp h

/-- **The realization takes sums to sums.** -/
theorem realizeMat_sum {ι : Type} (s : Finset ι) (f : ι → Matrix (Fin k × Z) (Fin k × Y) ℂ) :
    C.realizeMat (∑ i ∈ s, f i) = ∑ i ∈ s, C.realizeMat (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, realizeMat_zero]
  | insert j s hj ih => rw [Finset.sum_insert hj, Finset.sum_insert hj, realizeMat_add, ih]

/-- **Reindexing the words commutes with the realization.** -/
theorem realizeMat_submatrix_prodMap {Y' Z' : Type} [Fintype Y'] [DecidableEq Y'] [Fintype Z'] [DecidableEq Z']
    (f : Matrix (Fin k × Z) (Fin k × Y) ℂ) (ez : Z' → Z) (ey : Y' → Y) :
    C.realizeMat (f.submatrix (Prod.map id ez) (Prod.map id ey)) =
      (C.realizeMat f).submatrix (Prod.map id ez) (Prod.map id ey) := by
  ext ⟨i, z⟩ ⟨j, y⟩
  have hb : fcol R.unitCol (f.submatrix (Prod.map id ez) (Prod.map id ey)) z y = fcol R.unitCol f (ez z) (ey y) := by
    ext x u
    simp [fcol, blockAt, Matrix.mul_apply]
  rw [realizeMat, realizeMat, Matrix.submatrix_apply, indMat_apply, hb]
  exact (indMat_apply _ _ _ _ _ _ _ _).symm

/-- **A map of a carrier beside the reference is realized as itself.** -/
theorem realizeMat_besideSwap {T W : Type} [Fintype T] [DecidableEq T] [Fintype W] [DecidableEq W]
    (M : Matrix T T ℂ) : C.realizeMat (besideSwap (Fin k) W M) = besideSwap (Fin k') W M :=
  C.realizeMat_one_kronecker _

variable {T W Wu : Type} [Fintype T] [DecidableEq T] [Fintype W] [DecidableEq W] [Fintype Wu] [DecidableEq Wu]

/-- **A realized passage of a word through a letter passes a realized copy** (Lemmas 15.17 and 13.19): for a map `P` of
openings moving the columns `col a` past a letter `T` by the blocks `P_{a' a}` of a passage through which `v` passes,
and right multiplications `R_h` moving past the letter by the same blocks through the realized passage `c'`, the
realization of `P` after the copy `r ∑_{h,h'} v(h,h') real(col h') (R_h ⊗ 1)` tensored with the letter is the copy
tensored on the left with the letter through `c'`. -/
theorem realizeMat_mul_whiskerRight_copy {H : Type} [Fintype H]
    (P : Matrix (Fin k × (T × Wu)) (Fin k × (Wu × T)) ℂ) (hPl : LeftLin (F.compMulOf sort R.ι) P)
    (col : H → Matrix (Fin k × Wu) (Fin k × W) ℂ) (hcl : ∀ a, LeftLin (F.compMulOf sort R.ι) (col a))
    {cT : Matrix (T × Fin k) (Fin k × T) ℂ} {c' : Matrix (T × Fin k') (Fin k' × T) ℂ}
    (htie : c' * (C.K ⊗ₖ (1 : Matrix T T ℂ)) = ((1 : Matrix T T ℂ) ⊗ₖ C.K) * cT) (hc : cT * cTᴴ = 1)
    (hcu : c'ᴴ * c' = 1) (hcu' : c' * c'ᴴ = 1)
    (hG : ∀ a, LeftLin (F.compMulOf sort R.ι) (openWhiskerLeft cT (col a)))
    (hN : ∀ a, LeftLin m' (openWhiskerLeft c' (C.realizeMat (col a))))
    (pb : H → H → Matrix T T ℂ)
    (hT : ∀ a, P * openWhiskerRight T (col a) =
      ∑ a', openWhiskerLeft cT (col a') * besideSwap (Fin k) W (pb a' a))
    (Rm : H → Matrix (Fin k') (Fin k') ℂ)
    (hR : ∀ h, Rm h ⊗ₖ (1 : Matrix T T ℂ) =
      ∑ h', c'ᴴ * ((1 : Matrix T T ℂ) ⊗ₖ Rm h') * c' * ((1 : Matrix (Fin k') (Fin k') ℂ) ⊗ₖ pb h' h))
    (v : H → H → ℂ) (hv : ∀ h₁ h₂, ∑ h, ∑ h', v h h' • (pb h₁ h * pb h₂ h') = v h₁ h₂ • (1 : Matrix T T ℂ))
    (root : ℂ) :
    C.realizeMat P * openWhiskerRight T
        (root • ∑ h, ∑ h', v h h' • (C.realizeMat (col h') * (Rm h ⊗ₖ (1 : Matrix W W ℂ)))) =
      openWhiskerLeft c' (root • ∑ h, ∑ h', v h h' • (C.realizeMat (col h') * (Rm h ⊗ₖ (1 : Matrix W W ℂ)))) *
        besideSwap (Fin k') W (1 : Matrix T T ℂ) := by
  have hL : ∀ h h', C.realizeMat P * openWhiskerRight T (C.realizeMat (col h') * (Rm h ⊗ₖ (1 : Matrix W W ℂ))) =
      ∑ a, openWhiskerLeft c' (C.realizeMat (col a)) * swapShape W (Rm h ⊗ₖ pb a h') := by
    intro h h'
    rw [openWhiskerRight_mul, ← Matrix.mul_assoc, ← C.realizeMat_whiskerRight,
      ← C.realizeMat_mul (leftLin_openWhiskerRight (hcl h')) hPl, hT h', C.realizeMat_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [C.realizeMat_mul (leftLin_besideSwap _ _) (hG a), C.realizeMat_besideSwap,
      C.realizeMat_whiskerLeft htie hc hcu (hcl a) (hG a) (hN a), Matrix.mul_assoc, besideSwap_mul_openWhiskerRight]
  have hRt : ∀ h h', openWhiskerLeft c' (C.realizeMat (col h') * (Rm h ⊗ₖ (1 : Matrix W W ℂ))) *
      besideSwap (Fin k') W (1 : Matrix T T ℂ) =
      openWhiskerLeft c' (C.realizeMat (col h')) * swapShape W (c'ᴴ * ((1 : Matrix T T ℂ) ⊗ₖ Rm h) * c') := by
    intro h h'
    rw [openWhiskerLeft_mul hcu', Matrix.mul_assoc]
    exact congrArg (openWhiskerLeft c' (C.realizeMat (col h')) * ·) (openWhiskerLeft_mul_besideSwap c' (Rm h))
  rw [openWhiskerRight_smul, Matrix.mul_smul, openWhiskerLeft_smul, Matrix.smul_mul]
  congr 1
  simp only [openWhiskerRight_sum, openWhiskerLeft_sum, Matrix.mul_sum, Matrix.sum_mul, openWhiskerRight_smul,
    openWhiskerLeft_smul, Matrix.mul_smul, Matrix.smul_mul, hL, hRt]
  exact sum_swapShape_coproduct (fun h => c'ᴴ * ((1 : Matrix T T ℂ) ⊗ₖ Rm h) * c') Rm pb v
    (fun a => openWhiskerLeft c' (C.realizeMat (col a))) hR hv

end RefChain

end SymPlGH.Evaluation.Odd.Fine

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Fine
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

namespace RecordDatum

variable {L : ExactFieldPresentation} {Rr : RecordDatum L} (laws : Rr.Laws)
  {Y Z T : Type} [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z] [Fintype T] [DecidableEq T]
  {u v x : List (Fin Rr.letters)} (eu : WordIdx Rr.letterDim u ≃ Y) (ev : WordIdx Rr.letterDim v ≃ Z)
  (et : WordIdx Rr.letterDim x ≃ T)

/-- **The tensor product with the identity of a word on the right, read in `ℂ` at the unit**: the matrix of the map
tensored with the identity, in the coordinates of the juxtaposed words. -/
theorem map_atUnit_otensor_oid {A : Rr.OMap u v} {M : Matrix (Fin Rr.rdim × Z) (Fin Rr.rdim × Y) ℂ}
    (hA : ∀ a b, L.complexEmbedding (atUnit (Rr.regAlgebra laws) A a b) = M (a.1, ev a.2) (b.1, eu b.2))
    (a : Rr.Reg × WordIdx Rr.letterDim (v ++ x)) (b : Rr.Reg × WordIdx Rr.letterDim (u ++ x)) :
    L.complexEmbedding (atUnit (Rr.regAlgebra laws) (otensor laws A (oid laws x)) a b) =
      openWhiskerRight T M (a.1, appendIdx ev et a.2) (b.1, appendIdx eu et b.2) := by
  rw [atUnit_otensor_oid, map_mul, hA, apply_ite L.complexEmbedding, map_one, map_zero]
  simp only [openWhiskerRight, Matrix.of_apply, appendIdx, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map,
    et.injective.eq_iff]

variable {cT' : Matrix (T × Fin Rr.rdim) (Fin Rr.rdim × T) ℂ}

/-- **The tensor product with the identity of a word on the left, read in `ℂ` at the unit**: the matrix of the map
tensored on the left through the passage of the word. -/
theorem map_atUnit_oid_otensor (hx : WordPassAt laws cT' x et) {A : Rr.OMap u v}
    {M : Matrix (Fin Rr.rdim × Z) (Fin Rr.rdim × Y) ℂ}
    (hA : ∀ a b, L.complexEmbedding (atUnit (Rr.regAlgebra laws) A a b) = M (a.1, ev a.2) (b.1, eu b.2))
    (a : Rr.Reg × WordIdx Rr.letterDim (x ++ v)) (b : Rr.Reg × WordIdx Rr.letterDim (x ++ u)) :
    L.complexEmbedding (atUnit (Rr.regAlgebra laws) (otensor laws (oid laws x) A) a b) =
      openWhiskerLeft cT' M (a.1, appendIdx et ev a.2) (b.1, appendIdx et eu b.2) := by
  have hcx : ∀ a b, L.complexEmbedding ((wordPassage (Rr.refPassage laws) x).c a b) =
      cT' (et a.1, a.2) (b.1, et b.2) := fun a b => congrFun (congrFun hx a) b
  have hcinv : ∀ a b, L.complexEmbedding ((wordPassage (Rr.refPassage laws) x).cinv a b) =
      Star.star (cT' (et b.1, b.2) (a.1, et a.2)) := by
    intro a b
    have h := congrFun (congrFun (show (wordPassage (Rr.refPassage laws) x).cinv.map L.complexEmbedding =
      ((wordPassage (Rr.refPassage laws) x).c.map L.complexEmbedding)ᴴ by
        rw [Rr.unitary_word laws x, laws.map_adj]) a) b
    rw [Matrix.map_apply, Matrix.conjTranspose_apply, Matrix.map_apply, hcx] at h
    exact h
  obtain ⟨r, p₂⟩ := a
  obtain ⟨b, q₂⟩ := b
  rw [atUnit_oid_otensor, Matrix.submatrix_apply]
  simp only [Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map, id, appendIdx, Equiv.trans_apply]
  rcases appendEquiv Rr.letterDim x v p₂ with ⟨y', w'⟩
  rcases appendEquiv Rr.letterDim x u q₂ with ⟨y, w⟩
  rw [Rr.loopMap_apply, openWhiskerLeft_apply]
  simp only [map_sum, map_mul, hcinv, hA, hcx]
  exact Fintype.sum_equiv et _ _ fun _ => rfl

omit [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z] in
/-- **A passage through a letter passes a state when its matrix does** (Lemma 13.25): for a left-linear passage `P` of a
word `v` through a letter `a` and a state `A` of `v`, read in `ℂ` at the unit as matrices `M_P`, `M_A` in coordinates
of the words, if `M_P (M_A ⊗ 1) = (1 ⊗ M_A)` through the passage `c` of the letter, read from the letter after the empty
word to the letter before it, then `P (A ⊗ 1) = 1 ⊗ A`. -/
theorem ocomp_otensor_oid_single {a : Fin Rr.letters} {v : List (Fin Rr.letters)} {Z₀ : Type} [Fintype Z₀]
    [DecidableEq Z₀] [Subsingleton Z₀] [Fintype Z] [DecidableEq Z]
    (ev : WordIdx Rr.letterDim v ≃ Z) (et : WordIdx Rr.letterDim [a] ≃ T) (e₀ : WordIdx Rr.letterDim [] ≃ Z₀)
    {pass : Rr.OMap (v ++ [a]) ([a] ++ v)} (hpass : Rr.LeftLinear pass) {A : Rr.OMap [] v}
    {MP : Matrix (Fin Rr.rdim × (T × Z)) (Fin Rr.rdim × (Z × T)) ℂ}
    (hP : ∀ p q, L.complexEmbedding (atUnit (Rr.regAlgebra laws) pass p q) =
      MP (p.1, appendIdx et ev p.2) (q.1, appendIdx ev et q.2))
    {MA : Matrix (Fin Rr.rdim × Z) (Fin Rr.rdim × Z₀) ℂ}
    (hA : ∀ p q, L.complexEmbedding (atUnit (Rr.regAlgebra laws) A p q) = MA (p.1, ev p.2) (q.1, e₀ q.2))
    {c : Matrix (T × Fin Rr.rdim) (Fin Rr.rdim × T) ℂ} (hx : WordPassAt laws c [a] et)
    (hmain : MP * openWhiskerRight T MA = openWhiskerLeft c MA * besideSwap (Fin Rr.rdim) Z₀ (1 : Matrix T T ℂ)) :
    ocomp laws pass (otensor laws A (oid laws [a])) = otensor laws (oid laws [a]) A := by
  have hL : Rr.LeftLinear (ocomp laws pass (otensor laws A (oid laws [a]))) := by
    rw [Rr.eq_leftExtend_atUnit laws hpass, ocomp, compNode_leftExtend]
    exact Rr.leftLinear_leftExtend laws _
  rw [Rr.eq_leftExtend_atUnit laws hL, Rr.eq_leftExtend_atUnit laws (leftLinear_otensor laws (oid laws [a]) A)]
  congr 1
  ext p q
  apply L.complexEmbedding.injective
  have hc : atUnit (Rr.regAlgebra laws) (ocomp laws pass (otensor laws A (oid laws [a]))) =
      atUnit (Rr.regAlgebra laws) pass * atUnit (Rr.regAlgebra laws) (otensor laws A (oid laws [a])) := by
    conv_lhs => rw [Rr.eq_leftExtend_atUnit laws hpass]
    rw [ocomp, compNode_leftExtend, atUnit_leftExtend]
  rw [map_atUnit_oid_otensor laws e₀ ev et hx hA p q, hc, Matrix.mul_apply, map_sum]
  have hQ := map_atUnit_otensor_oid laws e₀ ev et (x := [a]) hA
  simp only [map_mul, hP, hQ]
  refine (Fintype.sum_equiv (Equiv.prodCongr (Equiv.refl Rr.Reg) (appendIdx ev et)) _
    (fun m => MP (p.1, appendIdx et ev p.2) m * openWhiskerRight T MA m (q.1, appendIdx e₀ et q.2))
    (fun _ => rfl)).trans ?_
  have e := congrFun (congrFun hmain (p.1, appendIdx et ev p.2)) (q.1, appendIdx e₀ et q.2)
  rw [Matrix.mul_apply] at e
  refine e.trans ?_
  obtain ⟨r, i, u⟩ := q
  cases u
  rw [mul_besideSwap_one_apply, Fintype.sum_subsingleton _ (e₀ ())]
  rfl

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
