module

public import SymPlGH.Evaluation.Odd.Record.SelectedTransport
public import SymPlGH.Evaluation.Odd.Structure.DatumReaderHerm
public import SymPlGH.Core.Matrix.MatrixCablePassage
public import SymPlGH.Evaluation.Frames.FrameWordPassage

/-!
# The reader squares of a transport from the squares of its matrix with the code readers

Lemma 14.24 (the reader square of a gate,
`p_X (I_A ⊗ θ) = (θ ⊗ I_A)(I_D ⊗ p_X)((c^a_(D,A))^(-1) ⊗ I_X)`; the incoming slot and its transported
slot at exit act by the same projection on the gate), with Lemma 13.19 (the opened
points: moving `γ_i(d)` from the left to the right of `Y` by `c_Y` equals passing `d` through `Y` and
merging it into that same slot there) and Section 13.

The opened reader of a natural action `ρ` of a code at a slot is `Θ = ∑ₓ R(γ(eₓ)) ⊗ ρₓ`, `γ` the slot
embedding of the code into the regular range (`openedSum`). The slot embedding passes a letter by the
code passage `c_D` (`c (γ ⊗ I) = (I ⊗ γ) c_D`), so the right action of a slot image on the opening
`F(Y)` is `∑ₓ' R(γ(eₓ')) ⊗ (c_D)_(x x')^*` (`rightActM_slotImage`). Hence a map `I ⊗ B` carries an
opened reader to an opened reader passed through a letter as soon as its matrix `B` carries the code
reader to the code reader passed through the code passage of that letter, point by point:

* `letterSquare_of_code`: the reader of the travelling letter, on the input word `a W`, goes to the
  reader of `a` passed through `c` on the output word `c a U'`;
* `currentSquare_of_code`: the reader of the current `b`, passed through `a`, goes to the reader of
  `c` on the output word.

Both are statements over `ℂ` about any regular range with a multiplication `m`, any passages and any
code; no law of the code family enters besides the passage of the slot embedding and unitarity.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Structure
open scoped Kronecker Matrix

section Tensor

variable {𝕜 : Type} [CommRing 𝕜] {G Y W : Type} [Fintype G] [DecidableEq G] [Fintype Y] [DecidableEq Y]
  [Fintype W] [DecidableEq W]

/-- `X ⊗ T` on `G × (Y × W)` for `X` on `G × Y`. -/
def firstTensor (X : Matrix (G × Y) (G × Y) 𝕜) (T : Matrix W W 𝕜) : Matrix (G × (Y × W)) (G × (Y × W)) 𝕜 :=
  Matrix.of fun p q => X (p.1, p.2.1) (q.1, q.2.1) * T p.2.2 q.2.2

/-- Acting on the first factor is the first tensor with the identity. -/
theorem firstOn_eq_firstTensor (X : Matrix (G × Y) (G × Y) 𝕜) :
    firstOn X W = firstTensor X (1 : Matrix W W 𝕜) := by
  ext p q
  simp [firstOn, firstTensor, Matrix.one_apply]

/-- The first tensor of a Kronecker product reassociates. -/
theorem firstTensor_kron (A : Matrix G G 𝕜) (D : Matrix Y Y 𝕜) (T : Matrix W W 𝕜) :
    firstTensor (A ⊗ₖ D) T = A ⊗ₖ (D ⊗ₖ T) := by
  ext p q
  simp [firstTensor, Matrix.kroneckerMap_apply, mul_assoc]

/-- The first tensor is additive over sums. -/
theorem firstTensor_sum {ι : Type} (s : Finset ι) (X : ι → Matrix (G × Y) (G × Y) 𝕜) (T : Matrix W W 𝕜) :
    firstTensor (∑ i ∈ s, X i) T = ∑ i ∈ s, firstTensor (X i) T := by
  ext p q
  simp [firstTensor, Matrix.sum_apply, Finset.sum_mul]

/-- **A passed tensor product** `c^{-1}(I_Y ⊗ (A ⊗ T))c = (c^{-1}(I_Y ⊗ A)c) ⊗ T`. -/
theorem passOn_kron (P : RefPassage G Y 𝕜) (A : Matrix G G 𝕜) (T : Matrix W W 𝕜) :
    passOn P (A ⊗ₖ T) = firstTensor (P.cinv * ((1 : Matrix Y Y 𝕜) ⊗ₖ A) * P.c) T := by
  ext ⟨i, y, w'⟩ ⟨b, z, w⟩
  simp only [passOn, passFirstInv, onSecond, passFirst, firstTensor, Matrix.mul_apply,
    Fintype.sum_prod_type, Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one,
    mul_zero, ite_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_mul]
  refine Finset.sum_congr rfl fun y₁ _ => Finset.sum_congr rfl fun t₁ _ => ?_
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- Passing on is additive over sums. -/
theorem passOn_sum (P : RefPassage G Y 𝕜) {ι : Type} (s : Finset ι) (S : ι → Matrix (G × W) (G × W) 𝕜) :
    passOn P (∑ i ∈ s, S i) = ∑ i ∈ s, passOn P (S i) := by
  unfold passOn
  have : onSecond Y (∑ i ∈ s, S i) = ∑ i ∈ s, onSecond Y (S i) := by
    ext p q
    simp only [onSecond, Matrix.of_apply, Matrix.sum_apply]
    split_ifs <;> simp
  rw [this, Matrix.mul_sum, Matrix.sum_mul]

/-- Passing on zero gives zero. -/
theorem passOn_zero (P : RefPassage G Y 𝕜) : passOn P (0 : Matrix (G × W) (G × W) 𝕜) = 0 := by
  ext p q
  simp [passOn, onSecond, Matrix.mul_apply]

/-- Acting on the first factor by zero gives zero. -/
theorem firstOn_zero : firstOn (0 : Matrix (G × Y) (G × Y) 𝕜) W = 0 := by
  ext p q; simp [firstOn]

/-- Acting on the first factor is additive over sums. -/
theorem firstOn_sum {ι : Type} (s : Finset ι) (X : ι → Matrix (G × Y) (G × Y) 𝕜) :
    firstOn (∑ i ∈ s, X i) W = ∑ i ∈ s, firstOn (X i) W := by
  ext p q
  simp [firstOn, Matrix.sum_apply]

end Tensor

section Opened

variable {G X Y : Type} [Fintype G] [DecidableEq G] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

/-- **The opened reader of a natural action** (Lemma 13.23): `∑ₓ R(γ(eₓ)) ⊗ ρₓ` on `G × Y`, `γ` the slot
embedding of the code (column `x` the image of `eₓ`). -/
def openedSum (m : Matrix G (G × G) ℂ) (γ : Matrix G X ℂ) (ρ : X → Matrix Y Y ℂ) :
    Matrix (G × Y) (G × Y) ℂ :=
  ∑ x, rightMulM m (fun t => γ t x) ⊗ₖ ρ x

/-- **The right action of a slot image on the opening** (Lemma 13.19, the opened points; Section 13, at any
point): when the slot embedding passes the letter by the code passage `c_D`,
`c (γ ⊗ I) = (I ⊗ γ) c_D`, the right action of `γ(eₓ)` is `∑ₓ' R(γ(eₓ')) ⊗ (c_D)_(x x')^*`. -/
theorem rightActM_slotImage (m : Matrix G (G × G) ℂ) (γ : Matrix G X ℂ) {c : Matrix (Y × G) (G × Y) ℂ}
    {c' : Matrix (G × Y) (Y × G) ℂ} {cD : Matrix (Y × X) (X × Y) ℂ} (inv : c' * c = 1)
    (invD : cD * cDᴴ = 1) (passes : c * (γ ⊗ₖ (1 : Matrix Y Y ℂ)) = ((1 : Matrix Y Y ℂ) ⊗ₖ γ) * cD)
    (x : X) :
    rightActM m c' (fun t => γ t x) = ∑ x', rightMulM m (fun t => γ t x') ⊗ₖ (passageBlock cD x x')ᴴ := by
  have h : (γ ⊗ₖ (1 : Matrix Y Y ℂ)) * cDᴴ = c' * ((1 : Matrix Y Y ℂ) ⊗ₖ γ) := by
    calc (γ ⊗ₖ (1 : Matrix Y Y ℂ)) * cDᴴ = c' * c * (γ ⊗ₖ (1 : Matrix Y Y ℂ)) * cDᴴ := by
          rw [inv, Matrix.one_mul]
      _ = c' * ((1 : Matrix Y Y ℂ) ⊗ₖ γ) * (cD * cDᴴ) := by
          rw [Matrix.mul_assoc c', passes]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [invD, Matrix.mul_one]
  have entry : ∀ s y' y, ∑ b, c' (s, y') (y, b) * γ b x =
      ∑ x', γ s x' * cDᴴ (x', y') (y, x) := by
    intro s y' y
    have hh := congrFun (congrFun h (s, y')) (y, x)
    simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type,
      ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true] at hh
    rw [hh, Finset.sum_comm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ext ⟨k', y'⟩ ⟨k, y⟩
  simp only [rightActM, Matrix.of_apply, entry, Matrix.sum_apply, Matrix.kroneckerMap_apply,
    rightMulM, passageBlock, Matrix.conjTranspose_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- **The passed opened reader** (Lemma 13.19): the opened reader of `a`, passed through a letter `c`
whose passage `P` has the product law and through which the slot embedding passes by `c_D`, is
`∑ₓ' R(γ(eₓ')) ⊗ ∑ₓ (c_D)_(x x')^* ⊗ ρₓ`. -/
theorem passOn_openedSum {W : Type} [Fintype W] [DecidableEq W] (m : Matrix G (G × G) ℂ) (γ : Matrix G X ℂ)
    (ρ : X → Matrix Y Y ℂ) {Yc : Type} [Fintype Yc] [DecidableEq Yc] (P : RefPassage G Yc ℂ)
    {cD : Matrix (Yc × X) (X × Yc) ℂ}
    (hcm : ∀ t y₅ y b s₄, ∑ u, P.cinv (t, y₅) (y, u) * m u (b, s₄) =
      ∑ s, ∑ s₂, ∑ y', m t (s, s₂) * P.cinv (s, y') (y, b) * P.cinv (s₂, y₅) (y', s₄))
    (invD : cD * cDᴴ = 1)
    (passes : P.c * (γ ⊗ₖ (1 : Matrix Yc Yc ℂ)) = ((1 : Matrix Yc Yc ℂ) ⊗ₖ γ) * cD) :
    passOn P (firstOn (openedSum m γ ρ) W) =
      ∑ x', rightMulM m (fun t => γ t x') ⊗ₖ
        (∑ x, (passageBlock cD x x')ᴴ ⊗ₖ (ρ x ⊗ₖ (1 : Matrix W W ℂ))) := by
  unfold openedSum
  rw [firstOn_sum, passOn_sum]
  have term : ∀ x, passOn P (firstOn (rightMulM m (fun t => γ t x) ⊗ₖ ρ x) W) =
      ∑ x', rightMulM m (fun t => γ t x') ⊗ₖ ((passageBlock cD x x')ᴴ ⊗ₖ (ρ x ⊗ₖ (1 : Matrix W W ℂ))) := by
    intro x
    have e1 : firstOn (rightMulM m (fun t => γ t x) ⊗ₖ ρ x) W =
        rightMulM m (fun t => γ t x) ⊗ₖ (ρ x ⊗ₖ (1 : Matrix W W ℂ)) := by
      rw [firstOn_eq_firstTensor, firstTensor_kron]
    rw [e1, passOn_kron, ← rightActM_eq_conj m P.c P.cinv P.cinv_c hcm,
      rightActM_slotImage m γ P.cinv_c invD passes x, firstTensor_sum]
    refine Finset.sum_congr rfl fun x' _ => ?_
    rw [firstTensor_kron]
  simp only [term]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x' _ => ?_
  rw [kronecker_sum']

/-- The opened reader on a word: `∑ₓ R(γ(eₓ)) ⊗ (ρₓ ⊗ I_W)`. -/
theorem firstOn_openedSum {W : Type} [Fintype W] [DecidableEq W] (m : Matrix G (G × G) ℂ) (γ : Matrix G X ℂ)
    (ρ : X → Matrix Y Y ℂ) :
    firstOn (openedSum m γ ρ) W = ∑ x, rightMulM m (fun t => γ t x) ⊗ₖ (ρ x ⊗ₖ (1 : Matrix W W ℂ)) := by
  unfold openedSum
  rw [firstOn_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [firstOn_eq_firstTensor, firstTensor_kron]

/-- Multiplying a sum of Kronecker products `A i ⊗ Z i` on the left by `1 ⊗ B` multiplies each `Z
    i` on the left by `B`. -/
theorem one_kron_mul_sum_kron {ι V V' V'' : Type} [Fintype ι] [Fintype V] [Fintype V'] [DecidableEq V']
    [Fintype V''] (B : Matrix V V' ℂ) (A : ι → Matrix G G ℂ) (Z : ι → Matrix V' V'' ℂ) :
    ((1 : Matrix G G ℂ) ⊗ₖ B) * ∑ i, A i ⊗ₖ Z i = ∑ i, A i ⊗ₖ (B * Z i) := by
  rw [Matrix.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]

/-- Multiplying a sum of Kronecker products `A i ⊗ Z i` on the right by `1 ⊗ B` multiplies each `Z
    i` on the right by `B`. -/
theorem sum_kron_mul_one_kron {ι V V' V'' : Type} [Fintype ι] [Fintype V] [Fintype V'] [DecidableEq V']
    [Fintype V''] (B : Matrix V' V'' ℂ) (A : ι → Matrix G G ℂ) (Z : ι → Matrix V V' ℂ) :
    (∑ i, A i ⊗ₖ Z i) * ((1 : Matrix G G ℂ) ⊗ₖ B) = ∑ i, A i ⊗ₖ (Z i * B) := by
  rw [Matrix.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]

/-- **The reader square of the travelling letter from the code** (Lemma 14.24): if the matrix `B` of a
map `a W → c (a U')` carries the code reader `ρ_(x')` of `a` to the code reader of `a` passed through the
code passage `c_D` of `c`, point by point, then `I ⊗ B` carries the opened reader of `a` on the input to
the opened reader of `a` passed through `c` on the output. -/
theorem letterSquare_of_code {Yc W U' : Type} [Fintype Yc] [DecidableEq Yc] [Fintype W] [DecidableEq W]
    [Fintype U'] [DecidableEq U'] (m : Matrix G (G × G) ℂ) (γ : Matrix G X ℂ) (ρ : X → Matrix Y Y ℂ)
    (P : RefPassage G Yc ℂ) {cD : Matrix (Yc × X) (X × Yc) ℂ}
    (hcm : ∀ t y₅ y b s₄, ∑ u, P.cinv (t, y₅) (y, u) * m u (b, s₄) =
      ∑ s, ∑ s₂, ∑ y', m t (s, s₂) * P.cinv (s, y') (y, b) * P.cinv (s₂, y₅) (y', s₄))
    (invD : cD * cDᴴ = 1)
    (passes : P.c * (γ ⊗ₖ (1 : Matrix Yc Yc ℂ)) = ((1 : Matrix Yc Yc ℂ) ⊗ₖ γ) * cD)
    (B : Matrix (Yc × (Y × U')) (Y × W) ℂ)
    (hcode : ∀ x', B * (ρ x' ⊗ₖ (1 : Matrix W W ℂ)) =
      (∑ x, (passageBlock cD x x')ᴴ ⊗ₖ (ρ x ⊗ₖ (1 : Matrix U' U' ℂ))) * B) :
    ((1 : Matrix G G ℂ) ⊗ₖ B) * firstOn (openedSum m γ ρ) W =
      passOn P (firstOn (openedSum m γ ρ) U') * ((1 : Matrix G G ℂ) ⊗ₖ B) := by
  rw [firstOn_openedSum, passOn_openedSum m γ ρ P hcm invD passes, one_kron_mul_sum_kron,
    sum_kron_mul_one_kron]
  exact Finset.sum_congr rfl fun x' _ => by rw [hcode x']

/-- **The reader square of the current from the code** (Lemma 14.24): if the matrix `B` of a
map `a (b U) → c V` carries the code reader of `b`, passed through the code passage `c_D` of `a`, to the
code reader `ρ'_(x')` of `c`, point by point, then `I ⊗ B` carries the opened reader of `b` passed through
`a` on the input to the opened reader of `c` on the output (the same slot embedding `γ`). -/
theorem currentSquare_of_code {Ya Yb U V : Type} [Fintype Ya] [DecidableEq Ya] [Fintype Yb] [DecidableEq Yb]
    [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V] (m : Matrix G (G × G) ℂ) (γ : Matrix G X ℂ)
    (ρb : X → Matrix Yb Yb ℂ) (ρc : X → Matrix Y Y ℂ)
    (P : RefPassage G Ya ℂ) {cD : Matrix (Ya × X) (X × Ya) ℂ}
    (hcm : ∀ t y₅ y b s₄, ∑ u, P.cinv (t, y₅) (y, u) * m u (b, s₄) =
      ∑ s, ∑ s₂, ∑ y', m t (s, s₂) * P.cinv (s, y') (y, b) * P.cinv (s₂, y₅) (y', s₄))
    (invD : cD * cDᴴ = 1)
    (passes : P.c * (γ ⊗ₖ (1 : Matrix Ya Ya ℂ)) = ((1 : Matrix Ya Ya ℂ) ⊗ₖ γ) * cD)
    (B : Matrix (Y × V) (Ya × (Yb × U)) ℂ)
    (hcode : ∀ x', B * (∑ x, (passageBlock cD x x')ᴴ ⊗ₖ (ρb x ⊗ₖ (1 : Matrix U U ℂ))) =
      (ρc x' ⊗ₖ (1 : Matrix V V ℂ)) * B) :
    ((1 : Matrix G G ℂ) ⊗ₖ B) * passOn P (firstOn (openedSum m γ ρb) U) =
      firstOn (openedSum m γ ρc) V * ((1 : Matrix G G ℂ) ⊗ₖ B) := by
  rw [passOn_openedSum m γ ρb P hcm invD passes, firstOn_openedSum, one_kron_mul_sum_kron,
    sum_kron_mul_one_kron]
  exact Finset.sum_congr rfl fun x' _ => by rw [hcode x']

end Opened

section Natural

open SymPlGH.Evaluation.Frames

variable {n : ℕ} {dim : Fin n → ℕ} {X : Type} [Fintype X] [DecidableEq X]

/-- The block of the passage of a code through a word of one letter. -/
theorem passageBlock_wordC_single (c : ∀ j, Matrix (Fin (dim j) × X) (X × Fin (dim j)) ℂ) (a : Fin n)
    (l' l : X) : passageBlock (wordC c [a]) l' l = passageBlock (c a) l' l ⊗ₖ (1 : Matrix Unit Unit ℂ) := by
  rw [passageBlock_wordC_cons, Finset.sum_eq_single l']
  · rw [passageBlock_wordC_nil]; simp
  · intro u _ hu
    rw [passageBlock_wordC_nil]; simp [Ne.symm hu]
  · simp

/-- The block of the passage of a code through a word of two letters. -/
theorem passageBlock_wordC_pair (c : ∀ j, Matrix (Fin (dim j) × X) (X × Fin (dim j)) ℂ) (a b : Fin n)
    (l' l : X) : passageBlock (wordC c [a, b]) l' l =
      ∑ t, passageBlock (c a) t l ⊗ₖ (passageBlock (c b) l' t ⊗ₖ (1 : Matrix Unit Unit ℂ)) := by
  rw [passageBlock_wordC_cons]
  exact Finset.sum_congr rfl fun t _ => by rw [passageBlock_wordC_single]

end Natural

end SymPlGH.Record.Direct
