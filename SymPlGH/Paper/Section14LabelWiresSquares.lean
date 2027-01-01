module

public import SymPlGH.Paper.Section14LabelWiresSlides

/-!
# The range of the squares sends `c_a` to `c_{a-2}` (Lemma 14.24 (c), Step E)

* `slide_compress`: compressing one label wire `A` to the range of an isometry `E` keeps a slide, when the passage
  of `A` through the wire commutes with the projection `E E^*`; the passages of `A` and of `A` through `B` are
  compressed on the leg of `A`.
* `slide_crossing_of_runsFrom`: the relation (14.yb) from `a` to `b` for a wire with the passages `L`, `R` of the two
  colours says that the passage of `C^{∘b}` is carried from the passage of `C^{∘a}`, the right colour being `A` and
  the left colour `B`.
* `slide_cu`: at the range of the squares `W^{(a)}`, with its passage `τ^{(a)}` of the wire of the square classes and
  the passage `L^{(a)}` of the left colour, `c_{a-2}` is carried from `c_a` through `W^{(a)}`: the relation (14.yb)
  from `a` to `a - 2`, compressed to `𝔻` on the right colour.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.LabelWiresSquares

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted MarkedRectangularOperator SymPlGH.Paper.StepsFiveWire
  SymPlGH.Paper.CarriedPassage SymPlGH.Paper.LabelWiresSlides
open scoped Kronecker

section Compress

variable {A A' B X : Type} [Fintype A] [DecidableEq A] [Fintype A'] [DecidableEq A'] [Fintype B] [DecidableEq B]
  [Fintype X] [DecidableEq X]

/-- The passage of `A` through `X` compressed to the range of `E` on the leg of `A`. -/
def compressA (E : Matrix A A' ℂ) (f : Matrix (X × A) (A × X) ℂ) : Matrix (X × A') (A' × X) ℂ :=
  ((1 : Matrix X X ℂ) ⊗ₖ Eᴴ) * f * (E ⊗ₖ (1 : Matrix X X ℂ))

/-- A passage of `A` through `B` compressed to the range of `E` on the leg of `A`. -/
def compressS (E : Matrix A A' ℂ) (S : Matrix (B × A) (A × B) ℂ) : Matrix (B × A') (A' × B) ℂ :=
  ((1 : Matrix B B ℂ) ⊗ₖ E)ᴴ * S * (E ⊗ₖ (1 : Matrix B B ℂ))

theorem passageBlock_compressA (E : Matrix A A' ℂ) (f : Matrix (X × A) (A × X) ℂ) (J J' : A') :
    passageBlock (compressA E f) J J' = ∑ a₁, ∑ a₂, (star (E a₁ J) * E a₂ J') • passageBlock f a₁ a₂ := by
  ext x x'
  simp only [compressA, passageBlock, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Matrix.conjTranspose_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, ite_mul, one_mul,
    zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem compressS_apply (E : Matrix A A' ℂ) (S : Matrix (B × A) (A × B) ℂ) (b₁ : B) (J₁ J : A') (b : B) :
    compressS E S (b₁, J₁) (J, b) = ∑ a₁, ∑ a₂, star (E a₁ J₁) * S (b₁, a₁) (a₂, b) * E a₂ J := by
  rw [compressS, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Matrix.conjTranspose_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_irrel,
    Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Finset.sum_mul]

theorem ext_blocks {P : Type} {M N : Matrix (X × P) (P × X) ℂ}
    (h : ∀ p p', passageBlock M p p' = passageBlock N p p') : M = N := by
  ext ⟨x, p⟩ ⟨p', x'⟩
  exact congrFun (congrFun (h p p') x) x'

theorem passageBlock_kronSandwich {P P' : Type} [Fintype P] [DecidableEq P] [Fintype P'] [DecidableEq P']
    (U : Matrix P' P ℂ) (V : Matrix P P' ℂ) (M : Matrix (X × P) (P × X) ℂ) (p p' : P') :
    passageBlock (((1 : Matrix X X ℂ) ⊗ₖ U) * M * (V ⊗ₖ (1 : Matrix X X ℂ))) p p' =
      ∑ r, ∑ r', (U p r * V r' p') • passageBlock M r r' := by
  ext x x'
  simp only [passageBlock, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, ite_mul, one_mul,
    zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem successive_compress_left (E : Matrix A A' ℂ) (f : Matrix (X × A) (A × X) ℂ) (g : Matrix (X × B) (B × X) ℂ) :
    successiveCablePassage (compressA E f) g = ((1 : Matrix X X ℂ) ⊗ₖ (Eᴴ ⊗ₖ (1 : Matrix B B ℂ))) *
      successiveCablePassage f g * ((E ⊗ₖ (1 : Matrix B B ℂ)) ⊗ₖ (1 : Matrix X X ℂ)) := by
  refine ext_blocks fun ⟨J, b⟩ ⟨J', b'⟩ => ?_
  rw [passageBlock_kronSandwich, passageBlock_successiveCablePassage, passageBlock_compressA]
  simp only [Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.conjTranspose_apply,
    mul_ite, mul_one, mul_zero, ite_mul, zero_mul, ite_smul, zero_smul, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, passageBlock_successiveCablePassage,
    Finset.sum_mul, Matrix.smul_mul]

theorem successive_compress_right (E : Matrix A A' ℂ) (f : Matrix (X × A) (A × X) ℂ) (g : Matrix (X × B) (B × X) ℂ) :
    successiveCablePassage g (compressA E f) = ((1 : Matrix X X ℂ) ⊗ₖ ((1 : Matrix B B ℂ) ⊗ₖ Eᴴ)) *
      successiveCablePassage g f * (((1 : Matrix B B ℂ) ⊗ₖ E) ⊗ₖ (1 : Matrix X X ℂ)) := by
  refine ext_blocks fun ⟨b, J⟩ ⟨b', J'⟩ => ?_
  rw [passageBlock_kronSandwich, passageBlock_successiveCablePassage, passageBlock_compressA]
  simp only [Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.conjTranspose_apply,
    one_mul, ite_mul, zero_mul, mul_ite, mul_zero, mul_one, ite_smul, zero_smul, Finset.sum_ite_irrel,
    Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    passageBlock_successiveCablePassage, Finset.mul_sum, Matrix.mul_smul]
  rw [Finset.sum_eq_single b (fun x _ hx => by simp [Ne.symm hx]) (by simp)]
  simp only [ite_true]

theorem passageBlock_leftMul {P : Type} [Fintype P] [DecidableEq P]
    (U : Matrix P P ℂ) (M : Matrix (X × P) (P × X) ℂ) (p p' : P) :
    passageBlock (((1 : Matrix X X ℂ) ⊗ₖ U) * M) p p' = ∑ r, U p r • passageBlock M r p' := by
  ext x x'
  simp only [passageBlock, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

theorem passageBlock_rightMul {P : Type} [Fintype P] [DecidableEq P]
    (V : Matrix P P ℂ) (M : Matrix (X × P) (P × X) ℂ) (p p' : P) :
    passageBlock (M * (V ⊗ₖ (1 : Matrix X X ℂ))) p p' = ∑ r, V r p' • passageBlock M p r := by
  ext x x'
  simp only [passageBlock, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- A passage through the wire commuting with a projection `Pi` on the leg of `A`, in the blocks. -/
def CommutesOn (Pi : Matrix A A ℂ) (f : Matrix (X × A) (A × X) ℂ) : Prop :=
  ∀ a a', ∑ a₁, Pi a a₁ • passageBlock f a₁ a' = ∑ a₁, Pi a₁ a' • passageBlock f a a₁

theorem commutesOn_of_mul {Pi : Matrix A A ℂ} {f : Matrix (X × A) (A × X) ℂ}
    (h : ((1 : Matrix X X ℂ) ⊗ₖ Pi) * f = f * (Pi ⊗ₖ (1 : Matrix X X ℂ))) : CommutesOn Pi f := by
  intro a a'
  have e := congrArg (fun M => passageBlock M a a') h
  simp only [passageBlock_leftMul, passageBlock_rightMul] at e
  exact e

theorem successive_commute_left {Pi : Matrix A A ℂ} {f : Matrix (X × A) (A × X) ℂ} (g : Matrix (X × B) (B × X) ℂ)
    (hc : CommutesOn Pi f) :
    ((1 : Matrix X X ℂ) ⊗ₖ (Pi ⊗ₖ (1 : Matrix B B ℂ))) * successiveCablePassage f g =
      successiveCablePassage f g * ((Pi ⊗ₖ (1 : Matrix B B ℂ)) ⊗ₖ (1 : Matrix X X ℂ)) := by
  refine ext_blocks fun ⟨a, b⟩ ⟨a', b'⟩ => ?_
  rw [passageBlock_leftMul, passageBlock_rightMul]
  simp only [Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero,
    ite_smul, zero_smul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    passageBlock_successiveCablePassage]
  have e := congrArg (· * passageBlock g b b') (hc a a')
  simp only [Finset.sum_mul, Matrix.smul_mul] at e
  exact e

theorem successive_commute_right {Pi : Matrix A A ℂ} {f : Matrix (X × A) (A × X) ℂ} (g : Matrix (X × B) (B × X) ℂ)
    (hc : CommutesOn Pi f) :
    ((1 : Matrix X X ℂ) ⊗ₖ ((1 : Matrix B B ℂ) ⊗ₖ Pi)) * successiveCablePassage g f =
      successiveCablePassage g f * (((1 : Matrix B B ℂ) ⊗ₖ Pi) ⊗ₖ (1 : Matrix X X ℂ)) := by
  refine ext_blocks fun ⟨b, a⟩ ⟨b', a'⟩ => ?_
  rw [passageBlock_leftMul, passageBlock_rightMul]
  simp only [Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, one_mul, ite_mul, zero_mul,
    ite_smul, zero_smul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    passageBlock_successiveCablePassage, Finset.sum_ite_irrel, Finset.sum_const_zero]
  have e := congrArg (passageBlock g b b' * ·) (hc a a')
  simp only [Finset.mul_sum, Matrix.mul_smul] at e
  rw [Finset.sum_eq_single b (fun x _ hx => by simp [Ne.symm hx]) (by simp)]
  rw [Finset.sum_eq_single b' (fun x _ hx => by simp [hx]) (by simp)]
  simp only [ite_true]
  exact e

/-- **Compressing a label wire keeps a slide**: if `T` is carried from `S` through `X`, and the passage `f` of `A`
through `X` commutes with the projection `E E^*` onto the range of the isometry `E`, then the compression of `T` is
carried from that of `S` through `X`, for the compressed passage of `A` through `X`. -/
theorem slide_compress {E : Matrix A A' ℂ} (hE : Eᴴ * E = 1) {f : Matrix (X × A) (A × X) ℂ}
    {g : Matrix (X × B) (B × X) ℂ} {S T : Matrix (B × A) (A × B) ℂ} (hc : CommutesOn (E * Eᴴ) f)
    (h : Slide f g S T) : Slide (compressA E f) g (compressS E S) (compressS E T) := by
  unfold Slide TypedReferenceNatural at h ⊢
  have I3 : compressS E S ⊗ₖ (1 : Matrix X X ℂ) = (((1 : Matrix B B ℂ) ⊗ₖ E)ᴴ ⊗ₖ (1 : Matrix X X ℂ)) *
      (S ⊗ₖ (1 : Matrix X X ℂ)) * ((E ⊗ₖ (1 : Matrix B B ℂ)) ⊗ₖ (1 : Matrix X X ℂ)) := by
    rw [compressS, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul]
  have I4 : (1 : Matrix X X ℂ) ⊗ₖ compressS E T = ((1 : Matrix X X ℂ) ⊗ₖ ((1 : Matrix B B ℂ) ⊗ₖ E)ᴴ) *
      ((1 : Matrix X X ℂ) ⊗ₖ T) * ((1 : Matrix X X ℂ) ⊗ₖ (E ⊗ₖ (1 : Matrix B B ℂ))) := by
    rw [compressS, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul]
  have hK23 : (((1 : Matrix B B ℂ) ⊗ₖ E) ⊗ₖ (1 : Matrix X X ℂ)) *
      (((1 : Matrix B B ℂ) ⊗ₖ E)ᴴ ⊗ₖ (1 : Matrix X X ℂ)) =
      ((1 : Matrix B B ℂ) ⊗ₖ (E * Eᴴ)) ⊗ₖ (1 : Matrix X X ℂ) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul]
  have hK2P : ((1 : Matrix X X ℂ) ⊗ₖ ((1 : Matrix B B ℂ) ⊗ₖ Eᴴ)) *
      ((1 : Matrix X X ℂ) ⊗ₖ ((1 : Matrix B B ℂ) ⊗ₖ (E * Eᴴ))) =
      (1 : Matrix X X ℂ) ⊗ₖ ((1 : Matrix B B ℂ) ⊗ₖ Eᴴ) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul,
      ← Matrix.mul_assoc, hE, Matrix.one_mul]
  have hK41 : ((1 : Matrix X X ℂ) ⊗ₖ (E ⊗ₖ (1 : Matrix B B ℂ))) *
      ((1 : Matrix X X ℂ) ⊗ₖ (Eᴴ ⊗ₖ (1 : Matrix B B ℂ))) =
      (1 : Matrix X X ℂ) ⊗ₖ ((E * Eᴴ) ⊗ₖ (1 : Matrix B B ℂ)) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul]
  have hP1 : (((E * Eᴴ) ⊗ₖ (1 : Matrix B B ℂ)) ⊗ₖ (1 : Matrix X X ℂ)) *
      ((E ⊗ₖ (1 : Matrix B B ℂ)) ⊗ₖ (1 : Matrix X X ℂ)) = (E ⊗ₖ (1 : Matrix B B ℂ)) ⊗ₖ (1 : Matrix X X ℂ) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul, Matrix.mul_assoc,
      hE, Matrix.mul_one]
  have hK4 : (1 : Matrix X X ℂ) ⊗ₖ ((1 : Matrix B B ℂ) ⊗ₖ E)ᴴ =
      (1 : Matrix X X ℂ) ⊗ₖ ((1 : Matrix B B ℂ) ⊗ₖ Eᴴ) := by
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
  have CF := successive_commute_left g hc
  have CF' := successive_commute_right g hc
  rw [successive_compress_right, successive_compress_left, I3, I4]
  calc ((1 : Matrix X X ℂ) ⊗ₖ ((1 : Matrix B B ℂ) ⊗ₖ Eᴴ)) * successiveCablePassage g f *
        (((1 : Matrix B B ℂ) ⊗ₖ E) ⊗ₖ (1 : Matrix X X ℂ)) *
        ((((1 : Matrix B B ℂ) ⊗ₖ E)ᴴ ⊗ₖ (1 : Matrix X X ℂ)) * (S ⊗ₖ (1 : Matrix X X ℂ)) *
          ((E ⊗ₖ (1 : Matrix B B ℂ)) ⊗ₖ (1 : Matrix X X ℂ)))
      = ((1 : Matrix X X ℂ) ⊗ₖ ((1 : Matrix B B ℂ) ⊗ₖ Eᴴ)) * (successiveCablePassage g f *
          ((((1 : Matrix B B ℂ) ⊗ₖ E) ⊗ₖ (1 : Matrix X X ℂ)) *
          (((1 : Matrix B B ℂ) ⊗ₖ E)ᴴ ⊗ₖ (1 : Matrix X X ℂ)))) * (S ⊗ₖ (1 : Matrix X X ℂ)) *
          ((E ⊗ₖ (1 : Matrix B B ℂ)) ⊗ₖ (1 : Matrix X X ℂ)) := by simp only [Matrix.mul_assoc]
    _ = ((1 : Matrix X X ℂ) ⊗ₖ ((1 : Matrix B B ℂ) ⊗ₖ Eᴴ)) *
          (((1 : Matrix X X ℂ) ⊗ₖ ((1 : Matrix B B ℂ) ⊗ₖ (E * Eᴴ))) * successiveCablePassage g f) *
          (S ⊗ₖ (1 : Matrix X X ℂ)) * ((E ⊗ₖ (1 : Matrix B B ℂ)) ⊗ₖ (1 : Matrix X X ℂ)) := by
        rw [hK23, ← CF']
    _ = (((1 : Matrix X X ℂ) ⊗ₖ ((1 : Matrix B B ℂ) ⊗ₖ Eᴴ)) *
          ((1 : Matrix X X ℂ) ⊗ₖ ((1 : Matrix B B ℂ) ⊗ₖ (E * Eᴴ)))) *
          (successiveCablePassage g f * (S ⊗ₖ (1 : Matrix X X ℂ))) *
          ((E ⊗ₖ (1 : Matrix B B ℂ)) ⊗ₖ (1 : Matrix X X ℂ)) := by simp only [Matrix.mul_assoc]
    _ = ((1 : Matrix X X ℂ) ⊗ₖ ((1 : Matrix B B ℂ) ⊗ₖ Eᴴ)) * ((1 : Matrix X X ℂ) ⊗ₖ T) *
          (successiveCablePassage f g * ((((E * Eᴴ) ⊗ₖ (1 : Matrix B B ℂ)) ⊗ₖ (1 : Matrix X X ℂ)) *
          ((E ⊗ₖ (1 : Matrix B B ℂ)) ⊗ₖ (1 : Matrix X X ℂ)))) := by
        rw [hK2P, h, hP1]; simp only [Matrix.mul_assoc]
    _ = ((1 : Matrix X X ℂ) ⊗ₖ ((1 : Matrix B B ℂ) ⊗ₖ Eᴴ)) * ((1 : Matrix X X ℂ) ⊗ₖ T) *
          (((1 : Matrix X X ℂ) ⊗ₖ ((E * Eᴴ) ⊗ₖ (1 : Matrix B B ℂ))) * successiveCablePassage f g *
          ((E ⊗ₖ (1 : Matrix B B ℂ)) ⊗ₖ (1 : Matrix X X ℂ))) := by
        rw [CF]; simp only [Matrix.mul_assoc]
    _ = ((1 : Matrix X X ℂ) ⊗ₖ ((1 : Matrix B B ℂ) ⊗ₖ E)ᴴ) * ((1 : Matrix X X ℂ) ⊗ₖ T) *
          ((1 : Matrix X X ℂ) ⊗ₖ (E ⊗ₖ (1 : Matrix B B ℂ))) *
          (((1 : Matrix X X ℂ) ⊗ₖ (Eᴴ ⊗ₖ (1 : Matrix B B ℂ))) * successiveCablePassage f g *
          ((E ⊗ₖ (1 : Matrix B B ℂ)) ⊗ₖ (1 : Matrix X X ℂ))) := by
        rw [hK4, ← hK41]; simp only [Matrix.mul_assoc]

end Compress

section Runs

variable {ι W : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W]

/-- **(14.yb) as a slide**: if a wire with the passages `L` of the left colour and `R` of the right colour runs from
`a` to `b`, then the passage of `C^{∘b}` is carried from that of `C^{∘a}`, the right colour passing the wire by `R`
and the left colour by `g`. -/
theorem slide_crossing_of_runsFrom {C : Matrix ι ι ℂ} {L R : ι → ι → Matrix W W ℂ} {a b : ℤ}
    (h : StepsRuns.RunsFrom C L R a b) {g : Matrix (W × ι) (ι × W) ℂ} (hg : ∀ z x, passageBlock g z x = L z x) :
    Slide (StepsSquareClassRight.blockPass R) g (crossing C a) (crossing C b) := by
  rw [slide_iff]
  intro x' b' a' a₀ b₀ x
  have e := congrFun (congrFun (h b' a' a₀ b₀) x') x
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at e
  simp only [hg, StepsSquareClassRight.passageBlock_blockPass, crossing]
  rw [e, Finset.sum_comm]

end Runs

section Squares

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} (D : FramedProductData P R)

local notation "emb" => D.presentation.field.complexEmbedding

variable {Cl : Type} [Fintype Cl] [DecidableEq Cl]

/-- **The range of the squares carries `c_a` to `c_{a-2}`** (Lemma 14.24 (c)): if `W^{(a)}` with the passages
`L^{(a)}`, `R^{(a)}` of the two colours runs from `a` to `a - 2`, and `R^{(a)}` commutes with the projection onto the
wire of the square classes, then `c_{a-2}` is carried from `c_a` through `W^{(a)}`, the wire of the square classes
passing it by `τ^{(a)}` and the left colour by `L^{(a)}`. -/
theorem slide_cu (Q : StepsSquareRange.SquareClasses (blockMatrix D) Cl) {period : ℕ} (periodPositive : 0 < period)
    (positive : 0 < q) (torsion : ∀ i j, D.presentation.block i j ^ period = 1) (a : ℤ)
    (runs : StepsRuns.RunsFrom (blockMatrix D) (Q.Lsq a) (Q.Rsq a) a (a - 2))
    (comm : ((1 : Matrix Cl Cl ℂ) ⊗ₖ (Q.eD * Q.eDᴴ)) * StepsSquareClassRight.blockPass (Q.Rsq a) =
      StepsSquareClassRight.blockPass (Q.Rsq a) * ((Q.eD * Q.eDᴴ) ⊗ₖ (1 : Matrix Cl Cl ℂ))) :
    Slide (StepsSquareClassWire.squareTau D Q a) (StepsSquareRange.passL D periodPositive Q a) (Q.cuMat a)
      (Q.cuMat (a - 2)) :=
  slide_compress Q.eD_iso (commutesOn_of_mul comm)
    (slide_crossing_of_runsFrom runs (StepsSquareRange.passL_block D positive periodPositive torsion Q a))

end Squares

end SymPlGH.Paper.LabelWiresSquares
