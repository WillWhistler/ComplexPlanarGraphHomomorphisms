module

public import SymPlGH.Decision.Spaces.Pair.BalFlat
public import SymPlGH.Evaluation.Odd.Structure.Opened

/-!
# A special dagger Frobenius algebra on a letter of the balanced word category (Lemma 15.17)

Lemma 15.17 (`N := F(A_L)` with the product `F(μ_(A_L))` and the unit `F(η)`;
in the proof, `m_abs` is special. It is a dagger Frobenius product as well) and Section 44
(equalities of actual matrices are checked in these conventions).

A product and a unit of a letter `a` of `BalObj A`, given by matrices in the Kronecker coordinates of
the letter (`FlatFrobeniusData`): a product `mF` on two copies of the letter, balanced over the
reference and intertwining the outer actions, a unit `eF` from the coordinates of the reference
intertwining the actions, with the matrix laws (associativity on the balanced range, the unit laws as
the two actions, specialness, Frobenius). `FlatFrobeniusData.frobeniusAlgebra` is the special dagger
Frobenius algebra of `BalObj A` on the one-letter word, with flat product `mF` and flat unit `eF`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory Matrix
open SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat SymPlGH.Decision.Spaces.Pair
open SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Structure SymPlGH.Decision.Spaces.Pair.BalObj
open scoped Kronecker

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} {L : Type}
  (A : L → BimCat F) (a : L)

section Steps

variable {m n t t' : Type*} [Fintype m] [Fintype n] [Fintype t] [Fintype t']

/-- Matrix step for associativity of the flat multiplication. -/
theorem flat_assoc_step {mF : Matrix m n ℂ} {M1 : Matrix n t ℂ} {M2 : Matrix n t' ℂ}
    {S : Matrix t' t ℂ} {P2 : Matrix n n ℂ} {P3 : Matrix t t ℂ} (k : M1 * P3 = P2 * M1)
    (b : mF * P2 = mF) (h : mF * M1 = mF * M2 * S) :
    mF * (M1 * P3) = mF * (P2 * M2) * (S * P3) := by
  rw [k, ← Matrix.mul_assoc, b, ← Matrix.mul_assoc mF P2, b, ← Matrix.mul_assoc, ← h,
    Matrix.mul_assoc, k, ← Matrix.mul_assoc, b]

/-- Matrix step for the Frobenius law of the flat multiplication. -/
theorem flat_frobenius_step {mF : Matrix m n ℂ} {M1 : Matrix n t ℂ} {M2 : Matrix t' n ℂ}
    {S : Matrix t' t ℂ} {P2 : Matrix n n ℂ} {P3 : Matrix t t ℂ} {P3' : Matrix t' t'  ℂ}
    (hc : P3 * Sᴴ = Sᴴ * P3') (i3 : P3 * P3 = P3) (k : M1 * P3 = P2 * M1)
    (fr : M1 * Sᴴ * M2 = mFᴴ * mF) (h : P2 * mFᴴ = mFᴴ) :
    M1 * P3 * (P3 * Sᴴ) * (P3' * M2) = mFᴴ * mF := by
  calc M1 * P3 * (P3 * Sᴴ) * (P3' * M2) = M1 * P3 * (P3 * (Sᴴ * P3') * M2) := by
        simp only [Matrix.mul_assoc]
    _ = M1 * P3 * P3 * P3 * Sᴴ * M2 := by rw [← hc]; simp only [Matrix.mul_assoc]
    _ = P2 * (M1 * Sᴴ * M2) := by
        rw [Matrix.mul_assoc M1 P3 P3, i3, Matrix.mul_assoc M1 P3 P3, i3, k]
        simp only [Matrix.mul_assoc]
    _ = mFᴴ * mF := by rw [fr, ← Matrix.mul_assoc, h]

end Steps

/-- The one-letter word. -/
abbrev letterObj : BalObj A := ⟨Word.letter a⟩

/-- The empty word. -/
abbrev emptyObj : BalObj A := ⟨Word.empty⟩

/-- The balancing projection of a single letter is the identity. -/
theorem bP_letter : bP A (Word.letter a) = 1 := rfl

/-- The balancing projection of a two-letter word as a sum of Kronecker products of actions of the
    basis. -/
theorem bP_pair : bP A ((Word.letter a).tensor (Word.letter a)) =
    ∑ i, (A a).bim.right (MulOpposite.op (F.b i)) ⊗ₖ (A a).bim.left (F.b i) := by
  simp [bP, BimTree.P]
  rfl

/-- Balancing projections of words are idempotent. -/
theorem bP_idem (W : Word L) : bP A W * bP A W = bP A W := by
  have h := bQ_range (⟨W⟩ : BalObj A)
  have hi := bQ_iso (⟨W⟩ : BalObj A)
  change bP A W * bP A W = bP A W
  rw [← h, Matrix.mul_assoc, ← Matrix.mul_assoc (bQ _)ᴴ, hi, Matrix.one_mul]

/-- Balancing projections of words are self-adjoint. -/
theorem bP_herm (W : Word L) : (bP A W)ᴴ = bP A W := by
  have h := bQ_range (⟨W⟩ : BalObj A)
  change (bP A W)ᴴ = bP A W
  rw [← h, conjTranspose_mul, conjTranspose_conjTranspose]

/-- The balancing of the reference with a letter is the product of the adjoint of the action with
the action. -/
theorem bP_empty_letter : bP A ((Word.empty : Word L).tensor (Word.letter a)) =
    (actL (A a))ᴴ * actL (A a) := by
  rw [actL_adj_mul]
  simp [bP, BimTree.P, RefBimodule.balancing, RefFrobenius.toSeparability]
  rfl

/-- The balancing projection of a letter followed by the empty word is the range projection of the
    right action map. -/
theorem bP_letter_empty : bP A ((Word.letter a).tensor (Word.empty : Word L)) =
    (actR (A a))ᴴ * actR (A a) := by
  rw [actR_adj_mul]
  simp [bP, BimTree.P, RefBimodule.balancing, RefFrobenius.toSeparability]
  rfl

/-- **Flat data of a special dagger Frobenius algebra on a letter.** -/
structure FlatFrobeniusData where
  mF : Matrix (A a).bim.ι ((A a).bim.ι × (A a).bim.ι) ℂ
  eF : Matrix (A a).bim.ι (Fin F.k) ℂ
  bal : mF * bP A ((Word.letter a).tensor (Word.letter a)) = mF
  mulL : ∀ x, mF * ((A a).bim.left x ⊗ₖ (1 : Matrix (A a).bim.ι (A a).bim.ι ℂ)) =
    (A a).bim.left x * mF
  mulR : ∀ y, mF * ((1 : Matrix (A a).bim.ι (A a).bim.ι ℂ) ⊗ₖ (A a).bim.right y) =
    (A a).bim.right y * mF
  unitL : ∀ x, eF * (unitObj F).bim.left x = (A a).bim.left x * eF
  unitR : ∀ y, eF * (unitObj F).bim.right y = (A a).bim.right y * eF
  assoc : mF * (mF ⊗ₖ (1 : Matrix (A a).bim.ι (A a).bim.ι ℂ)) =
    mF * ((1 : Matrix (A a).bim.ι (A a).bim.ι ℂ) ⊗ₖ mF) *
      OrderedCoordinateMatrix.ofEquiv (Equiv.prodAssoc (A a).bim.ι (A a).bim.ι (A a).bim.ι)
  actLeft : mF * (eF ⊗ₖ (1 : Matrix (A a).bim.ι (A a).bim.ι ℂ)) = actL (A a)
  actRight : mF * ((1 : Matrix (A a).bim.ι (A a).bim.ι ℂ) ⊗ₖ eF) = actR (A a)
  special : mF * mFᴴ = 1
  frobenius : (mF ⊗ₖ (1 : Matrix (A a).bim.ι (A a).bim.ι ℂ)) *
      (OrderedCoordinateMatrix.ofEquiv (Equiv.prodAssoc (A a).bim.ι (A a).bim.ι (A a).bim.ι))ᴴ *
      ((1 : Matrix (A a).bim.ι (A a).bim.ι ℂ) ⊗ₖ mFᴴ) = mFᴴ * mF

variable {A a}

/-- The flat matrix of `f ▷ a` is the Kronecker product with the identity followed by the balancing
    projection. -/
theorem bflat_whiskerRight_letter {X : BalObj A} (f : X ⟶ letterObj A a) :
    bflat (f ▷ letterObj A a) =
      (bflat f ⊗ₖ (1 : Matrix (A a).bim.ι (A a).bim.ι ℂ)) * bP A (X.word.tensor (Word.letter a)) := by
  rw [← MonoidalCategory.tensorHom_id, bflat_tensor', bflat_id]
  rfl

/-- The flat matrix of `a ◁ f` for a two-letter target, through the balancing projection. -/
theorem bflat_whiskerLeft_letter {X : BalObj A} (f : X ⟶ letterObj A a ⊗ letterObj A a) :
    bflat (letterObj A a ◁ f) = bP A ((Word.letter a).tensor ((Word.letter a).tensor (Word.letter a))) *
      ((1 : Matrix (A a).bim.ι (A a).bim.ι ℂ) ⊗ₖ bflat f) := by
  rw [← MonoidalCategory.id_tensorHom, bflat_tensor, bflat_id]
  rfl

/-- The flat matrix of `a ◁ f` for a one-letter target, through the balancing projection. -/
theorem bflat_whiskerLeft_letter' {X : BalObj A} (f : X ⟶ letterObj A a) :
    bflat (letterObj A a ◁ f) = bP A ((Word.letter a).tensor (Word.letter a)) *
      ((1 : Matrix (A a).bim.ι (A a).bim.ι ℂ) ⊗ₖ bflat f) := by
  rw [← MonoidalCategory.id_tensorHom, bflat_tensor, bflat_id]
  rfl

/-- The left action map of a letter is the left action map of its bimodule. -/
theorem bActL_letter : bActL (letterObj A a) = actL (A a) := by
  unfold bActL
  change 1 * actL (A a) * ((1 : Matrix (Fin F.k) (Fin F.k) ℂ) ⊗ₖ (1 : Matrix (A a).bim.ι (A a).bim.ι ℂ))ᴴ = _
  rw [one_kronecker_one, conjTranspose_one, Matrix.one_mul, Matrix.mul_one]

/-- The right action map of a letter is the right action map of its bimodule. -/
theorem bActR_letter : bActR (letterObj A a) = actR (A a) := by
  unfold bActR
  change 1 * actR (A a) * ((1 : Matrix (A a).bim.ι (A a).bim.ι ℂ) ⊗ₖ (1 : Matrix (Fin F.k) (Fin F.k) ℂ))ᴴ = _
  rw [one_kronecker_one, conjTranspose_one, Matrix.one_mul, Matrix.mul_one]

/-- The permutation of the coordinates of three letters commutes the balancing projections. -/
theorem prodAssoc_bP :
    OrderedCoordinateMatrix.ofEquiv (Equiv.prodAssoc (A a).bim.ι (A a).bim.ι (A a).bim.ι) *
        bP A (((Word.letter a).tensor (Word.letter a)).tensor (Word.letter a)) =
      bP A ((Word.letter a).tensor ((Word.letter a).tensor (Word.letter a))) *
        OrderedCoordinateMatrix.ofEquiv (Equiv.prodAssoc (A a).bim.ι (A a).bim.ι (A a).bim.ι) :=
  (BimTree.Shift.assoc (.leaf (A a)) (.leaf (A a)) (.leaf (A a))).P_comm

namespace FlatFrobeniusData

variable (D : FlatFrobeniusData A a)

/-- The flat multiplication absorbs the balancing projection. -/
theorem mF_bP : D.mF * bP A ((Word.letter a).tensor (Word.letter a)) = D.mF := D.bal

/-- The balancing projection fixes the adjoint flat multiplication. -/
theorem bP_mF_adj : bP A ((Word.letter a).tensor (Word.letter a)) * D.mFᴴ = D.mFᴴ := by
  conv_rhs => rw [← D.bal]
  rw [conjTranspose_mul, bP_herm]

/-- The product on the first two of three letters passes the balancing projections. -/
theorem mF_one_bP3 :
    (D.mF ⊗ₖ (1 : Matrix (A a).bim.ι (A a).bim.ι ℂ)) *
        bP A (((Word.letter a).tensor (Word.letter a)).tensor (Word.letter a)) =
      bP A ((Word.letter a).tensor (Word.letter a)) *
        (D.mF ⊗ₖ (1 : Matrix (A a).bim.ι (A a).bim.ι ℂ)) := by
  have h3 : bP A (((Word.letter a).tensor (Word.letter a)).tensor (Word.letter a)) =
      ∑ i, (((1 : Matrix (A a).bim.ι (A a).bim.ι ℂ) ⊗ₖ (A a).bim.right (MulOpposite.op (F.b i))) *
        bP A ((Word.letter a).tensor (Word.letter a))) ⊗ₖ ((A a).bim.left (F.b i) * 1) := rfl
  calc _ = ∑ i, ((A a).bim.right (MulOpposite.op (F.b i)) * D.mF) ⊗ₖ (A a).bim.left (F.b i) := by
        rw [h3, Matrix.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← mul_kronecker_mul, ← Matrix.mul_assoc, D.mulR, Matrix.mul_assoc, D.mF_bP,
          Matrix.one_mul, Matrix.mul_one]
    _ = _ := by
        rw [bP_pair, Matrix.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← mul_kronecker_mul, Matrix.mul_one]

/-- The flat product as a map of the balanced word category. -/
def mulHom : letterObj A a ⊗ letterObj A a ⟶ letterObj A a :=
  ((exists_bflat_iff (X := letterObj A a ⊗ letterObj A a) (Y := letterObj A a) D.mF).mpr
    ⟨by change 1 * D.mF * _ = D.mF; rw [Matrix.one_mul]; exact D.bal,
     fun x => D.mulL x, fun y => D.mulR y⟩).choose

/-- The flat matrix of the multiplication is the flat multiplication. -/
theorem bflat_mulHom : bflat D.mulHom = D.mF :=
  ((exists_bflat_iff (X := letterObj A a ⊗ letterObj A a) (Y := letterObj A a) D.mF).mpr
    ⟨by change 1 * D.mF * _ = D.mF; rw [Matrix.one_mul]; exact D.bal,
     fun x => D.mulL x, fun y => D.mulR y⟩).choose_spec

/-- The flat unit as a map of the balanced word category. -/
def unitHom : 𝟙_ (BalObj A) ⟶ letterObj A a :=
  ((exists_bflat_iff (X := 𝟙_ (BalObj A)) (Y := letterObj A a) D.eF).mpr
    ⟨by change 1 * D.eF * 1 = D.eF; rw [Matrix.one_mul, Matrix.mul_one],
     fun x => D.unitL x, fun y => D.unitR y⟩).choose

/-- The flat matrix of the unit is the flat unit. -/
theorem bflat_unitHom : bflat D.unitHom = D.eF :=
  ((exists_bflat_iff (X := 𝟙_ (BalObj A)) (Y := letterObj A a) D.eF).mpr
    ⟨by change 1 * D.eF * 1 = D.eF; rw [Matrix.one_mul, Matrix.mul_one],
     fun x => D.unitL x, fun y => D.unitR y⟩).choose_spec

/-- The multiplication on the letter is associative. -/
theorem mul_assoc' : (D.mulHom ▷ letterObj A a) ≫ D.mulHom =
    (α_ (letterObj A a) (letterObj A a) (letterObj A a)).hom ≫ (letterObj A a ◁ D.mulHom) ≫
      D.mulHom := by
  apply bflat_injective
  rw [bflat_comp, bflat_comp, bflat_comp, bflat_associator, bflat_whiskerRight_letter,
    bflat_whiskerLeft_letter', bflat_mulHom]
  change D.mF * ((D.mF ⊗ₖ 1) *
      bP A (((Word.letter a).tensor (Word.letter a)).tensor (Word.letter a))) =
    D.mF * (bP A ((Word.letter a).tensor (Word.letter a)) * (1 ⊗ₖ D.mF)) *
      (OrderedCoordinateMatrix.ofEquiv (Equiv.prodAssoc (A a).bim.ι (A a).bim.ι (A a).bim.ι) *
        bP A (((Word.letter a).tensor (Word.letter a)).tensor (Word.letter a)))
  exact flat_assoc_step D.mF_one_bP3 D.mF_bP D.assoc

/-- The unit on the letter is a left unit. -/
theorem unit_mul : (λ_ (letterObj A a)).inv ≫ (D.unitHom ▷ letterObj A a) ≫ D.mulHom =
    𝟙 (letterObj A a) := by
  rw [Iso.inv_comp_eq, Category.comp_id]
  apply bflat_injective
  rw [bflat_comp, bflat_whiskerRight_letter, bflat_leftUnitor, bActL_letter, bflat_mulHom,
    bflat_unitHom, ← Matrix.mul_assoc, D.actLeft]
  rfl

/-- The unit on the letter is a right unit. -/
theorem mul_unit : (ρ_ (letterObj A a)).inv ≫ (letterObj A a ◁ D.unitHom) ≫ D.mulHom =
    𝟙 (letterObj A a) := by
  rw [Iso.inv_comp_eq, Category.comp_id]
  apply bflat_injective
  rw [bflat_comp, bflat_rightUnitor, bActR_letter, bflat_mulHom, ← MonoidalCategory.id_tensorHom,
    bflat_tensor', bflat_id, bflat_unitHom, ← Matrix.mul_assoc]
  change D.mF * (1 ⊗ₖ D.eF) * _ = _
  rw [D.actRight]
  rfl

/-- The algebra on the letter is special. -/
theorem special' : (BalObj.monoidalDagger A).adjoint D.mulHom ≫ D.mulHom = 𝟙 (letterObj A a) := by
  apply bflat_injective
  rw [bflat_comp, bflat_adjoint, bflat_mulHom, bflat_id, D.special]
  rfl

/-- The algebra on the letter satisfies the Frobenius law. -/
theorem frobenius' : (letterObj A a ◁ (BalObj.monoidalDagger A).adjoint D.mulHom) ≫
      (α_ (letterObj A a) (letterObj A a) (letterObj A a)).inv ≫ (D.mulHom ▷ letterObj A a) =
    D.mulHom ≫ (BalObj.monoidalDagger A).adjoint D.mulHom := by
  apply bflat_injective
  rw [← (BalObj.monoidalDagger A).adjoint_associator]
  rw [bflat_comp, bflat_comp, bflat_comp, bflat_adjoint, bflat_adjoint, bflat_associator,
    bflat_whiskerRight_letter, bflat_whiskerLeft_letter, bflat_adjoint, bflat_mulHom]
  have hc := congrArg conjTranspose (prodAssoc_bP (A := A) (a := a))
  rw [conjTranspose_mul, conjTranspose_mul, bP_herm, bP_herm] at hc
  change (D.mF ⊗ₖ 1) * bP A (((Word.letter a).tensor (Word.letter a)).tensor (Word.letter a)) *
      (OrderedCoordinateMatrix.ofEquiv (Equiv.prodAssoc (A a).bim.ι (A a).bim.ι (A a).bim.ι) *
        bP A (((Word.letter a).tensor (Word.letter a)).tensor (Word.letter a)))ᴴ *
      (bP A ((Word.letter a).tensor ((Word.letter a).tensor (Word.letter a))) * (1 ⊗ₖ D.mFᴴ)) =
    D.mFᴴ * D.mF
  rw [conjTranspose_mul, bP_herm]
  have i3 := bP_idem A (((Word.letter a).tensor (Word.letter a)).tensor (Word.letter a))
  have k := D.mF_one_bP3
  have fr := D.frobenius
  have h2 := D.bP_mF_adj
  exact flat_frobenius_step hc i3 k fr h2

/-- **The special dagger Frobenius algebra of the balanced word category on a letter**, with flat
product `mF` and flat unit `eF`. -/
def frobeniusAlgebra : FrobeniusAlgebra (BalObj.monoidalDagger A) where
  obj := letterObj A a
  mul := D.mulHom
  unit := D.unitHom
  mul_assoc := D.mul_assoc'
  unit_mul := D.unit_mul
  mul_unit := D.mul_unit
  special := D.special'
  frobenius := D.frobenius'

/-- The flat matrix of the multiplication of the Frobenius algebra is the flat multiplication. -/
theorem bflat_frobeniusAlgebra_mul : bflat D.frobeniusAlgebra.mul = D.mF := D.bflat_mulHom

/-- The flat matrix of the unit of the Frobenius algebra is the flat unit. -/
theorem bflat_frobeniusAlgebra_unit : bflat D.frobeniusAlgebra.unit = D.eF := D.bflat_unitHom

end FlatFrobeniusData

end SymPlGH.Evaluation.Odd.Fine
