module

public import SymPlGH.Evaluation.Odd.Fine.BalFrobenius
public import SymPlGH.Evaluation.Odd.Codes.BimBlockReading
public import SymPlGH.Algebra.SuperStar.FrobeniusReading
public import SymPlGH.Evaluation.Odd.Fine.BalFrobeniusUnit
public import SymPlGH.Evaluation.Odd.Fine.FrobeniusCompress

/-!
# The flat algebra of a special dagger Frobenius algebra on a letter (Lemma 15.17, Lemma 15.21)

Lemma 15.17 (`N := F(A_L)` with the product `F(μ_(A_L))` and the unit `F(η)`;
in the proof, `m_abs` is special. It is a dagger Frobenius product as well), Lemma 15.21 (a special dagger Frobenius
algebra with standard trace) and Section 44 (equalities of actual matrices are checked in
these conventions).

The converse of `FlatFrobeniusData.frobeniusAlgebra`: a product and a unit on a letter of the balanced
word category satisfying the laws of a special dagger Frobenius algebra have flat readings
`mF = bflat μ`, `eF = bflat η` with the flat laws (`FlatFrobeniusData.ofLaws`). The balancing
projections that the flat readings of the whiskered maps carry are absorbed because the flat product
is balanced and intertwines the outer actions (`flat_one_bP3L`, `flat_one_bP3R`).

The flat laws make the coordinates of the letter a special dagger Frobenius matrix algebra
(`FlatFrobeniusData.specialDaggerFrobenius`) with the unit vector `eF ·1`, the coordinates of the
image of `1 ∈ K` (`refOne`): the unit laws are the action laws read at `1 = ∑ τ(b_i) b_i`. In it the
left and right actions of the reference are the multiplications by the image of the reference
(`mul_leftUnit`, `mul_rightUnit`), and the image of `x` is the same vector from both sides
(`left_unitVec_eq_right`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory Matrix
open SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat SymPlGH.Decision.Spaces.Pair
open SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Structure SymPlGH.Decision.Spaces.Pair.BalObj
open SymPlGH.CopyPartition
open scoped Kronecker

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} {L : Type}
  {A : L → BimCat F} {a : L}

section Basic

/-- A flat reading absorbs the balancing projections of its source. -/
theorem bflat_absorb_bP {X Y : BalObj A} (f : X ⟶ Y) : bflat f * bP A X.word = bflat f := by
  unfold bflat bQ bP
  rw [Matrix.mul_assoc, BimTree.Qadj_P]

/-- The balancing projection of a left-bracketed triple letter word is the sum over the basis of
    the two-letter balancing projection, cut by the right action of `b i` on the second letter,
    tensored with the left action of `b i`. -/
theorem bP3L_eq : bP A (((Word.letter a).tensor (Word.letter a)).tensor (Word.letter a)) =
    ∑ i, (((1 : Matrix (A a).bim.ι (A a).bim.ι ℂ) ⊗ₖ (A a).bim.right (MulOpposite.op (F.b i))) *
      bP A ((Word.letter a).tensor (Word.letter a))) ⊗ₖ ((A a).bim.left (F.b i) * 1) := rfl

/-- The balancing projection of a right-bracketed triple letter word is the sum over the basis of
    the right action of `b i` tensored with the two-letter balancing projection cut by the left
    action of `b i` on the first letter. -/
theorem bP3R_eq : bP A ((Word.letter a).tensor ((Word.letter a).tensor (Word.letter a))) =
    ∑ i, ((A a).bim.right (MulOpposite.op (F.b i)) * 1) ⊗ₖ
      (((A a).bim.left (F.b i) ⊗ₖ (1 : Matrix (A a).bim.ι (A a).bim.ι ℂ)) *
        bP A ((Word.letter a).tensor (Word.letter a))) := rfl

variable (F) in
/-- The coordinates of `1 ∈ K` in the regular bimodule: `τ(b_i)`. -/
def refOne : Matrix (Fin F.k) Unit ℂ := Matrix.of fun i _ => F.τ (F.b i)

variable (F) in
/-- The coordinates of `x ∈ K` in the regular bimodule: `τ(b_i x)`. -/
def refCoords (x : K) : Matrix (Fin F.k) Unit ℂ := Matrix.of fun i _ => F.τ (F.b i * x)

/-- The reassociation permutation matrix is the code reassociation matrix. -/
theorem assocMat_eq_prodAssoc (X Y Z : Type) [DecidableEq X] [DecidableEq Y] [DecidableEq Z] :
    OrderedCoordinateMatrix.ofEquiv (Equiv.prodAssoc X Y Z) = Codes.assocMat X Y Z :=
  (Codes.assocMat_eq_ofEquiv X Y Z).symm

end Basic

section Absorb

variable (mF : Matrix (A a).bim.ι ((A a).bim.ι × (A a).bim.ι) ℂ)
  (bal : mF * bP A ((Word.letter a).tensor (Word.letter a)) = mF)
  (mulL : ∀ x, mF * ((A a).bim.left x ⊗ₖ (1 : Matrix (A a).bim.ι (A a).bim.ι ℂ)) =
    (A a).bim.left x * mF)
  (mulR : ∀ y, mF * ((1 : Matrix (A a).bim.ι (A a).bim.ι ℂ) ⊗ₖ (A a).bim.right y) =
    (A a).bim.right y * mF)

include bal mulR in
/-- The product on the first two of three letters passes the balancing projections. -/
theorem flat_one_bP3L :
    (mF ⊗ₖ (1 : Matrix (A a).bim.ι (A a).bim.ι ℂ)) *
        bP A (((Word.letter a).tensor (Word.letter a)).tensor (Word.letter a)) =
      bP A ((Word.letter a).tensor (Word.letter a)) * (mF ⊗ₖ (1 : Matrix (A a).bim.ι (A a).bim.ι ℂ)) := by
  calc _ = ∑ i, ((A a).bim.right (MulOpposite.op (F.b i)) * mF) ⊗ₖ (A a).bim.left (F.b i) := by
        rw [bP3L_eq, Matrix.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← mul_kronecker_mul, ← Matrix.mul_assoc, mulR, Matrix.mul_assoc, bal, Matrix.one_mul,
          Matrix.mul_one]
    _ = _ := by
        rw [bP_pair, Matrix.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← mul_kronecker_mul, Matrix.mul_one]

include bal mulL in
/-- The product on the last two of three letters passes the balancing projections. -/
theorem flat_one_bP3R :
    ((1 : Matrix (A a).bim.ι (A a).bim.ι ℂ) ⊗ₖ mF) *
        bP A ((Word.letter a).tensor ((Word.letter a).tensor (Word.letter a))) =
      bP A ((Word.letter a).tensor (Word.letter a)) * ((1 : Matrix (A a).bim.ι (A a).bim.ι ℂ) ⊗ₖ mF) := by
  calc _ = ∑ i, (A a).bim.right (MulOpposite.op (F.b i)) ⊗ₖ ((A a).bim.left (F.b i) * mF) := by
        rw [bP3R_eq, Matrix.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← mul_kronecker_mul, ← Matrix.mul_assoc mF, mulL, Matrix.mul_assoc, bal, Matrix.one_mul,
          Matrix.mul_one]
    _ = _ := by
        rw [bP_pair, Matrix.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← mul_kronecker_mul, Matrix.mul_one]

end Absorb

section Steps

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The Frobenius law without the balancing projections, from the projected one. -/
theorem frob_core (m : Matrix ι (ι × ι) ℂ) (P2 : Matrix (ι × ι) (ι × ι) ℂ)
    (P3L : Matrix ((ι × ι) × ι) ((ι × ι) × ι) ℂ) (P3R : Matrix (ι × (ι × ι)) (ι × (ι × ι)) ℂ)
    (σ : Matrix (ι × (ι × ι)) ((ι × ι) × ι) ℂ) (hc : P3L * σᴴ = σᴴ * P3R) (i3 : P3L * P3L = P3L)
    (i3' : P3R * P3R = P3R) (kR' : P3R * ((1 : Matrix ι ι ℂ) ⊗ₖ mᴴ) = ((1 : Matrix ι ι ℂ) ⊗ₖ mᴴ) * P2)
    (hbal : (m ⊗ₖ (1 : Matrix ι ι ℂ)) * σᴴ * ((1 : Matrix ι ι ℂ) ⊗ₖ mᴴ) * P2 =
      (m ⊗ₖ (1 : Matrix ι ι ℂ)) * σᴴ * ((1 : Matrix ι ι ℂ) ⊗ₖ mᴴ))
    (h : (m ⊗ₖ (1 : Matrix ι ι ℂ)) * P3L * (P3L * σᴴ) * (P3R * ((1 : Matrix ι ι ℂ) ⊗ₖ mᴴ)) = mᴴ * m) :
    (m ⊗ₖ (1 : Matrix ι ι ℂ)) * σᴴ * ((1 : Matrix ι ι ℂ) ⊗ₖ mᴴ) = mᴴ * m := by
  have e1 : ((1 : Matrix ι ι ℂ) ⊗ₖ mᴴ) * P2 = P3R * P3R * ((1 : Matrix ι ι ℂ) ⊗ₖ mᴴ) := by
    rw [i3', kR']
  have e2 : σᴴ * P3R = P3L * P3L * σᴴ := by rw [i3, hc]
  rw [← hbal]
  calc (m ⊗ₖ (1 : Matrix ι ι ℂ)) * σᴴ * ((1 : Matrix ι ι ℂ) ⊗ₖ mᴴ) * P2
      = (m ⊗ₖ (1 : Matrix ι ι ℂ)) * σᴴ * (((1 : Matrix ι ι ℂ) ⊗ₖ mᴴ) * P2) := by
        simp only [Matrix.mul_assoc]
    _ = (m ⊗ₖ (1 : Matrix ι ι ℂ)) * σᴴ * (P3R * P3R * ((1 : Matrix ι ι ℂ) ⊗ₖ mᴴ)) := by rw [e1]
    _ = (m ⊗ₖ (1 : Matrix ι ι ℂ)) * (σᴴ * P3R) * (P3R * ((1 : Matrix ι ι ℂ) ⊗ₖ mᴴ)) := by
        simp only [Matrix.mul_assoc]
    _ = (m ⊗ₖ (1 : Matrix ι ι ℂ)) * (P3L * P3L * σᴴ) * (P3R * ((1 : Matrix ι ι ℂ) ⊗ₖ mᴴ)) := by
        rw [e2]
    _ = (m ⊗ₖ (1 : Matrix ι ι ℂ)) * P3L * (P3L * σᴴ) * (P3R * ((1 : Matrix ι ι ℂ) ⊗ₖ mᴴ)) := by
        simp only [Matrix.mul_assoc]
    _ = mᴴ * m := h

/-- The composite `(m ⊗ 1) σᴴ (1 ⊗ mᴴ)` is balanced on the right. -/
theorem frob_bal_core {k : ℕ} (m : Matrix ι (ι × ι) ℂ) (rr ll : Fin k → Matrix ι ι ℂ)
    (σ : Matrix (ι × (ι × ι)) ((ι × ι) × ι) ℂ) (P2 : Matrix (ι × ι) (ι × ι) ℂ)
    (hP2 : P2 = ∑ i, rr i ⊗ₖ ll i) (bal : m * P2 = m)
    (hmL : ∀ i, mᴴ * ll i = (ll i ⊗ₖ (1 : Matrix ι ι ℂ)) * mᴴ)
    (hs : ∀ i, σᴴ * (rr i ⊗ₖ (ll i ⊗ₖ (1 : Matrix ι ι ℂ))) = ((rr i ⊗ₖ ll i) ⊗ₖ (1 : Matrix ι ι ℂ)) * σᴴ) :
    (m ⊗ₖ (1 : Matrix ι ι ℂ)) * σᴴ * ((1 : Matrix ι ι ℂ) ⊗ₖ mᴴ) * P2 =
      (m ⊗ₖ (1 : Matrix ι ι ℂ)) * σᴴ * ((1 : Matrix ι ι ℂ) ⊗ₖ mᴴ) := by
  have step : ∀ i, (m ⊗ₖ (1 : Matrix ι ι ℂ)) * σᴴ * ((1 : Matrix ι ι ℂ) ⊗ₖ mᴴ) * (rr i ⊗ₖ ll i) =
      ((m * (rr i ⊗ₖ ll i)) ⊗ₖ (1 : Matrix ι ι ℂ)) * σᴴ * ((1 : Matrix ι ι ℂ) ⊗ₖ mᴴ) := by
    intro i
    calc (m ⊗ₖ (1 : Matrix ι ι ℂ)) * σᴴ * ((1 : Matrix ι ι ℂ) ⊗ₖ mᴴ) * (rr i ⊗ₖ ll i)
        = (m ⊗ₖ (1 : Matrix ι ι ℂ)) * σᴴ * (((1 : Matrix ι ι ℂ) ⊗ₖ mᴴ) * (rr i ⊗ₖ ll i)) := by
          simp only [Matrix.mul_assoc]
      _ = (m ⊗ₖ (1 : Matrix ι ι ℂ)) * σᴴ *
            ((rr i ⊗ₖ (ll i ⊗ₖ (1 : Matrix ι ι ℂ))) * ((1 : Matrix ι ι ℂ) ⊗ₖ mᴴ)) := by
          rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, hmL]
      _ = (m ⊗ₖ (1 : Matrix ι ι ℂ)) * (σᴴ * (rr i ⊗ₖ (ll i ⊗ₖ (1 : Matrix ι ι ℂ)))) *
            ((1 : Matrix ι ι ℂ) ⊗ₖ mᴴ) := by simp only [Matrix.mul_assoc]
      _ = (m ⊗ₖ (1 : Matrix ι ι ℂ)) * (((rr i ⊗ₖ ll i) ⊗ₖ (1 : Matrix ι ι ℂ)) * σᴴ) *
            ((1 : Matrix ι ι ℂ) ⊗ₖ mᴴ) := by rw [hs i]
      _ = _ := by rw [← Matrix.mul_assoc (m ⊗ₖ (1 : Matrix ι ι ℂ)), ← mul_kronecker_mul, Matrix.mul_one]
  rw [hP2, Matrix.mul_sum]
  simp only [step]
  rw [← Matrix.sum_mul, ← Matrix.sum_mul, ← bim_sum_kron, ← Matrix.mul_sum, ← hP2, bal]

/-- The reassociation commutes with Kronecker products, read through the adjoint. -/
theorem assocMat_adj_kron (a b c : Matrix ι ι ℂ) :
    (Codes.assocMat ι ι ι)ᴴ * (a ⊗ₖ (b ⊗ₖ c)) = ((a ⊗ₖ b) ⊗ₖ c) * (Codes.assocMat ι ι ι)ᴴ := by
  have k := Codes.kron_assocMat a b c
  calc (Codes.assocMat ι ι ι)ᴴ * (a ⊗ₖ (b ⊗ₖ c))
      = (Codes.assocMat ι ι ι)ᴴ * ((a ⊗ₖ (b ⊗ₖ c)) * Codes.assocMat ι ι ι) * (Codes.assocMat ι ι ι)ᴴ := by
        simp only [Matrix.mul_assoc, Codes.BlockReading.assocMat_mul_adjoint, Matrix.mul_one]
    _ = (Codes.assocMat ι ι ι)ᴴ * (Codes.assocMat ι ι ι * ((a ⊗ₖ b) ⊗ₖ c)) * (Codes.assocMat ι ι ι)ᴴ := by
        rw [k]
    _ = _ := by rw [Codes.assocMat_cancel]

end Steps

namespace FlatFrobeniusData

section OfLaws

variable (mul : letterObj A a ⊗ letterObj A a ⟶ letterObj A a) (unit : 𝟙_ (BalObj A) ⟶ letterObj A a)

/-- The flat matrix of a balanced map is cut by the balancing projections and commutes with the
    actions. -/
theorem bflat_props {X Y : BalObj A} (f : X ⟶ Y) :
    bP A Y.word * bflat f * bP A X.word = bflat f ∧
      (∀ x : K, bflat f * bL A X.word x = bL A Y.word x * bflat f) ∧
        ∀ y : Kᵐᵒᵖ, bflat f * bR A X.word y = bR A Y.word y * bflat f :=
  (exists_bflat_iff (bflat f)).mp ⟨f, rfl⟩

/-- **The flat data of a special dagger Frobenius algebra on a letter.** -/
def ofLaws
    (hassoc : (mul ▷ letterObj A a) ≫ mul =
      (α_ (letterObj A a) (letterObj A a) (letterObj A a)).hom ≫ (letterObj A a ◁ mul) ≫ mul)
    (hunitL : (λ_ (letterObj A a)).inv ≫ (unit ▷ letterObj A a) ≫ mul = 𝟙 (letterObj A a))
    (hunitR : (ρ_ (letterObj A a)).inv ≫ (letterObj A a ◁ unit) ≫ mul = 𝟙 (letterObj A a))
    (hsp : (BalObj.monoidalDagger A).adjoint mul ≫ mul = 𝟙 (letterObj A a))
    (hfrob : (letterObj A a ◁ (BalObj.monoidalDagger A).adjoint mul) ≫
      (α_ (letterObj A a) (letterObj A a) (letterObj A a)).inv ≫ (mul ▷ letterObj A a) =
        mul ≫ (BalObj.monoidalDagger A).adjoint mul) :
    FlatFrobeniusData A a := by
  have bal : bflat mul * bP A ((Word.letter a).tensor (Word.letter a)) = bflat mul := bflat_absorb_bP mul
  have mulL : ∀ x, bflat mul * ((A a).bim.left x ⊗ₖ (1 : Matrix (A a).bim.ι (A a).bim.ι ℂ)) =
      (A a).bim.left x * bflat mul := fun x => (bflat_props mul).2.1 x
  have mulR : ∀ y, bflat mul * ((1 : Matrix (A a).bim.ι (A a).bim.ι ℂ) ⊗ₖ (A a).bim.right y) =
      (A a).bim.right y * bflat mul := fun y => (bflat_props mul).2.2 y
  have unitL : ∀ x, bflat unit * (unitObj F).bim.left x = (A a).bim.left x * bflat unit :=
    fun x => (bflat_props unit).2.1 x
  have unitR : ∀ y, bflat unit * (unitObj F).bim.right y = (A a).bim.right y * bflat unit :=
    fun y => (bflat_props unit).2.2 y
  have kL := flat_one_bP3L (bflat mul) bal mulR
  have kR := flat_one_bP3R (bflat mul) bal mulL
  have hσ := prodAssoc_bP (A := A) (a := a)
  refine
    { mF := bflat mul
      eF := bflat unit
      bal := bal
      mulL := mulL
      mulR := mulR
      unitL := unitL
      unitR := unitR
      assoc := ?_
      actLeft := ?_
      actRight := ?_
      special := ?_
      frobenius := ?_ }
  · -- associativity
    have h := congrArg bflat hassoc
    rw [bflat_comp, bflat_comp, bflat_comp, bflat_associator, bflat_whiskerRight_letter,
      bflat_whiskerLeft_letter'] at h
    change bflat mul * ((bflat mul ⊗ₖ 1) *
        bP A (((Word.letter a).tensor (Word.letter a)).tensor (Word.letter a))) =
      bflat mul * (bP A ((Word.letter a).tensor (Word.letter a)) * (1 ⊗ₖ bflat mul)) *
        (OrderedCoordinateMatrix.ofEquiv (Equiv.prodAssoc (A a).bim.ι (A a).bim.ι (A a).bim.ι) *
          bP A (((Word.letter a).tensor (Word.letter a)).tensor (Word.letter a))) at h
    rw [kL, ← Matrix.mul_assoc, bal, ← Matrix.mul_assoc (bflat mul) _ (1 ⊗ₖ bflat mul), bal, hσ,
      ← Matrix.mul_assoc, Matrix.mul_assoc (bflat mul) (1 ⊗ₖ bflat mul), kR, ← Matrix.mul_assoc,
      bal] at h
    exact h
  · -- the left unit
    have h := hunitL
    rw [Iso.inv_comp_eq, Category.comp_id] at h
    have h2 := congrArg bflat h
    rw [bflat_comp, bflat_whiskerRight_letter, bflat_leftUnitor, bActL_letter] at h2
    have hb0 := bP_empty_letter (A := A) (a := a)
    have e1 : (bflat unit ⊗ₖ (1 : Matrix (A a).bim.ι (A a).bim.ι ℂ)) *
        bP A ((Word.empty : Word L).tensor (Word.letter a)) =
        bP A ((Word.letter a).tensor (Word.letter a)) *
          (bflat unit ⊗ₖ (1 : Matrix (A a).bim.ι (A a).bim.ι ℂ)) := by
      have h0 : bP A ((Word.empty : Word L).tensor (Word.letter a)) =
          ∑ i, ((unitObj F).bim.right (MulOpposite.op (F.b i)) * 1) ⊗ₖ ((A a).bim.left (F.b i) * 1) := rfl
      rw [h0, Matrix.mul_sum, bP_pair, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.mul_one, Matrix.mul_one, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul,
        Matrix.mul_one, unitR]
    change bflat mul * ((bflat unit ⊗ₖ 1) * bP A ((Word.empty : Word L).tensor (Word.letter a))) =
      actL (A a) * bP A ((Word.empty : Word L).tensor (Word.letter a)) at h2
    rw [e1, ← Matrix.mul_assoc, bal, hb0, ← Matrix.mul_assoc, actL_mul_adj, Matrix.one_mul] at h2
    exact h2
  · -- the right unit
    have h := hunitR
    rw [Iso.inv_comp_eq, Category.comp_id] at h
    have h2 := congrArg bflat h
    rw [bflat_comp, bflat_rightUnitor, bActR_letter, ← MonoidalCategory.id_tensorHom, bflat_tensor',
      bflat_id] at h2
    have hb0 := bP_letter_empty (A := A) (a := a)
    have e1 : ((1 : Matrix (A a).bim.ι (A a).bim.ι ℂ) ⊗ₖ bflat unit) *
        bP A ((Word.letter a).tensor (Word.empty : Word L)) =
        bP A ((Word.letter a).tensor (Word.letter a)) *
          ((1 : Matrix (A a).bim.ι (A a).bim.ι ℂ) ⊗ₖ bflat unit) := by
      have h0 : bP A ((Word.letter a).tensor (Word.empty : Word L)) =
          ∑ i, ((A a).bim.right (MulOpposite.op (F.b i)) * 1) ⊗ₖ ((unitObj F).bim.left (F.b i) * 1) := rfl
      rw [h0, Matrix.mul_sum, bP_pair, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.mul_one, Matrix.mul_one, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul,
        Matrix.mul_one, unitL]
    change bflat mul * ((1 ⊗ₖ bflat unit) * bP A ((Word.letter a).tensor (Word.empty : Word L))) =
      actR (A a) * bP A ((Word.letter a).tensor (Word.empty : Word L)) at h2
    rw [e1, ← Matrix.mul_assoc, bal, hb0, ← Matrix.mul_assoc, actR_mul_adj, Matrix.one_mul] at h2
    exact h2
  · -- specialness
    have h := congrArg bflat hsp
    rw [bflat_comp, bflat_adjoint, bflat_id] at h
    exact h
  · -- the Frobenius law
    have h := congrArg bflat hfrob
    rw [← (BalObj.monoidalDagger A).adjoint_associator] at h
    rw [bflat_comp, bflat_comp, bflat_comp, bflat_adjoint, bflat_adjoint, bflat_associator,
      bflat_whiskerRight_letter, bflat_whiskerLeft_letter, bflat_adjoint] at h
    have hc : bP A (((Word.letter a).tensor (Word.letter a)).tensor (Word.letter a)) *
        (OrderedCoordinateMatrix.ofEquiv (Equiv.prodAssoc (A a).bim.ι (A a).bim.ι (A a).bim.ι))ᴴ =
        (OrderedCoordinateMatrix.ofEquiv (Equiv.prodAssoc (A a).bim.ι (A a).bim.ι (A a).bim.ι))ᴴ *
          bP A ((Word.letter a).tensor ((Word.letter a).tensor (Word.letter a))) := by
      have := congrArg conjTranspose hσ
      rwa [conjTranspose_mul, conjTranspose_mul, bP_herm, bP_herm] at this
    have kR' : bP A ((Word.letter a).tensor ((Word.letter a).tensor (Word.letter a))) *
        ((1 : Matrix (A a).bim.ι (A a).bim.ι ℂ) ⊗ₖ (bflat mul)ᴴ) =
        ((1 : Matrix (A a).bim.ι (A a).bim.ι ℂ) ⊗ₖ (bflat mul)ᴴ) *
          bP A ((Word.letter a).tensor (Word.letter a)) := by
      have := congrArg conjTranspose kR
      rwa [conjTranspose_mul, conjTranspose_mul, bP_herm, bP_herm, conjTranspose_kronecker,
        conjTranspose_one] at this
    have hmL : ∀ i, (bflat mul)ᴴ * (A a).bim.left (F.b i) =
        ((A a).bim.left (F.b i) ⊗ₖ (1 : Matrix (A a).bim.ι (A a).bim.ι ℂ)) * (bflat mul)ᴴ := fun i => by
      have := congrArg conjTranspose (mulL (F.b i))
      rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one,
        left_b_adj] at this
      exact this.symm
    have hs : ∀ i, (OrderedCoordinateMatrix.ofEquiv
        (Equiv.prodAssoc (A a).bim.ι (A a).bim.ι (A a).bim.ι))ᴴ *
        ((A a).bim.right (MulOpposite.op (F.b i)) ⊗ₖ
          ((A a).bim.left (F.b i) ⊗ₖ (1 : Matrix (A a).bim.ι (A a).bim.ι ℂ))) =
        (((A a).bim.right (MulOpposite.op (F.b i)) ⊗ₖ (A a).bim.left (F.b i)) ⊗ₖ
          (1 : Matrix (A a).bim.ι (A a).bim.ι ℂ)) *
          (OrderedCoordinateMatrix.ofEquiv (Equiv.prodAssoc (A a).bim.ι (A a).bim.ι (A a).bim.ι))ᴴ :=
      fun i => by rw [assocMat_eq_prodAssoc]; exact assocMat_adj_kron _ _ _
    have hbal := frob_bal_core (bflat mul) (fun i => (A a).bim.right (MulOpposite.op (F.b i)))
      (fun i => (A a).bim.left (F.b i))
      (OrderedCoordinateMatrix.ofEquiv (Equiv.prodAssoc (A a).bim.ι (A a).bim.ι (A a).bim.ι))
      (bP A ((Word.letter a).tensor (Word.letter a))) (bP_pair A a) bal hmL hs
    change (bflat mul ⊗ₖ 1) * bP A (((Word.letter a).tensor (Word.letter a)).tensor (Word.letter a)) *
      (OrderedCoordinateMatrix.ofEquiv (Equiv.prodAssoc (A a).bim.ι (A a).bim.ι (A a).bim.ι) *
        bP A (((Word.letter a).tensor (Word.letter a)).tensor (Word.letter a)))ᴴ *
      (bP A ((Word.letter a).tensor ((Word.letter a).tensor (Word.letter a))) * (1 ⊗ₖ (bflat mul)ᴴ)) =
      (bflat mul)ᴴ * bflat mul at h
    rw [conjTranspose_mul, bP_herm] at h
    exact frob_core (bflat mul) _ _ _ _ hc (bP_idem A _) (bP_idem A _) kR' hbal h

end OfLaws

section Matrix

variable (D : FlatFrobeniusData A a)

/-- The unit vector of the flat algebra: the image of `1 ∈ K`. -/
def unitVec : Matrix (A a).bim.ι Unit ℂ := D.eF * refOne F

/-- The left action of `x` on the unit vector of the reference is the coordinate vector of `x`. -/
theorem left_refOne (x : K) : (unitObj F).bim.left x * refOne F = refCoords F x := by
  ext i u
  simp only [refOne, refCoords, Matrix.mul_apply, Matrix.of_apply]
  change ∑ j, F.τ (F.b i * (x * F.b j)) * F.τ (F.b j) = F.τ (F.b i * x)
  have h := F.expand 1
  calc ∑ j, F.τ (F.b i * (x * F.b j)) * F.τ (F.b j)
      = F.τ (F.b i * (x * ∑ j, F.τ (F.b j * 1) • F.b j)) := by
        simp only [Finset.mul_sum, mul_smul_comm, map_sum, map_smul, smul_eq_mul, mul_one]
        exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    _ = F.τ (F.b i * x) := by rw [h, mul_one]

/-- The right action of `x` on the unit vector of the reference is the coordinate vector of `x`. -/
theorem right_refOne (x : K) : (unitObj F).bim.right (MulOpposite.op x) * refOne F = refCoords F x := by
  ext i u
  simp only [refOne, refCoords, Matrix.mul_apply, Matrix.of_apply]
  change ∑ j, F.τ (F.b i * (F.b j * x)) * F.τ (F.b j) = F.τ (F.b i * x)
  have h := F.expand 1
  calc ∑ j, F.τ (F.b i * (F.b j * x)) * F.τ (F.b j)
      = F.τ (F.b i * ((∑ j, F.τ (F.b j * 1) • F.b j) * x)) := by
        simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, map_sum, map_smul,
          smul_eq_mul, mul_one]
        exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    _ = F.τ (F.b i * x) := by rw [h, one_mul]

/-- **The image of `x ∈ K` is the same vector from both sides.** -/
theorem left_unitVec_eq_right (x : K) :
    (A a).bim.left x * D.unitVec = (A a).bim.right (MulOpposite.op x) * D.unitVec := by
  unfold unitVec
  rw [← Matrix.mul_assoc, ← D.unitL, Matrix.mul_assoc, left_refOne, ← Matrix.mul_assoc, ← D.unitR,
    Matrix.mul_assoc, right_refOne]

/-- Entries of the flat multiplication with a left unit inserted. -/
theorem mul_insertLeftUnit_apply (p x : (A a).bim.ι) :
    (D.mF * insertLeftUnit D.unitVec) p x = ∑ j, F.τ (F.b j) * (A a).bim.left (F.b j) p x := by
  have h := congrFun (congrFun D.actLeft p)
  simp only [actL, Matrix.of_apply] at h
  have e : ∀ j, (D.mF * (D.eF ⊗ₖ (1 : Matrix (A a).bim.ι (A a).bim.ι ℂ))) p (j, x) =
      ∑ y, D.mF p (y, x) * D.eF y j := by
    intro j
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  calc (D.mF * insertLeftUnit D.unitVec) p x
      = ∑ y, D.mF p (y, x) * ∑ j, D.eF y j * F.τ (F.b j) := by
        simp only [insertLeftUnit, unitVec, refOne, Matrix.mul_apply, Matrix.submatrix_apply, id,
          kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type, Matrix.of_apply, mul_ite,
          mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    _ = ∑ j, F.τ (F.b j) * ∑ y, D.mF p (y, x) * D.eF y j := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun y _ => by ring
    _ = _ := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← e j, h (j, x)]

/-- Entries of the flat multiplication with a right unit inserted. -/
theorem mul_insertRightUnit_apply (p x : (A a).bim.ι) :
    (D.mF * insertRightUnit D.unitVec) p x =
      ∑ j, F.τ (F.b j) * (A a).bim.right (MulOpposite.op (F.b j)) p x := by
  have h := congrFun (congrFun D.actRight p)
  simp only [actR, Matrix.of_apply] at h
  have e : ∀ j, (D.mF * ((1 : Matrix (A a).bim.ι (A a).bim.ι ℂ) ⊗ₖ D.eF)) p (x, j) =
      ∑ y, D.mF p (x, y) * D.eF y j := by
    intro j
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single x]
    · refine Finset.sum_congr rfl fun y _ => ?_
      simp [kroneckerMap_apply]
    · intro z _ hz
      refine Finset.sum_eq_zero fun y _ => ?_
      simp [kroneckerMap_apply, hz]
    · intro h; exact absurd (Finset.mem_univ _) h
  calc (D.mF * insertRightUnit D.unitVec) p x
      = ∑ y, D.mF p (x, y) * ∑ j, D.eF y j * F.τ (F.b j) := by
        rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single x]
        · refine Finset.sum_congr rfl fun y _ => ?_
          simp [insertRightUnit, unitVec, refOne, Matrix.mul_apply, kroneckerMap_apply]
        · intro z _ hz
          refine Finset.sum_eq_zero fun y _ => ?_
          simp [insertRightUnit, kroneckerMap_apply, hz]
        · intro h; exact absurd (Finset.mem_univ _) h
    _ = ∑ j, F.τ (F.b j) * ∑ y, D.mF p (x, y) * D.eF y j := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun y _ => by ring
    _ = _ := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← e j, h (x, j)]

/-- The flat unit is a left unit for the flat multiplication. -/
theorem leftUnit_eq : D.mF * insertLeftUnit D.unitVec = 1 := by
  ext p x
  rw [D.mul_insertLeftUnit_apply]
  have h := left_expand (A a) 1
  simp only [mul_one, map_one] at h
  rw [h, Matrix.sum_apply]
  simp only [Matrix.smul_apply, smul_eq_mul]

/-- The flat unit is a right unit for the flat multiplication. -/
theorem rightUnit_eq : D.mF * insertRightUnit D.unitVec = 1 := by
  ext p x
  rw [D.mul_insertRightUnit_apply]
  have h := right_expand (A a) 1
  simp only [mul_one, MulOpposite.op_one, map_one] at h
  rw [h, Matrix.sum_apply]
  simp only [Matrix.smul_apply, smul_eq_mul]

/-- **The flat algebra of a special dagger Frobenius algebra on a letter** is a special dagger Frobenius
matrix algebra with the unit vector `eF · 1`. -/
theorem specialDaggerFrobenius : SpecialDaggerFrobeniusMatrix D.mF D.unitVec 1 where
  leftUnit := D.leftUnit_eq
  rightUnit := D.rightUnit_eq
  assoc := by
    rw [Codes.multiplyFirstPair_eq, ← Matrix.mul_assoc, D.assoc, assocMat_eq_prodAssoc,
      Matrix.mul_assoc, Codes.BlockReading.assocMat_mul_adjoint, Matrix.mul_one]
  special := D.special
  frobenius := by
    rw [Codes.multiplyFirstPair_eq, conjTranspose_kronecker, conjTranspose_one, ← D.frobenius,
      assocMat_eq_prodAssoc]

/-- **The left action of the reference is the left multiplication by its image.** -/
theorem mul_leftUnit (x : K) :
    D.mF * insertLeftUnit ((A a).bim.left x * D.unitVec) = (A a).bim.left x := by
  rw [← insertLeftUnit_kron_mul, ← Matrix.mul_assoc, D.mulL, Matrix.mul_assoc, D.leftUnit_eq,
    Matrix.mul_one]

/-- **The right action of the reference is the right multiplication by its image.** -/
theorem mul_rightUnit (x : K) :
    D.mF * insertRightUnit ((A a).bim.right (MulOpposite.op x) * D.unitVec) =
      (A a).bim.right (MulOpposite.op x) := by
  rw [← one_kron_insertRightUnit, ← Matrix.mul_assoc, D.mulR, Matrix.mul_assoc, D.rightUnit_eq,
    Matrix.mul_one]

end Matrix

end FlatFrobeniusData

end SymPlGH.Evaluation.Odd.Fine
