module

public import SymPlGH.Evaluation.Odd.Fine.BalFrobeniusFlat
public import SymPlGH.Evaluation.Odd.Fine.FlatMatrixChart
public import SymPlGH.Evaluation.Odd.Fine.HostStandard

/-!
# Equal closures of a standard Frobenius cup on a letter (Section 15)

The proof of Lemma 15.17 (the fine cups are native trace cups. The two positive closures
agree by the block trace calculation, with the fine reference in place of `R`; both traces of a morphism are
endomorphisms of the unit, scalars on the component, so they agree).

Let `(m, η)` be a special dagger Frobenius algebra on a letter `a` of the balanced word category over the
reference `K`, read flat (`FlatFrobeniusData.ofLaws`: the product `M = bflat m`, the unit vector
`u = bflat η · 1`, the image of `1 ∈ K`), and let its unit be standard, `‖u‖² = dim`. For an arrow `f` of the
letter, with flat reading `F`, the two closures `c (1 ⊗ f) c^*` and `c (f ⊗ 1) c^*` of the cup `c = η m^*` are
arrows of the unit object. Read against the image `1_K` of the unit of the reference (`refOne`), they are
`γ^* (1 ⊗ F) γ` and `γ^* (F ⊗ 1) γ` with the flat cup `γ = M^* u` (`refOne_closureLeft`,
`refOne_closureRight`): the balancing projections are absorbed by the balanced product. A standard unit makes
the flat cup symmetric (`flatCup_symm`, the standardness lemma `frobSt_symm_of_unitNorm` after reindexing by
`Fin n`), and for a symmetric `γ` the two quadratic forms agree (`quadratic_kron_symm`). So when both closures
are scalars, the scalars agree (`closure_scalars_eq`): a scalar `c · 1` reads as `c τ(1)` and `τ(1) = k ≠ 0`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory Matrix
open SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat SymPlGH.Decision.Spaces.Pair
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Pair.BalObj
open SymPlGH.CopyPartition SymPlGH.Algebra.SuperStar
open scoped Kronecker

/-! ### The flat cup of a standard algebra is symmetric -/

section FlatCup

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **The cup of a special dagger Frobenius matrix algebra whose unit has squared norm the dimension is
symmetric** (Lemma 15.17, the standardness lemma, read on any index type). -/
theorem flatCup_symm {M : Matrix ι (ι × ι) ℂ} {u : Matrix ι Unit ℂ} (laws : SpecialDaggerFrobeniusMatrix M u 1)
    (hstd : (uᴴ * u) () () = Fintype.card ι) (a b : ι) : (Mᴴ * u) (a, b) () = (Mᴴ * u) (b, a) () := by
  set e := Fintype.equivFin ι with he
  set W : Matrix ι (Fin (Fintype.card ι)) ℂ := equivUnitary e with hW
  have Wiso : Wᴴ * W = 1 := equivUnitary_iso _
  have Wco : W * Wᴴ = 1 := equivUnitary_coiso _
  have hl : M * ((W * Wᴴ) ⊗ₖ (1 : Matrix ι ι ℂ)) = W * Wᴴ * M := by
    rw [Wco, one_kronecker_one, Matrix.mul_one, Matrix.one_mul]
  have hr : M * ((1 : Matrix ι ι ℂ) ⊗ₖ (W * Wᴴ)) = W * Wᴴ * M := by
    rw [Wco, one_kronecker_one, Matrix.mul_one, Matrix.one_mul]
  have hcol : colOf (fun i => (Wᴴ * u) i ()) = Wᴴ * u := by ext i j; rfl
  have laws' : SpecialDaggerFrobeniusMatrix (Wᴴ * M * (W ⊗ₖ W)) (colOf fun i => (Wᴴ * u) i ()) 1 := by
    rw [hcol]; exact compress_specialDaggerFrobenius laws Wiso hl hr
  have hnorm : star (fun i => (Wᴴ * u) i ()) ⬝ᵥ (fun i => (Wᴴ * u) i ()) = (Fintype.card ι : ℂ) := by
    have h1 : star (fun i => (Wᴴ * u) i ()) ⬝ᵥ (fun i => (Wᴴ * u) i ()) = ((Wᴴ * u)ᴴ * (Wᴴ * u)) () () := by
      simp only [dotProduct, Matrix.mul_apply, conjTranspose_apply, Pi.star_apply]
    rw [h1, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc, ← Matrix.mul_assoc W, Wco,
      Matrix.one_mul, hstd]
  have hprod : (Wᴴ * M * (W ⊗ₖ W))ᴴ * (Wᴴ * u) = (Wᴴ ⊗ₖ Wᴴ) * (Mᴴ * u) := by
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_kronecker, conjTranspose_conjTranspose,
      Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc W, Wco, Matrix.one_mul]
  have hWent : ∀ (k : ι) (a' : Fin (Fintype.card ι)), Wᴴ a' k = if k = e.symm a' then 1 else 0 := by
    intro k a'
    rw [conjTranspose_apply, hW]
    simp only [equivUnitary, Matrix.of_apply]
    by_cases hk : k = e.symm a'
    · subst hk; simp
    · have : e k ≠ a' := fun h => hk (by rw [← h, Equiv.symm_apply_apply])
      simp [hk, this]
  have hent : ∀ (v : Matrix (ι × ι) Unit ℂ) (a' b' : Fin (Fintype.card ι)),
      ((Wᴴ ⊗ₖ Wᴴ) * v) (a', b') () = v (e.symm a', e.symm b') () := by
    intro v a' b'
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [kroneckerMap_apply, hWent, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_eq_single (e.symm a')]
    · simp
    · intro k _ hk
      simp [hk]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have hcup : ∀ a' b', ((Wᴴ * M * (W ⊗ₖ W))ᴴ *ᵥ fun i => (Wᴴ * u) i ()) (a', b') =
      (Mᴴ * u) (e.symm a', e.symm b') () := by
    intro a' b'
    have h := hent (Mᴴ * u) a' b'
    rw [← hprod] at h
    rw [← h]
    simp only [mulVec, dotProduct, Matrix.mul_apply]
  have h := frobSt_symm_of_unitNorm laws' hnorm (e b) (e a)
  rw [← cup_eq_frobSt, ← cup_eq_frobSt, hcup, hcup] at h
  simpa only [Equiv.symm_apply_apply] using h

/-- **The two quadratic forms of a symmetric vector agree**: `γ^* (1 ⊗ F) γ = γ^* (F ⊗ 1) γ` when
`γ(a, b) = γ(b, a)`. -/
theorem quadratic_kron_symm (γ : Matrix (ι × ι) Unit ℂ) (hγ : ∀ a b, γ (a, b) () = γ (b, a) ())
    (F : Matrix ι ι ℂ) :
    (γᴴ * ((1 : Matrix ι ι ℂ) ⊗ₖ F) * γ) () () = (γᴴ * (F ⊗ₖ (1 : Matrix ι ι ℂ)) * γ) () () := by
  have quad : ∀ X : Matrix (ι × ι) (ι × ι) ℂ,
      (γᴴ * X * γ) () () = ∑ p, ∑ q, star (γ p ()) * X p q * γ q () := by
    intro X
    simp only [Matrix.mul_apply, conjTranspose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
  rw [quad, quad]
  refine Fintype.sum_equiv (Equiv.prodComm ι ι) _ _ fun p => ?_
  refine Fintype.sum_equiv (Equiv.prodComm ι ι) _ _ fun q => ?_
  obtain ⟨a, b⟩ := p
  obtain ⟨a', b'⟩ := q
  simp only [Equiv.prodComm_apply, Prod.swap_prod_mk, kroneckerMap_apply]
  rw [hγ b a, hγ b' a']
  ring

end FlatCup

/-! ### The two closures of the cup of a letter, read against the unit of the reference -/

section Closures

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} {L : Type}
  {A : L → BimCat F} {a : L}

/-- **The left closure of the cup, read against `1_K`**, is the quadratic form of `1 ⊗ F` on the flat cup. -/
theorem refOne_closureLeft (mul : letterObj A a ⊗ letterObj A a ⟶ letterObj A a)
    (unit : 𝟙_ (BalObj A) ⟶ letterObj A a) (f : letterObj A a ⟶ letterObj A a) :
    (refOne F)ᴴ * bflat ((unit ≫ (BalObj.monoidalDagger A).adjoint mul) ≫ (letterObj A a ◁ f) ≫
        (BalObj.monoidalDagger A).adjoint (unit ≫ (BalObj.monoidalDagger A).adjoint mul)) * refOne F =
      ((bflat mul)ᴴ * (bflat unit * refOne F))ᴴ * ((1 : Matrix (A a).bim.ι (A a).bim.ι ℂ) ⊗ₖ bflat f) *
        ((bflat mul)ᴴ * (bflat unit * refOne F)) := by
  have hbal : bflat mul * bP A ((Word.letter a).tensor (Word.letter a)) = bflat mul := bflat_absorb_bP mul
  simp only [bflat_comp, bflat_adjoint, bflat_whiskerLeft_letter', conjTranspose_mul,
    conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (bflat mul) (bP A ((Word.letter a).tensor (Word.letter a))), hbal]

/-- **The right closure of the cup, read against `1_K`**, is the quadratic form of `F ⊗ 1` on the flat cup. -/
theorem refOne_closureRight (mul : letterObj A a ⊗ letterObj A a ⟶ letterObj A a)
    (unit : 𝟙_ (BalObj A) ⟶ letterObj A a) (f : letterObj A a ⟶ letterObj A a) :
    (refOne F)ᴴ * bflat ((unit ≫ (BalObj.monoidalDagger A).adjoint mul) ≫ (f ▷ letterObj A a) ≫
        (BalObj.monoidalDagger A).adjoint (unit ≫ (BalObj.monoidalDagger A).adjoint mul)) * refOne F =
      ((bflat mul)ᴴ * (bflat unit * refOne F))ᴴ * (bflat f ⊗ₖ (1 : Matrix (A a).bim.ι (A a).bim.ι ℂ)) *
        ((bflat mul)ᴴ * (bflat unit * refOne F)) := by
  have hbal : bflat mul * bP A ((Word.letter a).tensor (Word.letter a)) = bflat mul := bflat_absorb_bP mul
  have hbal' : bP A ((Word.letter a).tensor (Word.letter a)) * (bflat mul)ᴴ = (bflat mul)ᴴ := by
    have h := congrArg conjTranspose hbal
    rwa [conjTranspose_mul, bP_herm] at h
  simp only [bflat_comp, bflat_adjoint, bflat_whiskerRight_letter, conjTranspose_mul,
    conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (bP A ((Word.letter a).tensor (Word.letter a))) (bflat mul)ᴴ, hbal']

/-- **A scalar arrow of the unit object, read against `1_K`**, is the scalar times `τ(1)`. -/
theorem refOne_smul_id (c : ℂ) :
    ((refOne F)ᴴ * bflat (c • 𝟙 (𝟙_ (BalObj A))) * refOne F) () () = c * F.τ 1 := by
  have hb : bflat (c • 𝟙 (𝟙_ (BalObj A))) = c • (1 : Matrix (Fin F.k) (Fin F.k) ℂ) := by
    show (1 : Matrix (Fin F.k) (Fin F.k) ℂ) * (c • (1 : Matrix (Fin F.k) (Fin F.k) ℂ)) *
      (1 : Matrix (Fin F.k) (Fin F.k) ℂ)ᴴ = _
    rw [conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
  rw [hb, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.smul_apply, refOne_normSq, smul_eq_mul]

/-- The trace of the unit of the reference is the size of its orthonormal basis. -/
theorem tau_one_eq_card (F : RefFrobenius K) : F.τ 1 = F.k := by
  rw [← F.sum_sq, map_sum]
  simp [F.orthonormal]

/-- **The flat unit is standard** when the unit columns have Gram `c_Y · 1` and the letter has dimension
`c_Y τ(1)` (the opened letters, `OpenedLetterData.unit_gram_ones`, `OpenedLetterData.card_letter`). -/
theorem flatUnit_std_of_gram (unit : 𝟙_ (BalObj A) ⟶ letterObj A a) (cY : ℂ)
    (hG : (mat (BalObj.hom unit))ᴴ * mat (BalObj.hom unit) = cY • 1)
    (hcard : (Fintype.card (A a).bim.ι : ℂ) = cY * F.τ 1) :
    ((bflat unit * refOne F)ᴴ * (bflat unit * refOne F)) () () = Fintype.card (A a).bim.ι := by
  have hb : bflat unit = mat (BalObj.hom unit) := by
    show (1 : Matrix (A a).bim.ι (A a).bim.ι ℂ) * mat (BalObj.hom unit) * (1 : Matrix (Fin F.k) (Fin F.k) ℂ)ᴴ = _
    rw [conjTranspose_one]
    erw [Matrix.one_mul, Matrix.mul_one]
  rw [hb, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (mat (BalObj.hom unit))ᴴ, hG,
    Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.smul_apply, refOne_normSq, smul_eq_mul, hcard]

/-- **The two closures of a standard cup agree when they are scalars** (Section 15): for a special
dagger Frobenius algebra on a letter whose flat unit has squared norm the dimension, if the left and right
closures of an arrow `f` on the cup are `c · 1` and `c' · 1`, then `c = c'`. -/
theorem closure_scalars_eq (mul : letterObj A a ⊗ letterObj A a ⟶ letterObj A a)
    (unit : 𝟙_ (BalObj A) ⟶ letterObj A a)
    (hassoc : (mul ▷ letterObj A a) ≫ mul =
      (α_ (letterObj A a) (letterObj A a) (letterObj A a)).hom ≫ (letterObj A a ◁ mul) ≫ mul)
    (hunitL : (λ_ (letterObj A a)).inv ≫ (unit ▷ letterObj A a) ≫ mul = 𝟙 (letterObj A a))
    (hunitR : (ρ_ (letterObj A a)).inv ≫ (letterObj A a ◁ unit) ≫ mul = 𝟙 (letterObj A a))
    (hsp : (BalObj.monoidalDagger A).adjoint mul ≫ mul = 𝟙 (letterObj A a))
    (hfrob : (letterObj A a ◁ (BalObj.monoidalDagger A).adjoint mul) ≫
      (α_ (letterObj A a) (letterObj A a) (letterObj A a)).inv ≫ (mul ▷ letterObj A a) =
        mul ≫ (BalObj.monoidalDagger A).adjoint mul)
    (hstd : ((bflat unit * refOne F)ᴴ * (bflat unit * refOne F)) () () = Fintype.card (A a).bim.ι)
    (hk : 0 < F.k) (f : letterObj A a ⟶ letterObj A a) {c c' : ℂ}
    (hc : (unit ≫ (BalObj.monoidalDagger A).adjoint mul) ≫ (letterObj A a ◁ f) ≫
      (BalObj.monoidalDagger A).adjoint (unit ≫ (BalObj.monoidalDagger A).adjoint mul) = c • 𝟙 _)
    (hc' : (unit ≫ (BalObj.monoidalDagger A).adjoint mul) ≫ (f ▷ letterObj A a) ≫
      (BalObj.monoidalDagger A).adjoint (unit ≫ (BalObj.monoidalDagger A).adjoint mul) = c' • 𝟙 _) :
    c = c' := by
  have laws : SpecialDaggerFrobeniusMatrix (bflat mul) (bflat unit * refOne F) 1 :=
    (FlatFrobeniusData.ofLaws mul unit hassoc hunitL hunitR hsp hfrob).specialDaggerFrobenius
  have hsym := flatCup_symm laws hstd
  have hL := refOne_closureLeft mul unit f
  have hR := refOne_closureRight mul unit f
  rw [hc] at hL
  rw [hc'] at hR
  have hq := quadratic_kron_symm ((bflat mul)ᴴ * (bflat unit * refOne F)) hsym (bflat f)
  have e : c * F.τ 1 = c' * F.τ 1 := by
    rw [← refOne_smul_id (A := A), ← refOne_smul_id (A := A), hL, hR, hq]
  have hτ : F.τ 1 ≠ 0 := by
    rw [tau_one_eq_card]
    exact_mod_cast hk.ne'
  exact mul_right_cancel₀ hτ e

end Closures

end SymPlGH.Evaluation.Odd.Fine
