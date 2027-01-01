module

public import SymPlGH.Evaluation.Odd.Fine.BesideRightComm
public import SymPlGH.Evaluation.Odd.Fine.OpenedRightMirror

/-!
# The unit column through a left-linear copy of the head (Lemmas 13.19 and 15.17)

Lemma 13.19 (`F(Y) = K ⊗ Y`, the right action `cᴴ (1 ⊗ R) c`, the unit passing literally),
Lemma 15.17.

For a special dagger Frobenius reference `K`, a passage `c : Y ⊗ K → K ⊗ Y` passing the unit literally, a map `f` of
`K ⊗ Y` natural for the opened right actions, and a map `φ : K → K ⊗ W` commuting with the left multiplications:

* `besideCopy_apply`: the block at `w` of `Bᴴ (1 ⊗ φ)`, `B = c ⊗ 1_W`, is `cᴴ (1 ⊗ φ_w)`, `φ_w` the block of `φ`;
* `unitCol_of_leftLin`: **`(f ⊗ 1_W) Bᴴ (1 ⊗ φ)(1 ⊗ η) = Bᴴ (1 ⊗ φ) c f (η ⊗ 1) Uᴴ`**: every block `φ_w` is a right
  multiplication, whose conjugate by `c` commutes with `f`, and `1 ⊗ η` is `c (η ⊗ 1) Uᴴ`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Structure
open scoped Kronecker

variable {K : Type} [Fintype K] [DecidableEq K] {m : Matrix K (K × K) ℂ} {η : Matrix K Unit ℂ}
  (laws : SpecialDaggerFrobeniusMatrix m η 1)
  {X W : Type} [Fintype X] [DecidableEq X] [Fintype W] [DecidableEq W]

/-- The block at `w` of a map `K → K ⊗ W`. -/
def copyBlock (φ : Matrix (K × W) K ℂ) (w : W) : Matrix K K ℂ := Matrix.of fun v v' => φ (v, w) v'

/-- The block at `w` of `Bᴴ (1 ⊗ φ)` is `cᴴ (1 ⊗ φ_w)`. -/
theorem besideCopy_apply (c : Matrix (X × K) (K × X) ℂ) (φ : Matrix (K × W) K ℂ) (k : K) (x : X) (w : W)
    (q : X × K) :
    ((besideOf c W)ᴴ * ((1 : Matrix X X ℂ) ⊗ₖ φ)) (k, (x, w)) q =
      (cᴴ * ((1 : Matrix X X ℂ) ⊗ₖ copyBlock φ w)) (k, x) q := by
  obtain ⟨x', k'⟩ := q
  simp only [besideOf, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply, kroneckerMap_apply,
    Matrix.one_apply, Fintype.sum_prod_type, Equiv.prodAssoc_symm_apply, copyBlock, Matrix.of_apply, mul_ite,
    mul_one, mul_zero, ite_mul, one_mul, zero_mul, apply_ite (star : ℂ → ℂ), star_one, star_zero]
  simp only [Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_ite_irrel,
    Finset.sum_const_zero]

include laws in
/-- **The unit column through a left-linear copy** (Lemma 13.19). -/
theorem unitCol_of_leftLin (c : Matrix (X × K) (K × X) ℂ)
    (hpu : c * (η ⊗ₖ (1 : Matrix X X ℂ)) = ((1 : Matrix X X ℂ) ⊗ₖ η) * unitCarrierPassage (H := X))
    (f : Matrix (K × X) (K × X) ℂ)
    (hf : ∀ t : regularAlg m laws, f * openedRight m η c (t : Matrix K K ℂ) = openedRight m η c t * f)
    (φ : Matrix (K × W) K ℂ)
    (hφ : ∀ a : Matrix K Unit ℂ, (frobeniusLeftAction m a ⊗ₖ (1 : Matrix W W ℂ)) * φ = φ * frobeniusLeftAction m a)
    (F' : Matrix (K × (X × W)) (K × (X × W)) ℂ)
    (hF : ∀ a b, F' a b = f (a.1, a.2.1) (b.1, b.2.1) * (1 : Matrix W W ℂ) a.2.2 b.2.2) :
    F' * ((besideOf c W)ᴴ * ((1 : Matrix X X ℂ) ⊗ₖ φ) * ((1 : Matrix X X ℂ) ⊗ₖ η)) =
      (besideOf c W)ᴴ * ((1 : Matrix X X ℂ) ⊗ₖ φ) * c * (f * ((η ⊗ₖ (1 : Matrix X X ℂ)) *
        (unitCarrierPassage (H := X))ᴴ)) := by
  -- every block of `φ` is a right multiplication
  have hblk : ∀ w, copyBlock φ w = frobRight m (copyBlock φ w * η) := by
    intro w
    refine eq_frobRight_of_comm laws _ fun a => ?_
    ext v v'
    have e := congrFun (congrFun (hφ a) (v, w)) v'
    simp only [Matrix.mul_apply, kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type, mul_ite, mul_one,
      mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at e
    simp only [copyBlock, Matrix.mul_apply, Matrix.of_apply]
    rw [← e]
  have hη : (1 : Matrix X X ℂ) ⊗ₖ η = c * ((η ⊗ₖ (1 : Matrix X X ℂ)) * (unitCarrierPassage (H := X))ᴴ) := by
    rw [← Matrix.mul_assoc, hpu, Matrix.mul_assoc, unitCarrierPassage_mul_adj, Matrix.mul_one]
  -- the block identity
  have hb : ∀ w, f * (cᴴ * ((1 : Matrix X X ℂ) ⊗ₖ copyBlock φ w) * ((1 : Matrix X X ℂ) ⊗ₖ η)) =
      cᴴ * ((1 : Matrix X X ℂ) ⊗ₖ copyBlock φ w) * c * (f * ((η ⊗ₖ (1 : Matrix X X ℂ)) *
        (unitCarrierPassage (H := X))ᴴ)) := by
    intro w
    have e := hf ⟨frobeniusLeftAction m (copyBlock φ w * η), frobeniusLeftAction_intertwines _ _ laws.assoc⟩
    unfold openedRight at e
    rw [leftAction_unit laws, ← hblk w] at e
    rw [hη]
    calc f * (cᴴ * ((1 : Matrix X X ℂ) ⊗ₖ copyBlock φ w) * (c * ((η ⊗ₖ (1 : Matrix X X ℂ)) *
          (unitCarrierPassage (H := X))ᴴ)))
        = (f * (cᴴ * ((1 : Matrix X X ℂ) ⊗ₖ copyBlock φ w) * c)) * ((η ⊗ₖ (1 : Matrix X X ℂ)) *
          (unitCarrierPassage (H := X))ᴴ) := by simp only [Matrix.mul_assoc]
      _ = (cᴴ * ((1 : Matrix X X ℂ) ⊗ₖ copyBlock φ w) * c * f) * ((η ⊗ₖ (1 : Matrix X X ℂ)) *
          (unitCarrierPassage (H := X))ᴴ) := by rw [e]
      _ = _ := by simp only [Matrix.mul_assoc]
  have hrow : ∀ (k : K) (x : X) (w : W) (q : X × Unit),
      ((besideOf c W)ᴴ * ((1 : Matrix X X ℂ) ⊗ₖ φ) * ((1 : Matrix X X ℂ) ⊗ₖ η)) (k, (x, w)) q =
        (cᴴ * ((1 : Matrix X X ℂ) ⊗ₖ copyBlock φ w) * ((1 : Matrix X X ℂ) ⊗ₖ η)) (k, x) q := by
    intro k x w q
    rw [Matrix.mul_apply, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun r _ => by rw [besideCopy_apply]
  ext ⟨k, x, w⟩ ⟨x₀, u⟩
  have hL := congrFun (congrFun (hb w) (k, x)) (x₀, u)
  have lhs : (F' * ((besideOf c W)ᴴ * ((1 : Matrix X X ℂ) ⊗ₖ φ) * ((1 : Matrix X X ℂ) ⊗ₖ η))) (k, (x, w)) (x₀, u) =
      (f * (cᴴ * ((1 : Matrix X X ℂ) ⊗ₖ copyBlock φ w) * ((1 : Matrix X X ℂ) ⊗ₖ η))) (k, x) (x₀, u) := by
    rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k₂ _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x₂ _ => ?_
    simp only [hF, Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [hrow]
  have rhs : ((besideOf c W)ᴴ * ((1 : Matrix X X ℂ) ⊗ₖ φ) * c * (f * ((η ⊗ₖ (1 : Matrix X X ℂ)) *
        (unitCarrierPassage (H := X))ᴴ))) (k, (x, w)) (x₀, u) =
      (cᴴ * ((1 : Matrix X X ℂ) ⊗ₖ copyBlock φ w) * c * (f * ((η ⊗ₖ (1 : Matrix X X ℂ)) *
        (unitCarrierPassage (H := X))ᴴ))) (k, x) (x₀, u) := by
    simp only [Matrix.mul_assoc (((besideOf c W)ᴴ * ((1 : Matrix X X ℂ) ⊗ₖ φ))),
      Matrix.mul_assoc ((cᴴ * ((1 : Matrix X X ℂ) ⊗ₖ copyBlock φ w)))]
    rw [Matrix.mul_apply, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun r _ => by rw [besideCopy_apply]
  rw [lhs, rhs, hL]

end SymPlGH.Evaluation.Odd.Fine
