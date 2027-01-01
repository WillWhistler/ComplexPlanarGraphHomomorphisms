module

public import SymPlGH.Evaluation.Odd.Fine.CarrierOpening

@[expose] public section

attribute [local simp] Function.swap

/-!
# Sums, scalars and adjoints of natural maps of passed carriers and of their openings (Lemma 13.19)

Lemma 13.19 (the opening `f ↦ I_K ⊗ f` of natural maps), Lemma 13.19 (natural maps
are closed under sums, scalars and adjoints, the blocks of a carrier being Hermitian).

The maps of passed carriers form a `ℂ`-linear category (`PassedCarrier.preadditive`, `PassedCarrier.linear`), monoidally
so, with the conjugate transpose as adjoint (`PassedCarrier.adj`). The opening at a component is additive and linear
(`carrierOpening_additive`, `carrierOpening_linear`) and sends the adjoint to the adjoint of bimodule maps
(`carrierOpening_map_adj`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
open scoped Kronecker

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} {R : F.SlotResolution sort k} {r : ℕ} {V : Matrix (Fin k) (Fin r) ℂ}
  {hV : CornerData R.refAlg V} {hp : V * Vᴴ ∈ R.refAlg}

namespace PassedCarrier

variable {P Q S : PassedCarrier R hV hp}

instance : Zero (P ⟶ Q) := ⟨ofMat 0 fun _ _ _ => by rw [Matrix.mul_zero, Matrix.zero_mul]⟩
instance : Add (P ⟶ Q) := ⟨fun f g => ofMat (mat f + mat g) ((nat f).add (nat g))⟩
instance : Neg (P ⟶ Q) := ⟨fun f => ofMat (-mat f) fun s a b => by rw [Matrix.mul_neg, Matrix.neg_mul, nat f]⟩
instance : Sub (P ⟶ Q) := ⟨fun f g => ofMat (mat f - mat g) fun s a b => by
  rw [Matrix.mul_sub, Matrix.sub_mul, nat f, nat g]⟩
instance : SMul ℂ (P ⟶ Q) := ⟨fun c f => ofMat (c • mat f) ((nat f).smul c)⟩
instance : SMul ℕ (P ⟶ Q) := ⟨fun m f => ofMat (m • mat f) (by
  rw [← Nat.cast_smul_eq_nsmul ℂ]; exact (nat f).smul _)⟩
instance : SMul ℤ (P ⟶ Q) := ⟨fun m f => ofMat (m • mat f) (by
  rw [← Int.cast_smul_eq_zsmul ℂ]; exact (nat f).smul _)⟩

/-- The matrix of the zero map of passed carriers is zero. -/
@[simp] theorem mat_zero : mat (0 : P ⟶ Q) = 0 := rfl
/-- The matrix of a sum of passed carrier maps is the sum. -/
@[simp] theorem mat_add (f g : P ⟶ Q) : mat (f + g) = mat f + mat g := rfl
/-- The matrix of a negated passed carrier map is the negation. -/
@[simp] theorem mat_neg (f : P ⟶ Q) : mat (-f) = -mat f := rfl
/-- The matrix of a difference of passed carrier maps is the difference. -/
@[simp] theorem mat_sub (f g : P ⟶ Q) : mat (f - g) = mat f - mat g := rfl
/-- The matrix of a scalar multiple of a passed carrier map is the scalar multiple. -/
@[simp] theorem mat_smul (c : ℂ) (f : P ⟶ Q) : mat (c • f) = c • mat f := rfl

/-- The additive group structure on `P ⟶ Q`. -/
instance addCommGroup : AddCommGroup (P ⟶ Q) :=
  Function.Injective.addCommGroup mat mat_injective rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl)

/-- The matrix of a map as an additive map. -/
def matAddHom : (P ⟶ Q) →+ Matrix Q.Y P.Y ℂ where
  toFun := mat
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The `ℂ`-module structure on `P ⟶ Q`. -/
instance module : Module ℂ (P ⟶ Q) :=
  Function.Injective.module ℂ matAddHom mat_injective (fun _ _ => rfl)

/-- The matrix of a finite sum of passed carrier maps is the sum. -/
@[simp] theorem mat_sum {ι : Type*} (s : Finset ι) (f : ι → (P ⟶ Q)) : mat (∑ i ∈ s, f i) = ∑ i ∈ s, mat (f i) :=
  map_sum matAddHom f s

/-- `PassedCarrier R hV hp` is a preadditive category. -/
instance preadditive : Preadditive (PassedCarrier R hV hp) where
  add_comp _ _ _ f f' g := hom_ext (by simp [Matrix.mul_add])
  comp_add _ _ _ f g g' := hom_ext (by simp [Matrix.add_mul])

/-- `PassedCarrier R hV hp` is a `ℂ`-linear category. -/
instance linear : Linear ℂ (PassedCarrier R hV hp) where
  smul_comp _ _ _ c f g := hom_ext (by simp)
  comp_smul _ _ _ f c g := hom_ext (by simp)

/-- The tensor product on `PassedCarrier R hV hp` is additive in each variable. -/
instance monoidalPreadditive : MonoidalPreadditive (PassedCarrier R hV hp) where
  whiskerLeft_zero := by intros; exact hom_ext (by simp)
  zero_whiskerRight := by intros; exact hom_ext (by simp)
  whiskerLeft_add := by intros; exact hom_ext (by simp [kronecker_add])
  add_whiskerRight := by intros; exact hom_ext (by simp [add_kronecker])

/-- The tensor product on `PassedCarrier R hV hp` is `ℂ`-linear in each variable. -/
instance monoidalLinear : MonoidalLinear ℂ (PassedCarrier R hV hp) where
  whiskerLeft_smul := by intros; exact hom_ext (by simp [kronecker_smul])
  smul_whiskerRight := by intros; exact hom_ext (by simp [smul_kronecker])

/-- **The adjoint of a natural map**, natural since the blocks of a carrier are Hermitian. -/
def adj (f : P ⟶ Q) : Q ⟶ P := ofMat (mat f)ᴴ (nat f).adjoint

/-- The matrix of the adjoint of a passed carrier map is the conjugate transpose. -/
@[simp] theorem mat_adj (f : P ⟶ Q) : mat (adj f) = (mat f)ᴴ := rfl

/-- The adjoint of passed carrier maps is an involution. -/
theorem adj_adj (f : P ⟶ Q) : adj (adj f) = f := hom_ext (conjTranspose_conjTranspose _)

/-- The adjoint of a composite of passed carrier maps is the reversed composite. -/
theorem adj_comp (f : P ⟶ Q) (g : Q ⟶ S) : adj (f ≫ g) = adj g ≫ adj f := hom_ext (conjTranspose_mul _ _)

/-- The adjoint of a tensor product of passed carrier maps is the tensor product of the adjoints. -/
theorem adj_tensorHom {P₁ Q₁ P₂ Q₂ : PassedCarrier R hV hp} (f : P₁ ⟶ Q₁) (g : P₂ ⟶ Q₂) :
    adj (f ⊗ₘ g) = adj f ⊗ₘ adj g := hom_ext (conjTranspose_kronecker _ _)

/-- The adjoint is conjugate-linear on passed carrier maps. -/
theorem adj_smul (c : ℂ) (f : P ⟶ Q) : adj (c • f) = star c • adj f := hom_ext (conjTranspose_smul _ _)

end PassedCarrier

open PassedCarrier

variable (R hV hp)

/-- `carrierOpening R hV hp` is an additive functor. -/
instance carrierOpening_additive : (carrierOpening R hV hp).Additive where
  map_add {_ _ f g} := BimCat.mat_injective (by
    change (1 : Matrix (Fin r) (Fin r) ℂ) ⊗ₖ (mat f + mat g) =
      (1 : Matrix (Fin r) (Fin r) ℂ) ⊗ₖ mat f + (1 : Matrix (Fin r) (Fin r) ℂ) ⊗ₖ mat g
    rw [kronecker_add])

/-- `carrierOpening R hV hp` is a `ℂ`-linear functor. -/
instance carrierOpening_linear : (carrierOpening R hV hp).Linear ℂ where
  map_smul {_ _} f c := BimCat.mat_injective (by
    change (1 : Matrix (Fin r) (Fin r) ℂ) ⊗ₖ (c • mat f) = c • ((1 : Matrix (Fin r) (Fin r) ℂ) ⊗ₖ mat f)
    rw [kronecker_smul])

variable {R hV hp}

/-- **The opening of the adjoint is the adjoint of the opening.** -/
theorem carrierOpening_map_adj {P Q : PassedCarrier R hV hp} (f : P ⟶ Q) :
    (carrierOpening R hV hp).map (adj f) = BimCat.bimMonoidalDagger.adjoint ((carrierOpening R hV hp).map f) :=
  (adj_carrierHom R hV hp (nat f) P.pass Q.pass).symm

end SymPlGH.Evaluation.Odd.Fine
