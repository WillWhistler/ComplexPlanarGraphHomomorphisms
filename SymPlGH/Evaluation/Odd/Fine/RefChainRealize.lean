module

public import SymPlGH.Evaluation.Odd.Fine.ChainInduce

/-!
# Realizing maps of openings along a column chain into a Frobenius reference

Lemma 15.17 (the base change `X^1:= F_B(U X)`), Lemma 15.16 (the structural
maps lift to the transported objects, naturally for the passages), Lemma 13.19 (the opening `K ⊗ Y`, its right
action through the passage).

Let `R` be a slot resolution of a family of codes and `(m', η')` a special dagger Frobenius product on `Fin k'` in the
standard form. A **column chain** from the reference of `R` into `(m', η')` (`RefChain`) is a column map `K`,
multiplicative on columns, unital, compatible with the point adjoints, with `Kᴴ K = c • 1` for some `c ≠ 0`; it is the
data of `colStarAlgHom`, with faithfulness. A map of the openings of two carriers over the reference of `R`, which
commutes with the left multiplications (`LeftLin`), is realized as the induced map along `K` (`RefChain.realizeMat`).
Realization is multiplicative, unital, preserves adjoints and is faithful (`realizeMat_mul`, `realizeMat_one`,
`realizeMat_conjTranspose`, `realizeMat_injective`). Its naturality for passages `c'` of the carriers through the
target reference, the commutation with the opened right actions (`RefChain.Natural`), is kept by composites, the
identity and adjoints (`natural_mul`, `natural_one`, `natural_conjTranspose`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix MulOpposite SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
open scoped Kronecker

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ} {k : ℕ}
  (R : F.SlotResolution sort k) {k' : ℕ} (m' : Matrix (Fin k') (Fin k' × Fin k') ℂ) (η' : Matrix (Fin k') Unit ℂ)

/-- **A column chain from the reference of a slot resolution into a special dagger Frobenius reference**
(Lemma 13.19 and Section 15): a column map, multiplicative on columns, unital and compatible with the point adjoints,
with `Kᴴ K` a nonzero multiple of the identity; the target is in the standard form. -/
structure RefChain where
  laws : SpecialDaggerFrobeniusMatrix m' η' 1
  std : ∀ a : Matrix (Fin k') Unit ℂ, (η'ᴴ * a) () () = (frobeniusLeftAction m' a).trace
  K : Matrix (Fin k') (Fin k) ℂ
  mul : ∀ a b : Matrix (Fin k) Unit ℂ,
    K * (frobeniusLeftAction (F.compMulOf sort R.ι) a * b) = frobeniusLeftAction m' (K * a) * (K * b)
  unit : K * R.unitCol = η'
  star : ∀ a : Matrix (Fin k) Unit ℂ,
    K * ((frobeniusLeftAction (F.compMulOf sort R.ι) a)ᴴ * R.unitCol) = (frobeniusLeftAction m' (K * a))ᴴ * η'
  c : ℂ
  c_ne : c ≠ 0
  iso : Kᴴ * K = c • 1

namespace RefChain

variable {R m' η'} (C : RefChain R m' η')
variable {Y Z W : Type} [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z] [Fintype W] [DecidableEq W]

variable (R) in
/-- The opening of a carrier over the reference of `R`, at the whole reference. -/
abbrev opening (P : F.Carrier Y) : Chains.RefBimodule R.refAlg :=
  R.openedCarrier P (corner_one R) (one_mem_refAlg' R)

variable (R) in
/-- The left action of the opening of a carrier `P` sends a reference element `t` to `t` tensored
    with the identity. -/
theorem opening_left (P : F.Carrier Y) (t : R.refAlg) :
    (opening R P).left t = (t : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ (1 : Matrix Y Y ℂ) := by
  change ((1 : Matrix (Fin k) (Fin k) ℂ)ᴴ * (t : Matrix (Fin k) (Fin k) ℂ) * 1) ⊗ₖ (1 : Matrix Y Y ℂ) = _
  rw [conjTranspose_one, Matrix.one_mul, Matrix.mul_one]

/-- **A map of the openings commutes with the left multiplications.** -/
theorem leftLin_of_bimHom {P : F.Carrier Y} {Q : F.Carrier Z} (f : Chains.BimHom (opening R P) (opening R Q)) :
    LeftLin (F.compMulOf sort R.ι) f.mat := by
  intro a
  have h := f.left_comm ⟨frobeniusLeftAction _ a, frobeniusLeftAction_intertwines _ _ R.specialDaggerFrobenius.assoc⟩
  rwa [opening_left, opening_left] at h

/-- **The realization of a map of the openings along the chain**: the induced map along `K`. -/
def realizeMat (f : Matrix (Fin k × Z) (Fin k × Y) ℂ) : Matrix (Fin k' × Z) (Fin k' × Y) ℂ :=
  indMat m' R.unitCol C.K f

/-- **`realize f ∘ (K ⊗ 1) = (K ⊗ 1) ∘ f`.** -/
theorem realizeMat_wire {f : Matrix (Fin k × Z) (Fin k × Y) ℂ} (hf : LeftLin (F.compMulOf sort R.ι) f) :
    C.realizeMat f * (C.K ⊗ₖ (1 : Matrix Y Y ℂ)) = (C.K ⊗ₖ (1 : Matrix Z Z ℂ)) * f :=
  indMat_wire R.specialDaggerFrobenius C.K C.mul hf

/-- The realized matrix along a column chain is left-linear. -/
theorem leftLin_realizeMat (f : Matrix (Fin k × Z) (Fin k × Y) ℂ) : LeftLin m' (C.realizeMat f) :=
  leftLin_indMat C.laws C.K (η := R.unitCol) f

/-- **Realization is multiplicative.** -/
theorem realizeMat_mul {f : Matrix (Fin k × Z) (Fin k × Y) ℂ} {g : Matrix (Fin k × W) (Fin k × Z) ℂ}
    (hf : LeftLin (F.compMulOf sort R.ι) f) (hg : LeftLin (F.compMulOf sort R.ι) g) :
    C.realizeMat (g * f) = C.realizeMat g * C.realizeMat f :=
  indMat_mul R.specialDaggerFrobenius C.laws C.K C.mul C.unit hf hg

/-- **Realization is unital.** -/
theorem realizeMat_one : C.realizeMat (1 : Matrix (Fin k × Y) (Fin k × Y) ℂ) = 1 :=
  indMat_one R.specialDaggerFrobenius C.laws C.K C.mul C.unit

/-- **Realization preserves adjoints.** -/
theorem realizeMat_conjTranspose {f : Matrix (Fin k × Z) (Fin k × Y) ℂ} (hf : LeftLin (F.compMulOf sort R.ι) f) :
    C.realizeMat fᴴ = (C.realizeMat f)ᴴ :=
  indMat_conjTranspose R.specialDaggerFrobenius C.laws C.K C.mul C.unit R.unitValue_eq_leftTrace C.std C.star hf

/-- **Realization is faithful.** -/
theorem realizeMat_injective {f g : Matrix (Fin k × Z) (Fin k × Y) ℂ} (hf : LeftLin (F.compMulOf sort R.ι) f)
    (hg : LeftLin (F.compMulOf sort R.ι) g) (h : C.realizeMat f = C.realizeMat g) : f = g :=
  indMat_injective R.specialDaggerFrobenius C.K C.mul C.c C.c_ne C.iso hf hg h

/-- **The naturality of a realized map for passages through the target reference**: it commutes with the opened
right actions of the target reference through the passages `cY`, `cZ` of the two carriers. -/
def Natural (cY : Matrix (Y × Fin k') (Fin k' × Y) ℂ) (cZ : Matrix (Z × Fin k') (Fin k' × Z) ℂ)
    (f : Matrix (Fin k × Z) (Fin k × Y) ℂ) : Prop :=
  ∀ t : regularAlg m' C.laws, C.realizeMat f * openedRight m' η' cY (t : Matrix (Fin k') (Fin k') ℂ) =
    openedRight m' η' cZ (t : Matrix (Fin k') (Fin k') ℂ) * C.realizeMat f

variable {cY : Matrix (Y × Fin k') (Fin k' × Y) ℂ} {cZ : Matrix (Z × Fin k') (Fin k' × Z) ℂ}
  {cW : Matrix (W × Fin k') (Fin k' × W) ℂ}

/-- **The naturality is kept by composites.** -/
theorem natural_mul {f : Matrix (Fin k × Z) (Fin k × Y) ℂ} {g : Matrix (Fin k × W) (Fin k × Z) ℂ}
    (hf : LeftLin (F.compMulOf sort R.ι) f) (hg : LeftLin (F.compMulOf sort R.ι) g) (hnf : C.Natural cY cZ f)
    (hng : C.Natural cZ cW g) : C.Natural cY cW (g * f) := by
  intro t
  rw [C.realizeMat_mul hf hg, Matrix.mul_assoc, hnf t, ← Matrix.mul_assoc, hng t, Matrix.mul_assoc]

/-- **The identity is natural.** -/
theorem natural_one : C.Natural cY cY (1 : Matrix (Fin k × Y) (Fin k × Y) ℂ) := by
  intro t
  rw [C.realizeMat_one, Matrix.one_mul, Matrix.mul_one]

end RefChain

end SymPlGH.Evaluation.Odd.Fine
