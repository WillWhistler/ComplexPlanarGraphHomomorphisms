module

public import SymPlGH.Evaluation.Odd.Fine.BimModuleFlat
public import SymPlGH.Evaluation.Odd.Fine.HostOpened
public import SymPlGH.Evaluation.Odd.Fine.OpenedPosition

/-!
# The cut of the opening of the labels by a central position (Lemmas 15.17 and 15.16)

See Lemmas 15.17 and 15.16.

The opening of the labels of a tensor product of carriers places a label `y` at `Φ⁻¹(ξ ⊗ y)` for a vector `ξ` of the
corner coordinates (the image `Vᴴ η` of the unit of the reference). Its compression by the action of a central element
`e` of the corner is the scalar `ξᴴ e ξ` (`labelSeedCut_iso`): the action of `e` on the opened tensor product is
`e ⊗ 1` in the coordinates of the opening of the product, carried by the tensor comparison. For a self-adjoint
idempotent `e` this scalar is the squared norm of `e ξ` (`labelSeedCut_scalar_eq`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Evaluation.Odd.Chains.BimCat
open scoped Kronecker

section Vec

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

/-- `(x ⊗ 1)ᴴ (y ⊗ 1) = ⟨x, y⟩ · 1`. -/
theorem vecLeft_conjTranspose_mul_vecLeft (x y : Matrix X Unit ℂ) :
    ((vecLeft x : Matrix (X × Y) Y ℂ)ᴴ * (vecLeft y : Matrix (X × Y) Y ℂ) : Matrix Y Y ℂ) =
      ((xᴴ * y : Matrix Unit Unit ℂ) () ()) • (1 : Matrix Y Y ℂ) := by
  ext s t
  rw [Matrix.mul_apply (M := (vecLeft x : Matrix (X × Y) Y ℂ)ᴴ), Fintype.sum_prod_type, Matrix.smul_apply,
    smul_eq_mul]
  simp only [conjTranspose_apply, vecLeft_apply]
  by_cases h : s = t
  · subst h
    rw [one_apply_eq, mul_one, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single s (fun b _ hb => by simp [hb]) (by simp)]
    simp
  · rw [one_apply_ne h, mul_zero]
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
    by_cases hb : b = s
    · subst hb
      simp [h]
    · simp [hb]

/-- `(ξ ⊗ 1)ᴴ (E ⊗ 1) (ξ ⊗ 1) = (ξᴴ E ξ) · 1`. -/
theorem vecLeft_conj_kron_vecLeft (E : Matrix X X ℂ) (ξ : Matrix X Unit ℂ) :
    ((vecLeft ξ : Matrix (X × Y) Y ℂ)ᴴ * (((E ⊗ₖ (1 : Matrix Y Y ℂ)) : Matrix (X × Y) (X × Y) ℂ) *
      (vecLeft ξ : Matrix (X × Y) Y ℂ)) : Matrix Y Y ℂ) =
      ((ξᴴ * (E * ξ) : Matrix Unit Unit ℂ) () ()) • (1 : Matrix Y Y ℂ) := by
  rw [kron_one_mul_vecLeft, vecLeft_conjTranspose_mul_vecLeft]

end Vec

section Resolution

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} (R : F.SlotResolution sort k) {r : ℕ} {V : Matrix (Fin k) (Fin r) ℂ}
  (hV : CornerData R.refAlg V) (hp : V * Vᴴ ∈ R.refAlg)
  {Y₁ Y₂ : Type} [Fintype Y₁] [DecidableEq Y₁] [Fintype Y₂] [DecidableEq Y₂]
  {P : F.Carrier Y₁} {Q : F.Carrier Y₂} (pP : CPass R V P) (pQ : CPass R V Q) (pPQ : CPass R V (P.tensor Q))

/-- The vector `ξ ⊗ y` of the opening of `P ⊗ Q` at a label `y`. -/
abbrev labelSeedOf (ξ : Matrix (Fin r) Unit ℂ) :
    Matrix (carrierData R (P.tensor Q) hV hp pPQ).letter.bim.ι (Y₁ × Y₂) ℂ :=
  (vecLeft ξ : Matrix (Fin r × (Y₁ × Y₂)) (Y₁ × Y₂) ℂ)

/-- **The compression of the opening of the labels by a central position** is `ξᴴ e ξ`. -/
theorem labelSeedCut_iso (ξ : Matrix (Fin r) Unit ℂ) (e : cornerAlg hV) (he : ∀ a, e * a = a * e) :
    (mat (carrierTensorIso R P Q hV hp pP pQ pPQ).inv * labelSeedOf R hV hp pPQ ξ)ᴴ *
        mat (unitLeft (centralUnit e he) (FO R hV hp P pP ⊗ FO R hV hp Q pQ)) *
        (mat (carrierTensorIso R P Q hV hp pP pQ pPQ).inv * labelSeedOf R hV hp pPQ ξ) =
      ((ξᴴ * ((e : Matrix (Fin r) (Fin r) ℂ) * ξ) : Matrix Unit Unit ℂ) () ()) •
        (1 : Matrix (Y₁ × Y₂) (Y₁ × Y₂) ℂ) := by
  set Φ := carrierTensorIso R P Q hV hp pP pQ pPQ with hΦ
  have hn : unitLeft (centralUnit e he) (FO R hV hp P pP ⊗ FO R hV hp Q pQ) =
      Φ.hom ≫ unitLeft (centralUnit e he) (FO R hV hp (P.tensor Q) pPQ) ≫ Φ.inv := by
    rw [← Category.assoc, ← unitLeft_natural, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rfl
  have hadj : (mat Φ.inv)ᴴ = mat Φ.hom := conjTranspose_conjTranspose _
  have hhi : mat Φ.hom * mat Φ.inv = 1 := by
    have h := congrArg mat Φ.inv_hom_id
    rwa [mat_comp, mat_id] at h
  have hX : mat (unitLeft (centralUnit e he) (FO R hV hp (P.tensor Q) pPQ)) =
      (e : Matrix (Fin r) (Fin r) ℂ) ⊗ₖ (1 : Matrix (Y₁ × Y₂) (Y₁ × Y₂) ℂ) := by
    rw [mat_unitLeft]
    exact OpenedCarrierData.letter_left_val _ e
  have e1 : (labelSeedOf R hV hp pPQ ξ)ᴴ * mat Φ.hom * (mat Φ.inv * mat (unitLeft (centralUnit e he)
      (FO R hV hp (P.tensor Q) pPQ)) * mat Φ.hom) * (mat Φ.inv * labelSeedOf R hV hp pPQ ξ) =
      (labelSeedOf R hV hp pPQ ξ)ᴴ * (mat (unitLeft (centralUnit e he) (FO R hV hp (P.tensor Q) pPQ)) *
        labelSeedOf R hV hp pPQ ξ) := by
    calc _ = (labelSeedOf R hV hp pPQ ξ)ᴴ * ((mat Φ.hom * mat Φ.inv) * mat (unitLeft (centralUnit e he)
          (FO R hV hp (P.tensor Q) pPQ)) * (mat Φ.hom * mat Φ.inv)) * labelSeedOf R hV hp pPQ ξ := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [hhi, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
  have aux := vecLeft_conj_kron_vecLeft (Y := Y₁ × Y₂) (e : Matrix (Fin r) (Fin r) ℂ) ξ
  rw [← hX] at aux
  rw [hn, mat_comp, mat_comp, conjTranspose_mul, hadj, e1]
  exact aux

end Resolution

/-- **For a self-adjoint idempotent `e`, the scalar `ξᴴ e ξ` is the squared norm of `e ξ`.** -/
theorem labelSeedCut_scalar_eq {r : ℕ} (ξ : Matrix (Fin r) Unit ℂ) (E : Matrix (Fin r) (Fin r) ℂ) (hE : E * E = E)
    (hEs : Eᴴ = E) :
    (ξᴴ * (E * ξ) : Matrix Unit Unit ℂ) () () = (((∑ i, Complex.normSq ((E * ξ) i ())) : ℝ) : ℂ) := by
  have h : ξᴴ * (E * ξ) = (E * ξ)ᴴ * (E * ξ) := by
    rw [conjTranspose_mul, hEs, Matrix.mul_assoc, ← Matrix.mul_assoc E, hE]
  rw [h, Matrix.mul_apply]
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [conjTranspose_apply, Complex.normSq_eq_conj_mul_self]
  rfl

end SymPlGH.Evaluation.Odd.Fine
