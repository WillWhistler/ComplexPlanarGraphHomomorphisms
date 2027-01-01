module

public import SymPlGH.Evaluation.Odd.Record.CellCopy.CellCopyOldNatural
public import SymPlGH.Evaluation.Odd.Fine.LtensorAbsorb

/-!
# A passage through a word compressed from its passage through a whole word, read on pairs (Lemma 15.17)

Lemma 15.17 (at independent slots the crossing is the restriction to the realization of the second object of the
passage of the first through the physical word), at an abstract reading (a transport `T` taking composites to
products and tensor products to the two tensor rules through unitary passages `c W` of the reference):

* `pairsRead_rangeCore`: **if the passage of a strand through a word `U` is its passage through a word `W` compressed
  by comparisons `c₁ : U ⟶ W`, `c₂ : W ⟶ U` with `c₁ c₂ = 1`, and the passage through `W` is natural for `c₂ c₁`, then
  the passage through `U` read on pairs is `(T c₂ ⊗ 1)` after the passage through `W`, after the left rule of a matrix
  `E` with `T c₁ = T (c₂ c₁) E`.** The range projection of `U` is moved from the source of the passage to its
  target.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed
open scoped Kronecker

section Generic

variable {Ca : Type*} [Category Ca] [MonoidalCategory Ca] [Preadditive Ca] [Linear ℂ Ca]
  [MonoidalPreadditive Ca] [MonoidalLinear ℂ Ca] {La : Type} {fa : La → Ca} {k : ℕ} {Wd : Type}
  (Yt : Wd → Type) [∀ w, Fintype (Yt w)] [∀ w, DecidableEq (Yt w)]
  (bw : Detectors.Alpha.AWords fa → Wd)
  (T : ∀ {U W : Detectors.Alpha.AWords fa}, (U ⟶ W) →
    Matrix (Fin k × Yt (bw W)) (Fin k × Yt (bw U)) ℂ)
  (ae : ∀ A B : Detectors.Alpha.AWords fa, Yt (bw (A ⊗ B)) ≃ Yt (bw A) × Yt (bw B))
  (c : ∀ W : Detectors.Alpha.AWords fa, Matrix (Yt (bw W) × Fin k) (Fin k × Yt (bw W)) ℂ)
  (hcomp : ∀ {U U' W : Detectors.Alpha.AWords fa} (g : U ⟶ U') (h : U' ⟶ W),
    T (g ≫ h) = T h * T g)
  (hten : ∀ {A B A' B' : Detectors.Alpha.AWords fa} (g : A ⟶ A') (h : B ⟶ B'),
    (T (g ⊗ₘ h)).submatrix ((Equiv.refl (Fin k)).prodCongr (ae A' B').symm)
      ((Equiv.refl (Fin k)).prodCongr (ae A B).symm) = ltensorMat (c A') (T h) * rtensorMat (T g) (Yt (bw B)))
  (hten' : ∀ {A B A' B' : Detectors.Alpha.AWords fa} (g : A ⟶ A') (h : B ⟶ B'),
    (T (g ⊗ₘ h)).submatrix ((Equiv.refl (Fin k)).prodCongr (ae A' B').symm)
      ((Equiv.refl (Fin k)).prodCongr (ae A B).symm) = rtensorMat (T g) (Yt (bw B')) * ltensorMat (c A) (T h))

include hcomp hten hten' in
/-- **A passage through a word compressed from its passage through a whole word, read on pairs**: for
`p U = (Z ◁ c₁) ≫ p W ≫ (c₂ ▷ Z)` with `c₁ ≫ c₂ = 1`, `p W` natural for `c₂ ≫ c₁`, and `T c₁ = T (c₂ ≫ c₁) E`,
the passage through `U` read on pairs is `(T c₂ ⊗ 1) (p W) (1 ⊗ E)` with the left rule of `E`. -/
theorem pairsRead_rangeCore (Z U W : Detectors.Alpha.AWords fa) (p : ∀ V, Z ⊗ V ⟶ V ⊗ Z) (c₁ : U ⟶ W)
    (c₂ : W ⟶ U) (E : Matrix (Fin k × Yt (bw W)) (Fin k × Yt (bw U)) ℂ)
    (hcZ : c Z * (c Z)ᴴ = 1) (hcW : c W * (c W)ᴴ = 1)
    (hs : p U = (Z ◁ c₁) ≫ p W ≫ (c₂ ▷ Z)) (h12 : c₁ ≫ c₂ = 𝟙 U)
    (hnat : (Z ◁ (c₂ ≫ c₁)) ≫ p W = p W ≫ ((c₂ ≫ c₁) ▷ Z)) (hE : T c₁ = T (c₂ ≫ c₁) * E) :
    pairsRead Yt bw T ae (p U) =
      rtensorMat (T c₂) (Yt (bw Z)) * pairsRead Yt bw T ae (p W) * ltensorMat (c Z) E := by
  have a1 : pairsRead Yt bw T ae (Z ◁ c₁) = rtensorMat (T (𝟙 Z)) (Yt (bw W)) * ltensorMat (c Z) (T c₁) := by
    rw [← MonoidalCategory.id_tensorHom]
    exact hten' (𝟙 Z) c₁
  have a2 : pairsRead Yt bw T ae (c₂ ▷ Z) = rtensorMat (T c₂) (Yt (bw Z)) * ltensorMat (c W) (T (𝟙 Z)) := by
    rw [← MonoidalCategory.tensorHom_id]
    exact hten' c₂ (𝟙 Z)
  have hW : pairsRead Yt bw T ae (p W) * ltensorMat (c Z) (T (c₂ ≫ c₁)) =
      rtensorMat (T (c₂ ≫ c₁)) (Yt (bw Z)) * pairsRead Yt bw T ae (p W) := by
    have b1 : pairsRead Yt bw T ae (𝟙 Z ⊗ₘ (c₂ ≫ c₁)) =
        rtensorMat (T (𝟙 Z)) (Yt (bw W)) * ltensorMat (c Z) (T (c₂ ≫ c₁)) := hten' (𝟙 Z) (c₂ ≫ c₁)
    have b2 : pairsRead Yt bw T ae ((c₂ ≫ c₁) ⊗ₘ 𝟙 Z) =
        rtensorMat (T (c₂ ≫ c₁)) (Yt (bw Z)) * ltensorMat (c W) (T (𝟙 Z)) := hten' (c₂ ≫ c₁) (𝟙 Z)
    have b3 : pairsRead Yt bw T ae ((𝟙 Z ⊗ₘ (c₂ ≫ c₁)) ≫ p W) =
        pairsRead Yt bw T ae (p W ≫ ((c₂ ≫ c₁) ⊗ₘ 𝟙 Z)) := by
      rw [MonoidalCategory.id_tensorHom, MonoidalCategory.tensorHom_id, hnat]
    rw [pairsRead_comp Yt bw T ae hcomp, pairsRead_comp Yt bw T ae hcomp, b1, b2] at b3
    calc pairsRead Yt bw T ae (p W) * ltensorMat (c Z) (T (c₂ ≫ c₁))
        = pairsRead Yt bw T ae (p W) * rtensorMat (T (𝟙 Z)) (Yt (bw W)) * ltensorMat (c Z) (T (c₂ ≫ c₁)) := by
          rw [pairsRead_mul_rtensor_one Yt bw T ae c hcomp hten hten' Z W (p W)]
      _ = rtensorMat (T (c₂ ≫ c₁)) (Yt (bw Z)) * (ltensorMat (c W) (T (𝟙 Z)) * pairsRead Yt bw T ae (p W)) := by
          rw [Matrix.mul_assoc, b3, Matrix.mul_assoc]
      _ = _ := by rw [ltensor_id_mul_pairsRead Yt bw T ae c hcomp hten W Z hcW (p W)]
  have hc2 : (c₂ ≫ c₁) ≫ c₂ = c₂ := by rw [Category.assoc, h12, Category.comp_id]
  have hr : rtensorMat (T c₂) (Yt (bw Z)) * rtensorMat (T (c₂ ≫ c₁)) (Yt (bw Z)) = rtensorMat (T c₂) (Yt (bw Z)) := by
    rw [← rtensorMat_mul, ← hcomp, hc2]
  calc pairsRead Yt bw T ae (p U)
      = pairsRead Yt bw T ae (c₂ ▷ Z) * (pairsRead Yt bw T ae (p W) * pairsRead Yt bw T ae (Z ◁ c₁)) := by
        rw [hs, pairsRead_comp Yt bw T ae hcomp, pairsRead_comp Yt bw T ae hcomp, Matrix.mul_assoc]
    _ = rtensorMat (T c₂) (Yt (bw Z)) * (ltensorMat (c W) (T (𝟙 Z)) * pairsRead Yt bw T ae (p W) *
          rtensorMat (T (𝟙 Z)) (Yt (bw W))) * ltensorMat (c Z) (T c₁) := by
        rw [a1, a2]
        simp only [Matrix.mul_assoc]
    _ = rtensorMat (T c₂) (Yt (bw Z)) * pairsRead Yt bw T ae (p W) * ltensorMat (c Z) (T c₁) := by
        rw [ltensor_id_mul_pairsRead Yt bw T ae c hcomp hten W Z hcW (p W),
          pairsRead_mul_rtensor_one Yt bw T ae c hcomp hten hten' Z W (p W), Matrix.mul_assoc]
    _ = rtensorMat (T c₂) (Yt (bw Z)) * (pairsRead Yt bw T ae (p W) * ltensorMat (c Z) (T (c₂ ≫ c₁))) *
          ltensorMat (c Z) E := by
        rw [hE, ← ltensorMat_mul_of_unitary (c Z) hcZ]
        simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [hW, ← Matrix.mul_assoc, hr]

end Generic

end SymPlGH.Evaluation.Odd.Record
