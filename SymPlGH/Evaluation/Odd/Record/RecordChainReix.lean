module

public import SymPlGH.Evaluation.Odd.Record.RecordChainTensor
public import SymPlGH.Evaluation.Odd.Record.RecordChainCable

/-!
# Reindexing beside the tensor rules of maps of openings

The tensor rules of maps of openings commute with reindexing the coordinates of the carriers of the map
(`openWhiskerLeft_reix`, `openWhiskerRight_reix`), and reindexing is multiplicative (`reix_mul_reix`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix

variable {X : Type} [Fintype X] [DecidableEq X]
  {Y Z Y' Z' W W' T : Type} [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z] [Fintype Y'] [DecidableEq Y']
  [Fintype Z'] [DecidableEq Z'] [Fintype W] [DecidableEq W] [Fintype W'] [DecidableEq W'] [Fintype T] [DecidableEq T]

/-- The left tensor rule of a reindexed map is the reindexed left tensor rule. -/
theorem openWhiskerLeft_reix (c : Matrix (T × X) (X × T) ℂ) (g : Matrix (X × Z) (X × Y) ℂ) (eu : Y' ≃ Y)
    (ev : Z' ≃ Z) :
    openWhiskerLeft c (reix eu ev g) =
      reix ((Equiv.refl T).prodCongr eu) ((Equiv.refl T).prodCongr ev) (openWhiskerLeft c g) := by
  ext ⟨r, t', z⟩ ⟨b, t, y⟩
  rw [openWhiskerLeft_apply]
  simp only [reix, Matrix.submatrix_apply, Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map, id]
  rw [openWhiskerLeft_apply]

/-- The right tensor rule of a reindexed map is the reindexed right tensor rule. -/
theorem openWhiskerRight_reix (f : Matrix (X × Z) (X × Y) ℂ) (eu : Y' ≃ Y) (ev : Z' ≃ Z) :
    openWhiskerRight T (reix eu ev f) =
      reix (eu.prodCongr (Equiv.refl T)) (ev.prodCongr (Equiv.refl T)) (openWhiskerRight T f) := by
  ext ⟨r, z, t'⟩ ⟨b, y, t⟩
  simp only [openWhiskerRight, reix, Matrix.of_apply, Matrix.submatrix_apply, Equiv.prodCongr_apply,
    Equiv.coe_refl, Prod.map, id]

/-- Reindexing is multiplicative. -/
theorem reix_mul_reix (eu : Y' ≃ Y) (ev : Z' ≃ Z) (ew : W' ≃ W) (A : Matrix (X × W) (X × Z) ℂ)
    (B : Matrix (X × Z) (X × Y) ℂ) : reix ev ew A * reix eu ev B = reix eu ew (A * B) := by
  unfold reix
  exact Matrix.submatrix_mul_equiv _ _ _ _ _

/-- Reindexing twice is reindexing along the composites. -/
theorem reix_reix (eu : Y' ≃ Y) (ev : Z' ≃ Z) (eu' : W ≃ Y') (ev' : W' ≃ Z') (f : Matrix (X × Z) (X × Y) ℂ) :
    reix eu' ev' (reix eu ev f) = reix (eu'.trans eu) (ev'.trans ev) f := by
  ext ⟨_, _⟩ ⟨_, _⟩
  rfl

/-- The right tensor rule of the identity is the identity. -/
theorem openWhiskerRight_one : openWhiskerRight T (1 : Matrix (X × Y) (X × Y) ℂ) = 1 := by
  ext ⟨r, y, t⟩ ⟨b, y', t'⟩
  simp only [openWhiskerRight, Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq]
  by_cases h₁ : r = b <;> by_cases h₂ : y = y' <;> by_cases h₃ : t = t' <;> simp [h₁, h₂, h₃]

/-- The left tensor rule of the identity through a passage with orthonormal columns is the identity. -/
theorem openWhiskerLeft_one {c : Matrix (T × X) (X × T) ℂ} (hc : cᴴ * c = 1) :
    openWhiskerLeft c (1 : Matrix (X × Y) (X × Y) ℂ) = 1 := by
  ext ⟨r, t', z⟩ ⟨b, t, y⟩
  rw [openWhiskerLeft_apply]
  have h := congrFun (congrFun hc (r, t')) (b, t)
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type] at h
  simp only [Matrix.one_apply, Prod.mk.injEq] at h ⊢
  by_cases hz : z = y
  · subst hz
    simp only [and_true, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true] at h ⊢
    exact h
  · simp [hz]

/-- Reindexing undoes the reindexing along the inverses. -/
theorem reix_submatrix_symm (eu : Y' ≃ Y) (ev : Z' ≃ Z) (f : Matrix (X × Z') (X × Y') ℂ) :
    reix eu ev (f.submatrix (Prod.map id ev.symm) (Prod.map id eu.symm)) = f := by
  ext ⟨_, _⟩ ⟨_, _⟩
  simp only [reix, Matrix.submatrix_apply, Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map_apply, id_eq,
    Equiv.symm_apply_apply]

/-- An identification of coordinates along a composite of identifications of types. -/
theorem equiv_cast_trans_of_eq {α β γ T₀ T₁ : Type} (p : α = γ) (q : α = β) (r : β = γ) (F : γ ≃ T₁)
    (G : β ≃ T₀) (H : α ≃ T₀) (σ : T₀ ≃ T₁) (h₁ : H = (Equiv.cast q).trans G)
    (h₂ : (Equiv.cast r).trans F = G.trans σ) : (Equiv.cast p).trans F = H.trans σ := by
  subst h₁ q r
  exact h₂.trans (Equiv.ext fun _ => rfl)

end SymPlGH.Evaluation.Odd.Fine
