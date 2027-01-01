module

public import SymPlGH.Evaluation.Odd.Fine.RefineCorner
public import SymPlGH.Evaluation.Odd.Fine.OpenedStrandLaws

/-!
# Maps of openings at a corner carried to the refined reference (Lemma 15.17)

See Lemma 15.17.

A map of the openings of two carriers at a corner `V` of the old reference whose realization along the chain commutes
with the opened right actions of the refined reference through the passages of the two carriers there
(`RefChain.Natural`) is carried to a map of the openings at the corner `V'` of the refined reference (`refineHom`), with
the matrix `refineMat` (`refineHom_mat`). The realization of `P ⊗ 1` is the right multiplication by the chained value
of `P` at the unit (`realizeMat_kron_one`), so the refined map is unital when `V'` lies under the image of the corner
`V` (`refineMat_one`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix MulOpposite SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
open scoped Kronecker

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ} {k : ℕ}
  {R : F.SlotResolution sort k} {k' : ℕ} {m' : Matrix (Fin k') (Fin k' × Fin k') ℂ} {η' : Matrix (Fin k') Unit ℂ}
  (Cn : RefChain R m' η') {r : ℕ} {V : Matrix (Fin k) (Fin r) ℂ} {r' : ℕ} {V' : Matrix (Fin k') (Fin r') ℂ}
  {Y Z : Type} [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]
  (hV : CornerData R.refAlg V) (hp : V * Vᴴ ∈ R.refAlg)
  (hV' : CornerData (regularAlg m' Cn.laws) V') (hp' : V' * V'ᴴ ∈ regularAlg m' Cn.laws)
  {cY₀ : Matrix (Y × Fin k) (Fin k × Y) ℂ} {cZ₀ : Matrix (Z × Fin k) (Fin k × Z) ℂ}
  {cY : Matrix (Y × Fin k') (Fin k' × Y) ℂ} {cZ : Matrix (Z × Fin k') (Fin k' × Z) ℂ}
  (cuY₀ : cY₀ᴴ * cY₀ = 1) (cuY₀' : cY₀ * cY₀ᴴ = 1)
  (passMulY₀ : ∀ y' v x y'' y, ∑ t, cY₀ (y', v) (t, y) * F.compMulOf sort R.ι t (x, y'') =
    ∑ y₁, ∑ s, ∑ t, cY₀ (y₁, s) (y'', y) * cY₀ (y', t) (x, y₁) * F.compMulOf sort R.ι v (t, s))
  (cuZ₀ : cZ₀ᴴ * cZ₀ = 1) (cuZ₀' : cZ₀ * cZ₀ᴴ = 1)
  (passMulZ₀ : ∀ y' v x y'' y, ∑ t, cZ₀ (y', v) (t, y) * F.compMulOf sort R.ι t (x, y'') =
    ∑ y₁, ∑ s, ∑ t, cZ₀ (y₁, s) (y'', y) * cZ₀ (y', t) (x, y₁) * F.compMulOf sort R.ι v (t, s))
  (cuY : cYᴴ * cY = 1) (cuY' : cY * cYᴴ = 1)
  (passMulY : ∀ y' v x y'' y, ∑ t, cY (y', v) (t, y) * m' t (x, y'') =
    ∑ y₁, ∑ s, ∑ t, cY (y₁, s) (y'', y) * cY (y', t) (x, y₁) * m' v (t, s))
  (cuZ : cZᴴ * cZ = 1) (cuZ' : cZ * cZᴴ = 1)
  (passMulZ : ∀ y' v x y'' y, ∑ t, cZ (y', v) (t, y) * m' t (x, y'') =
    ∑ y₁, ∑ s, ∑ t, cZ (y₁, s) (y'', y) * cZ (y', t) (x, y₁) * m' v (t, s))

/-- **The realization of a matrix of the reference beside the identity** is the right multiplication by its chained
value at the unit. -/
theorem realizeMat_kron_one (P : Matrix (Fin k) (Fin k) ℂ) :
    Cn.realizeMat (P ⊗ₖ (1 : Matrix Y Y ℂ)) = frobRight m' (Cn.K * (P * R.unitCol)) ⊗ₖ (1 : Matrix Y Y ℂ) := by
  unfold RefChain.realizeMat indMat
  have hcol : ∀ z y : Y, fcol R.unitCol (P ⊗ₖ (1 : Matrix Y Y ℂ)) z y = if z = y then P * R.unitCol else 0 := by
    intro z y
    unfold fcol blockAt
    by_cases h : z = y
    · subst h; simp only [ite_true]; congr 1; ext a b; simp
    · simp only [h, ite_false]; ext a u; simp [kroneckerMap_apply, Matrix.mul_apply, h]
  have h0 : frobRight m' (0 : Matrix (Fin k') Unit ℂ) = 0 := by
    unfold frobRight; ext i j; simp
  have hcol' : ∀ z y : Y, frobRight m' (Cn.K * fcol R.unitCol (P ⊗ₖ (1 : Matrix Y Y ℂ)) z y) =
      if z = y then frobRight m' (Cn.K * (P * R.unitCol)) else 0 := by
    intro z y
    rw [hcol]
    split_ifs
    · rfl
    · rw [Matrix.mul_zero, h0]
  simp only [hcol']
  have inner : ∀ y : Y, (∑ z : Y, (if z = y then frobRight m' (Cn.K * (P * R.unitCol)) else 0) ⊗ₖ
      Matrix.single z y (1 : ℂ)) = frobRight m' (Cn.K * (P * R.unitCol)) ⊗ₖ Matrix.single y y (1 : ℂ) := by
    intro y
    rw [Finset.sum_eq_single y (fun z _ hz => by rw [ite_eq_right_iff.mpr (fun h => absurd h hz), zero_kronecker])
      (fun h => absurd (Finset.mem_univ y) h), ite_eq_left_iff.mpr (fun h => absurd rfl h)]
  simp only [inner]
  rw [← sum_kron_right]
  congr 1
  ext a b
  rw [Matrix.sum_apply, Matrix.one_apply]
  simp only [Matrix.single_apply]
  by_cases hab : a = b
  · subst hab; simp
  · rw [Finset.sum_eq_zero (fun y _ => by
      by_cases h1 : y = a
      · subst h1; simp [hab]
      · simp [h1])]
    simp [hab]

include hV' in
/-- **The refined map is unital** when the image of the corner `V` fixes `V'`. -/
theorem refineMat_one (hsub : frobRight m' (Cn.K * (V * Vᴴ * R.unitCol)) * V' = V') :
    refineMat Cn V V' (1 : Matrix (Fin r × Y) (Fin r × Y) ℂ) = 1 := by
  unfold refineMat
  rw [cornerExtend_one, realizeMat_kron_one, cornerKron_mul, cornerKron_mul, Matrix.mul_assoc, hsub, hV'.iso,
    one_kronecker_one]

/-- A map of openings at the corner `V` commutes with the compressed left actions. -/
theorem cornerLeftComm_of_bimHom
    (f : Chains.BimHom (openedStrandBim R.specialDaggerFrobenius hV hp cuY₀ cuY₀' R.unitValue_eq_leftTrace passMulY₀)
      (openedStrandBim R.specialDaggerFrobenius hV hp cuZ₀ cuZ₀' R.unitValue_eq_leftTrace passMulZ₀)) :
    CornerLeftComm (F.compMulOf sort R.ι) R.specialDaggerFrobenius V f.mat :=
  fun T hT => f.left_comm ⟨T, hT⟩

/-- **A map of openings at the corner `V` carried to the corner `V'` of the refined reference** (Lemma 15.17): when
the realization of its extension commutes with the opened right actions of the refined reference through the passages
`cY`, `cZ`, the refined map is a map of the openings at `V'`. -/
def refineHom
    (f : Chains.BimHom (openedStrandBim R.specialDaggerFrobenius hV hp cuY₀ cuY₀' R.unitValue_eq_leftTrace passMulY₀)
      (openedStrandBim R.specialDaggerFrobenius hV hp cuZ₀ cuZ₀' R.unitValue_eq_leftTrace passMulZ₀))
    (hn : Cn.Natural cY cZ (cornerExtend V f.mat)) :
    Chains.BimHom (openedStrandBim Cn.laws hV' hp' cuY cuY' Cn.std passMulY)
      (openedStrandBim Cn.laws hV' hp' cuZ cuZ' Cn.std passMulZ) where
  mat := refineMat Cn V V' f.mat
  left_comm T := refineMat_left Cn hV' f.mat T.2
  right_comm b := refineMat_right Cn hV' hp' cuZ cuZ' passMulZ cuY cuY' passMulY f.mat hn b.unop

theorem refineHom_mat
    (f : Chains.BimHom (openedStrandBim R.specialDaggerFrobenius hV hp cuY₀ cuY₀' R.unitValue_eq_leftTrace passMulY₀)
      (openedStrandBim R.specialDaggerFrobenius hV hp cuZ₀ cuZ₀' R.unitValue_eq_leftTrace passMulZ₀))
    (hn : Cn.Natural cY cZ (cornerExtend V f.mat)) :
    (refineHom Cn hV hp hV' hp' cuY₀ cuY₀' passMulY₀ cuZ₀ cuZ₀' passMulZ₀ cuY cuY' passMulY cuZ cuZ' passMulZ f
      hn).mat = refineMat Cn V V' f.mat := rfl

end SymPlGH.Evaluation.Odd.Fine
