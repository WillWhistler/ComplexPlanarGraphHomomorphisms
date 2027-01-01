module

public import SymPlGH.Evaluation.Odd.Codes.LiftedCodeAssembly

/-!
# The crossings at independent points from the reading over two slots (Lemma 15.17)

Section 15 (for lifts at the first and the second pair of slots of `K := A ⊗ A`, the bundle
product `X_ ⊗ Y_` is `U_K(X^1 ⊗_K Y^2)` by an actual unitary, whose inverse sends `x ⊗ b ⊗ a ⊗ y` to the
result of crossing `b` with `a` by the old symmetry and applying the right `A`- and left `B`-actions to the adjacent
factors; the relative crossing of Lemma 15.16 between `X^1` and `Y^2` is transported through this unitary).

Let the lifted codes be read over one slot (`L`, `B`) and over two independent slots (`L2`, `B2`, the codes
`(s, false)` at the first slot and `(s, true)` at the second), with the point `(α, β)` of the two-slot reference
and identifications of the fibres of `(s, false)` at `(α, β)` with the fibre of `s` at `α` and of `(t, true)` with
the fibre of `t` at `β`, under which the products and units agree. The crossing at independent points is the read
crossing of `(s, false)` through `(t, true)` at `(α, β)`, transported (`twoSlotCross`). It is unitary and natural
for the product and the unit of `s` (`twoSlotCross_iso`, `_coiso`, `_mul`, `_unit`). With its restriction to equal
slots (the equal-slot summand of (b)), the opposite crossings and the braid relations on three independent slots,
these are the crossings at independent points (`IndependentCrossings.ofTwoSlot`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Detectors
open scoped Kronecker

section Transport

variable {Y Y' U U' V V' : Type} [Fintype Y] [DecidableEq Y] [Fintype Y'] [DecidableEq Y'] [Fintype U]
  [DecidableEq U] [Fintype U'] [DecidableEq U'] [Fintype V] [DecidableEq V] [Fintype V'] [DecidableEq V']
  (eY : Y' ≃ Y) (eU : U' ≃ U) (eV : V' ≃ V)

/-- A passage reindexed along equivalences of the carrier and of the passing code. -/
def reindexBoth (c : Matrix (Y × U) (U × Y) ℂ) : Matrix (Y' × U') (U' × Y') ℂ :=
  c.submatrix (Equiv.prodCongr eY eU) (Equiv.prodCongr eU eY)

/-- The blocks of a reindexed passage are the reindexed blocks. -/
theorem passageBlock_reindexBoth (c : Matrix (Y × U) (U × Y) ℂ) (a b : U') :
    passageBlock (reindexBoth eY eU c) a b = (passageBlock c (eU a) (eU b)).submatrix eY eY := rfl

/-- **Naturality is kept by reindexing.** -/
theorem matrixPassNatural_reindex {src : Matrix (Y × U) (U × Y) ℂ} {tgt : Matrix (Y × V) (V × Y) ℂ}
    {M : Matrix V U ℂ} (h : MatrixPassNatural src tgt M) :
    MatrixPassNatural (reindexBoth eY eU src) (reindexBoth eY eV tgt) (M.submatrix eV eU) := by
  rw [matrixPassNatural_iff_block] at h ⊢
  intro v u
  have hv := h (eV v) (eU u)
  simp only [passageBlock_reindexBoth, Matrix.submatrix_apply]
  have e1 : (∑ w : V', M (eV w) (eU u) • (passageBlock tgt (eV v) (eV w)).submatrix eY eY) =
      (∑ w : V, M w (eU u) • passageBlock tgt (eV v) w).submatrix eY eY := by
    rw [← Equiv.sum_comp eV]
    ext i j; simp [Matrix.sum_apply]
  have e2 : (∑ w : U', M (eV v) (eU w) • (passageBlock src (eU w) (eU u)).submatrix eY eY) =
      (∑ w : U, M (eV v) w • passageBlock src w (eU u)).submatrix eY eY := by
    rw [← Equiv.sum_comp eU]
    ext i j; simp [Matrix.sum_apply]
  rw [e1, e2, hv]

end Transport

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {d : MonoidalDagger C} {act : ActualClass d} {Λ : Type} {letter : Λ → C}
  {C₂ : Type u} [Category.{v} C₂] [MonoidalCategory C₂] [Preadditive C₂] [Linear ℂ C₂]
  [MonoidalPreadditive C₂] [MonoidalLinear ℂ C₂] {d₂ : MonoidalDagger C₂} {act₂ : ActualClass d₂}
  {Λ₂ : Type} {letter₂ : Λ₂ → C₂}

variable {N : SymmetricNeutralFamily act letter} {σ : Type}
  (L : LiftedCodeFamily N σ) (B : BlockReading d)
  {N₂ : SymmetricNeutralFamily act₂ letter₂}
  (L₂ : LiftedCodeFamily N₂ (σ × Bool)) (B₂ : BlockReading d₂) (hN₂ : ∀ s, B₂.neutral (N₂.obj (L₂.mem s)))
  (pt₂ : B.Pt → B.Pt → B₂.Pt)
  (e₁ : ∀ s α β, L₂.pt B₂ (s, false) (pt₂ α β) ≃ L.pt B s α)
  (e₂ : ∀ s α β, L₂.pt B₂ (s, true) (pt₂ α β) ≃ L.pt B s β)

end SymPlGH.Evaluation.Odd.Codes
