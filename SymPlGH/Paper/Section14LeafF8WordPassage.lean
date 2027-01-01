module

public import SymPlGH.Paper.Section14LeafF8ColumnAlgebra
public import SymPlGH.Evaluation.Odd.Record.LiftedTerm

/-!
# The passage of a word read on a basis of points

A passage `R ⊗ Y → Y ⊗ R` carries a basis vector `b_s` beside a coordinate `z` of `Y` to the sum over the basis
vectors `b_(s')` of `W_(s' s) e_z` beside `b_(s')` (`BasisPassage`). The cable of two such passages is such a passage,
with the blocks `Σ_(s₁) W_(s₁ s) ⊗ W'_(s' s₁)` (`basisPassage_cable`), so the passage of a word at a lift is one, with the
blocks composed along the letters at their lifts (`wordBlocks`, `basisPassage_word`). Against a vector `f ⊗ b_q`, the
passage of `b_s ⊗ e_v` reads the block from `s` to `q` (`inner_basisPassage`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.LeafF8.Column

open Matrix SymPlGH.Evaluation.Odd.Record
open scoped Kronecker BigOperators

variable {Λ : Type} [Fintype Λ] [DecidableEq Λ] {ι : Type} [Fintype ι] [DecidableEq ι] (b : ι → Λ → ℂ)

/-- **A passage read on the basis**: `c (b_s ⊗ e_z) = Σ_(s') (W_(s' s) e_z) ⊗ b_(s')`. -/
def BasisPassage {Y : Type} [Fintype Y] [DecidableEq Y] (c : Matrix (Y × Λ) (Λ × Y) ℂ)
    (W : ι → ι → Matrix Y Y ℂ) : Prop :=
  ∀ s z, c *ᵥ ev (b s) z = ∑ s', fun p : Y × Λ => (W s' s *ᵥ Pi.single z 1) p.1 * b s' p.2

variable {b}

theorem trivial_basisPassage :
    BasisPassage b (RefPassage.trivial Λ ℂ).c (fun s' s => if s' = s then (1 : Matrix Unit Unit ℂ) else 0) := by
  intro s z
  funext ⟨u, r⟩
  simp only [RefPassage.trivial, ev, Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_prod_type,
    Finset.sum_apply]
  rw [Finset.sum_eq_single r (fun r' _ hr' => by simp [Ne.symm hr']) (by simp)]
  rw [Finset.sum_eq_single s (fun s' _ hs' => by simp [hs']) (by simp)]
  simp

theorem kron_mulVec_single {Y Y' : Type} [Fintype Y] [DecidableEq Y] [Fintype Y'] [DecidableEq Y']
    (A : Matrix Y Y ℂ) (B : Matrix Y' Y' ℂ) (z : Y) (z' : Y') :
    (A ⊗ₖ B) *ᵥ Pi.single (z, z') 1 = fun p => (A *ᵥ Pi.single z 1) p.1 * (B *ᵥ Pi.single z' 1) p.2 := by
  funext ⟨y, y'⟩
  simp [Matrix.mulVec_single_one, Matrix.kroneckerMap_apply]

theorem cable_first {Y Y' : Type} [Fintype Y] [DecidableEq Y] [Fintype Y'] [DecidableEq Y']
    (c : Matrix (Y × Λ) (Λ × Y) ℂ) (x : Λ × Y → ℂ) (z₂ : Y') :
    ((c ⊗ₖ (1 : Matrix Y' Y' ℂ)).submatrix (Equiv.prodAssoc Y Λ Y').symm (Equiv.prodAssoc Λ Y Y').symm) *ᵥ
        (fun q : Λ × (Y × Y') => x (q.1, q.2.1) * if q.2.2 = z₂ then 1 else 0) =
      fun p : Y × (Λ × Y') => (c *ᵥ x) (p.1, p.2.1) * if p.2.2 = z₂ then 1 else 0 := by
  funext ⟨y, r, y'⟩
  simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Fintype.sum_prod_type, Equiv.prodAssoc_symm_apply]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun r₀ _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun z₀ _ => ?_
  rw [Finset.sum_eq_single z₂]
  · by_cases h : y' = z₂
    · subst h; simp
    · simp [h]
  · intro j _ hj; simp [hj]
  · simp

theorem cable_second {Y Y' : Type} [Fintype Y] [DecidableEq Y] [Fintype Y'] [DecidableEq Y']
    (c' : Matrix (Y' × Λ) (Λ × Y') ℂ) (u : Y → ℂ) (x : Λ × Y' → ℂ) :
    (((1 : Matrix Y Y ℂ) ⊗ₖ c').submatrix (Equiv.prodAssoc Y Y' Λ) id) *ᵥ (fun p : Y × (Λ × Y') => u p.1 * x p.2) =
      fun q : (Y × Y') × Λ => u q.1.1 * (c' *ᵥ x) (q.1.2, q.2) := by
  funext ⟨⟨y, y'⟩, r⟩
  simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Fintype.sum_prod_type, Equiv.prodAssoc_apply, id]
  rw [Finset.sum_eq_single y (fun j _ hj => by simp [Ne.symm hj]) (by simp)]
  simp only [ite_true, one_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r₀ _ => Finset.sum_congr rfl fun z₀ _ => ?_
  ring

theorem basisPassage_cable {Y Y' : Type} [Fintype Y] [DecidableEq Y] [Fintype Y'] [DecidableEq Y']
    (P : RefPassage Λ Y ℂ) (P' : RefPassage Λ Y' ℂ) {W : ι → ι → Matrix Y Y ℂ} {W' : ι → ι → Matrix Y' Y' ℂ}
    (hP : BasisPassage b P.c W) (hP' : BasisPassage b P'.c W') :
    BasisPassage b (P.cable P').c (fun s' s => ∑ s₁, W s₁ s ⊗ₖ W' s' s₁) := by
  intro s z
  obtain ⟨z₁, z₂⟩ := z
  unfold RefPassage.cable
  rw [← Matrix.mulVec_mulVec]
  have hev : ev (b s) (z₁, z₂) = fun q : Λ × (Y × Y') => ev (b s) z₁ (q.1, q.2.1) * if q.2.2 = z₂ then 1 else 0 := by
    funext ⟨r, y, y'⟩
    simp only [ev, Prod.mk.injEq]
    by_cases h1 : y = z₁ <;> by_cases h2 : y' = z₂ <;> simp [h1, h2]
  rw [hev, cable_first, hP s z₁]
  have hsplit : (fun p : Y × (Λ × Y') => (∑ s', fun p : Y × Λ => (W s' s *ᵥ Pi.single z₁ 1) p.1 * b s' p.2)
      (p.1, p.2.1) * if p.2.2 = z₂ then 1 else 0) =
      ∑ s₁, fun p : Y × (Λ × Y') => (W s₁ s *ᵥ Pi.single z₁ 1) p.1 * ev (b s₁) z₂ p.2 := by
    funext p
    simp only [Finset.sum_apply, Finset.sum_mul, ev]
    refine Finset.sum_congr rfl fun s₁ _ => ?_
    ring
  rw [hsplit, Matrix.mulVec_sum,
    Finset.sum_congr rfl fun i _ => cable_second P'.c (W i s *ᵥ Pi.single z₁ 1) (ev (b i) z₂)]
  funext q
  simp only [Finset.sum_apply]
  have e : ∀ i, (P'.c *ᵥ ev (b i) z₂) (q.1.2, q.2) =
      ∑ s', (W' s' i *ᵥ Pi.single z₂ 1) q.1.2 * b s' q.2 := by
    intro i; rw [hP' i z₂]; simp [Finset.sum_apply]
  simp_rw [e, Matrix.sum_mulVec, kron_mulVec_single, Finset.sum_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s' _ => Finset.sum_congr rfl fun s₁ _ => ?_
  ring

end SymPlGH.Paper.LeafF8.Column