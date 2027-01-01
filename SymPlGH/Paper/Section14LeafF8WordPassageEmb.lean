module

public import SymPlGH.Paper.Section14LeafF8WordPassage
public import SymPlGH.Paper.Section14LeafF8ColumnBridge

/-!
# The passage of a lifted word read in `ℂ` on a basis of points

The passage of a word of lifted letters at a lift, read in `ℂ`, is the cable of the passages of its letters at their
lifts (`embMat_cable_c`); when every letter at every lift passes the basis by blocks (`BasisPassage`), so does every
word, by the blocks composed along the letters (`wordBlocks`, `basisPassage_wordPassageAt`), and the inner product of
the passage of `b_s ⊗ e_v` with `f ⊗ b_q` reads the block from `s` to `q` (`inner_basisPassage`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.LeafF8.Column

open Matrix SymPlGH.Evaluation.Odd.Record SymPlGH.Record.Direct
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker BigOperators

variable {L : ExactFieldPresentation} {Λ : Type} [Fintype Λ] [DecidableEq Λ]

/-- A passage over the record field read in `ℂ`. -/
def embRP {Y : Type} [Fintype Y] [DecidableEq Y] (P : RefPassage Λ Y L.K) : RefPassage Λ Y ℂ where
  c := embMat P.c
  cinv := embMat P.cinv
  c_cinv := by rw [← embMat_mul, P.c_cinv, embMat_one]
  cinv_c := by rw [← embMat_mul, P.cinv_c, embMat_one]

theorem embMat_cable_c {Y Y' : Type} [Fintype Y] [DecidableEq Y] [Fintype Y'] [DecidableEq Y']
    (P : RefPassage Λ Y L.K) (P' : RefPassage Λ Y' L.K) :
    embMat (P.cable P').c = ((embRP P).cable (embRP P')).c := by
  unfold RefPassage.cable embRP
  simp only
  rw [embMat_mul]
  congr 1
  · ext p q; simp only [embMat, Matrix.map_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
    split_ifs <;> simp
  · ext p q; simp only [embMat, Matrix.map_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
    split_ifs <;> simp

theorem embMat_trivial_c : embMat (RefPassage.trivial Λ L.K).c = (RefPassage.trivial Λ ℂ).c := by
  ext p q; simp [embMat, RefPassage.trivial]

variable {ι : Type} [Fintype ι] [DecidableEq ι] {b : ι → Λ → ℂ}
variable {n : ℕ} {H : Type} [Group H] (σ : Fin n → H) {dim : Fin n → ℕ}
  (Wl : H → ∀ a, ι → ι → Matrix (Fin (dim a)) (Fin (dim a)) ℂ)

/-- **The blocks of a word**: composed along its letters at their lifts. -/
def wordBlocks : ∀ w : List (Fin n), H → ι → ι → Matrix (WordIdx dim w) (WordIdx dim w) ℂ
  | [], _ => fun s' s => if s' = s then 1 else 0
  | a :: w, l => fun s' s => ∑ s₁, Wl l a s₁ s ⊗ₖ wordBlocks w (σ a * l) s' s₁

/-- **Every word passes the basis by its blocks** when every letter at every lift does. -/
theorem basisPassage_wordPassageAt (P : H → ∀ a, RefPassage Λ (Fin (dim a)) L.K)
    (hl : ∀ l a, BasisPassage b (embMat (P l a).c) (Wl l a)) :
    ∀ (w : List (Fin n)) (l : H), BasisPassage b (embMat (wordPassageAt σ P w l).c) (wordBlocks σ Wl w l)
  | [], l => by
      show BasisPassage b (embMat (RefPassage.trivial Λ L.K).c) _
      rw [embMat_trivial_c]
      exact trivial_basisPassage
  | a :: w, l => by
      show BasisPassage b (embMat ((P l a).cable (wordPassageAt σ P w (σ a * l))).c) _
      rw [embMat_cable_c]
      exact basisPassage_cable (embRP (P l a)) (embRP (wordPassageAt σ P w (σ a * l))) (hl l a)
        (basisPassage_wordPassageAt P hl w (σ a * l))

/-- **The inner product reads the block from `s` to `q`.** -/
theorem inner_basisPassage {mul : Matrix Λ (Λ × Λ) ℂ} {unit : Λ → ℂ} (pb : PointBasis mul unit b) {Y : Type}
    [Fintype Y] [DecidableEq Y] {c : Matrix (Y × Λ) (Λ × Y) ℂ} {W : ι → ι → Matrix Y Y ℂ}
    (hc : BasisPassage b c W) (s q : ι) (v : Y) (f : Y → ℂ) :
    star (c *ᵥ ev (b s) v) ⬝ᵥ (fun p => f p.1 * b q p.2) = star (W q s *ᵥ Pi.single v 1) ⬝ᵥ f := by
  rw [hc s v]
  have : ∀ s', star (fun p : Y × Λ => (W s' s *ᵥ Pi.single v 1) p.1 * b s' p.2) ⬝ᵥ (fun p => f p.1 * b q p.2) =
      (star (W s' s *ᵥ Pi.single v 1) ⬝ᵥ f) * (star (b s') ⬝ᵥ b q) := by
    intro s'
    simp only [dotProduct, Pi.star_apply, star_mul', Fintype.sum_prod_type, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun r _ => ?_
    ring
  rw [star_sum, sum_dotProduct]
  simp_rw [this, pb.orth]
  rw [Finset.sum_eq_single q (fun s' _ hs' => by simp [hs']) (by simp)]
  simp

end SymPlGH.Paper.LeafF8.Column
