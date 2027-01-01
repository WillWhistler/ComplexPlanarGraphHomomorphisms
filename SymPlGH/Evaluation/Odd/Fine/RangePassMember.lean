module

public import SymPlGH.Evaluation.Odd.Fine.PaletteFrameBank
public import SymPlGH.Evaluation.Odd.Fine.PassageRestrict
public import SymPlGH.Evaluation.Odd.Record.PaletteMates

@[expose] public section

attribute [local simp] Function.swap

/-!
# The restricted padded passage as a scaled member of the palette (Lemma 15.16, Step 1)

Lemma 15.16 (the cable of `c` and of its genuine mate; the padding, read on the range of `E_T`),
Section 15 (a supported actual map is the restriction of an actual map to the
ranges of actual orthogonal projections).

For a palette frame datum, a frame matrix `N` from the frame beside the word `w u` to the frame beside `u w`, and an
isometry `ι` onto the range of a member projection `E` on the frame beside `u`, the restricted padded passage
`c^A = (ι ⊗ 1)ᴴ N Πᴴ (1 ⊗ ι)` (`rangePass`, `Π` the passage of the frame through `w` beside `u`) is a scaled member of
the palette from `w` followed by the range of `E` to the range followed by `w`, at the range chart `J ι` of the frame
beside `u` (`PaletteFrameData.rangePass_scaledMem`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd
  SymPlGH.Decision.Spaces Word
open SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.Record.Direct
open scoped Kronecker

namespace PaletteFrameData

variable {q : ℕ} {Pr : Presentation q q} {Pal : ResiduePalette Pr}
  {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ}
  {L : Type} {Y : L → Type} [∀ a, Fintype (Y a)] [∀ a, DecidableEq (Y a)]
  (D : PaletteFrameData Pal F Y) {n : ℕ} (sort : Fin (n + 2) → σ) {P : ∀ a, F.Carrier (Y a)}

/-- The adjoint of the isometry `ι ⊗ 1_Z` reassociated, applied to a matrix, is the adjoint of `ι ⊗ 1_Z` applied to
the matrix with its output reassociated. -/
theorem outIsom_conjTranspose_mul {X W Z K : Type} [Fintype X] [DecidableEq X] [Fintype W] [DecidableEq W]
    [Fintype Z] [DecidableEq Z] [Fintype K] {Q : Type} (ι : Matrix (X × W) K ℂ)
    (M : Matrix (X × (W × Z)) Q ℂ) :
    (outIsom ι Z)ᴴ * M = (ι ⊗ₖ (1 : Matrix Z Z ℂ))ᴴ * M.submatrix (Equiv.prodAssoc X W Z) id := by
  have hM : M = (M.submatrix (Equiv.prodAssoc X W Z) id).submatrix (Equiv.prodAssoc X W Z).symm
      (Equiv.refl Q) := by
    ext a b
    simp
  conv_lhs => rw [hM]
  rw [outIsom, conjTranspose_submatrix, submatrix_mul_equiv]
  rfl

/-- **The restricted padded passage with its output reassociated**: `c^A = (ι ⊗ 1)ᴴ (N Πᴴ (1 ⊗ ι))` with the output of
`N Πᴴ (1 ⊗ ι)` regrouped from `X ⊗ (W ⊗ Z)` to `(X ⊗ W) ⊗ Z`. -/
theorem rangePass_eq_submatrix {X W Z K : Type} [Fintype X] [DecidableEq X] [Fintype W] [DecidableEq W]
    [Fintype Z] [DecidableEq Z] [Fintype K] [DecidableEq K] (c : Matrix (Z × X) (X × Z) ℂ)
    (N : Matrix (X × (W × Z)) (X × (Z × W)) ℂ) (ι : Matrix (X × W) K ℂ) :
    rangePass c N ι = (ι ⊗ₖ (1 : Matrix Z Z ℂ))ᴴ *
      (N * (passInMat c W)ᴴ * ((1 : Matrix Z Z ℂ) ⊗ₖ ι)).submatrix (Equiv.prodAssoc X W Z) id := by
  unfold rangePass
  rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc N, outIsom_conjTranspose_mul]

/-- **The restricted padded passage is a scaled member** (Lemma 15.16): for a frame member `N` from the
frame beside `w u` to the frame beside `u w`, a member projection `E` on the frame beside `u` and an isometry `ι` onto
its range, `c^A = (ι ⊗ 1)ᴴ N Πᴴ (1 ⊗ ι)` is a scaled member from `w` followed by the range of `E` to the range followed
by `w`, at the range chart `J ι`. -/
theorem rangePass_scaledMem (adj : Pal.AdjointClosed) (hP : D.SlotPasses P) (w u : Word L)
    {N : Matrix (F.Tup sort × wordTy Y (.tensor u w)) (F.Tup sort × wordTy Y (.tensor w u)) ℂ}
    (hN : N ∈ D.mem sort (.tensor w u) (.tensor u w))
    {E : Matrix (F.Tup sort × wordTy Y u) (F.Tup sort × wordTy Y u) ℂ}
    (hE : E ∈ Pal.currentCodeMapBank (D.fullShores sort u) (D.fullShores sort u) (D.fullCurrents sort u)
      (D.fullCurrents sort u) (D.fullChart sort u) (D.fullChart sort u))
    {K : Type} [Fintype K] [DecidableEq K] {ι : Matrix (F.Tup sort × wordTy Y u) K ℂ} (range : ι * ιᴴ = E) :
    rangePass (F.framePassage (wordCar P w) sort) N ι ∈ Pal.ScaledMem
      (Fin.append (D.palShores w) (D.fullShores sort u)) (Fin.append (D.fullShores sort u) (D.palShores w))
      (Fin.append (D.palCurrents w) (D.fullCurrents sort u)) (Fin.append (D.fullCurrents sort u) (D.palCurrents w))
      (orderedProductChart (D.palChart w) (D.fullChart sort u * ι))
      (orderedProductChart (D.fullChart sort u * ι) (D.palChart w)) := by
  have proj : ι * ιᴴ ∈ Pal.currentCodeMapBank (D.fullShores sort u) (D.fullShores sort u) (D.fullCurrents sort u)
      (D.fullCurrents sort u) (D.fullChart sort u) (D.fullChart sort u) := by rw [range]; exact hE
  have back := ResiduePalette.scaledMem_adjoint' adj (D.passIn_mem sort hP w u)
  have first := ResiduePalette.scaledMem_series (D.full_iso sort (.tensor w u)) back hN
  have isoIn := orderedProductChart_isometry (D.palChart w) (D.fullChart sort u) (D.pal_iso w) (D.full_iso sort u)
  have restricted := ResiduePalette.scaledMem_rangeIn isoIn
    (Pal.currentCodeMapBank_rangeProj_oneLeft (D.pal_wire w) proj) first
  rw [orderedProductChart_mul_kronecker, Matrix.mul_one] at restricted
  have moved := ResiduePalette.scaledMem_map (fun T => T.submatrix (Equiv.prodAssoc (F.Tup sort) (wordTy Y u)
      (wordTy Y w)) id) (fun e T => rfl) (fun T hT => Pal.currentCodeMapBank_assocOutputLeft hT) restricted
  obtain ⟨e, he, h⟩ := moved
  refine ⟨e, he, ?_⟩
  have out := Pal.currentCodeMapBank_rangeOut_fst (D.full_iso sort u) (D.pal_iso w) proj (D.pal_wire w) h
  rw [Matrix.mul_smul] at out
  convert out using 2
  exact rangePass_eq_submatrix _ _ _

end PaletteFrameData

end SymPlGH.Evaluation.Odd.Fine
