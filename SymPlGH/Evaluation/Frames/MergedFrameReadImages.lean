module

public import SymPlGH.Evaluation.Frames.MergedFrame

/-!
# The merges at a read sort are the images of the coordinates of an action

See Lemma 13.19 (the reader of a slot is `∑ R(h_(i,·)) ⊗ ρ`; moving `γ_i(d)` from the left
to the right of `Y` by `c_Y` equals passing `d` through `Y` and merging it into that same slot there) and
Lemma 15.17.

An action read at the slots of a sort `s` by images `img i λ` of its coordinates `λ` is read on the lines of a merged
frame when each coordinate is carried by a line of the sort `s` whose merge into the place `(s, i)` is the right
multiplication by `img i λ` (`MergedFrame.ReadImg`). No point structure on the coordinates is asked: the merged lines
of a code of the frame are its coordinates, whether the code is commutative or not. The merges at a read sort by points
(`MergedFrame.ReadAt`) are of this form, with the points as coordinates and their images (`MergedFrame.ReadAt.toImg`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Frames

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains

namespace MergedFrame

variable {σ : Type} [Fintype σ] [DecidableEq σ] {slots : σ → ℕ} {k : ℕ} (MF : MergedFrame σ slots k)

/-- **The merges at a read sort are the images of the coordinates of an action** (Lemma 13.19): each
coordinate `λ` is carried by a line of the sort `s`, whose merge into the place `(s, i)` is the right multiplication by
the image `img i λ` of the coordinate at the slot. -/
structure ReadImg (s : σ) {Λ : Type} (img : Fin (slots s) → Λ → Fin k → ℂ) where
  /-- The line carrying a coordinate. -/
  line : Λ → MF.P
  line_sort : ∀ h, MF.sortP (line h) = s
  join : ∀ i h, MF.z (line h) (MF.place s i) = rightMulM MF.Fr.mul (img i h)

variable {MF}

end MergedFrame

end SymPlGH.Evaluation.Frames
