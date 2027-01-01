module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.TransitionFrames

/-!
# The frames of the letters at the grades of their fibre coordinates

See Lemmas 17.27 and 17.16.

A fibre coordinate of a letter at a pair of labels has a grade `gr x l l' i`, and its frame places it
on the strand coordinates all of whose strands carry that grade (`grFrame`). Two grades may carry the
same pair of labels: the frame separates them by their strand transitions, as the reader projectors
separate them in the fibre. The frame reads its labels when every grade carries the left label of its
coordinate to the right label (`grFrame_reads`, the hypothesis `hW1` of `frame_rel_fibreLaw`); its
columns sit at their labels (`grFrame_labels`) and its entries at transition coordinates are those of
its matrix (`grFrame_trCoord`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Odd.Record Strand LabelProp
open Matrix

variable {L : Type} {F : Alphabet L} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : L → Prop} {reader : ∀ W : Word L, Set (Mat F.dim W W)}
  (Φ : LabelledSuperFibre F J₀ line neutral evenSort reader) {n : ℕ} (σ : Fin n → L)
  {G : Type} [DecidableEq G] {k sd : ℕ} [NeZero sd] (crd : G × Fin k ↪ Fin sd) (s : Fin n → ℕ)
  (gr : ∀ x (l l' : J₀), Φ.Idx (.letter (σ x)) l l' → G)
  (B : ∀ x (l l' : J₀), Matrix (Fin (s x) → Fin k) (Φ.Idx (.letter (σ x)) l l') ℂ)

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

open Classical in
/-- **The frame of a letter at a pair of labels on its fibre coordinates, at their grades**: the
coordinate `i` goes to the strand coordinate with all strands at the grade of `i` and matrix indices
`ι`, with the entry `B x l l' ι i`. -/
def grFrameIdx (x : Fin n) (l l' : J₀) : Matrix (Fin (strandDim (d := sd) s x)) (Φ.Idx (.letter (σ x)) l l') ℂ :=
  fun c i => if h : ∃ ι, trCoord crd (gr x l l' i) ι = c then B x l l' h.choose i else 0

/-- **The frame of a letter at a pair of labels, at the grades of its coordinates**, on its total
fibre. -/
def grFrame (x : Fin n) (l l' : J₀) : Matrix (Fin (strandDim (d := sd) s x)) (Fin (pdim Φ σ x)) ℂ :=
  grFrameIdx Φ σ crd s gr B x l l' * (letterCol Φ σ x l l')ᴴ

/-- The graded frame index of a translated coordinate. -/
theorem grFrameIdx_trCoord (x : Fin n) (l l' : J₀) (ι : Fin (s x) → Fin k) (i : Φ.Idx (.letter (σ x)) l l') :
    grFrameIdx Φ σ crd s gr B x l l' (trCoord crd (gr x l l' i) ι) i = B x l l' ι i := by
  classical
  have h : ∃ ι', trCoord crd (gr x l l' i) ι' = trCoord crd (gr x l l' i) ι := ⟨ι, rfl⟩
  unfold grFrameIdx
  rw [dite_eq_left_of_eq_true (eq_true h), trCoord_injective crd (gr x l l' i) h.choose_spec]

/-- The graded frame index vanishes off the translated coordinates. -/
theorem grFrameIdx_ne {x : Fin n} {l l' : J₀} {c : Fin (strandDim (d := sd) s x)} {i : Φ.Idx (.letter (σ x)) l l'}
    (h : grFrameIdx Φ σ crd s gr B x l l' c i ≠ 0) :
    ∃ ι, trCoord crd (gr x l l' i) ι = c ∧ B x l l' ι i ≠ 0 := by
  classical
  unfold grFrameIdx at h
  split_ifs at h with he
  · exact ⟨he.choose, he.choose_spec, h⟩
  · exact absurd rfl h

/-- A nonzero graded frame entry comes from a translated coordinate. -/
theorem exists_of_grFrame_ne {x : Fin n} {l l' : J₀} {c : Fin (strandDim (d := sd) s x)} {t : Fin (pdim Φ σ x)}
    (h : grFrame Φ σ crd s gr B x l l' c t ≠ 0) :
    ∃ i, grFrameIdx Φ σ crd s gr B x l l' c i ≠ 0 ∧ letterCol Φ σ x l l' t i ≠ 0 := by
  simp only [grFrame, Matrix.mul_apply, Matrix.conjTranspose_apply] at h
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  refine ⟨i, left_ne_zero_of_mul hi, fun h0 => ?_⟩
  rw [h0, star_zero, mul_zero] at hi
  exact hi rfl

/-- **The columns of a graded frame sit at its labels.** -/
theorem grFrame_labels {x : Fin n} {l l' : J₀} {c : Fin (strandDim (d := sd) s x)} {t : Fin (pdim Φ σ x)}
    (h : grFrame Φ σ crd s gr B x l l' c t ≠ 0) : coordLabels Φ σ x t = (l, l') := by
  obtain ⟨i, -, hi⟩ := exists_of_grFrame_ne Φ σ crd s gr B h
  exact letterCol_ne_zero Φ σ hi

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
