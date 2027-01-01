module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.LabelledReading
public import SymPlGH.Evaluation.Ordinary.Record.Strands.QTupleFrames
public import SymPlGH.Evaluation.Ordinary.Record.Strands.KronRange

/-!
# Lemma 17.27: the slots of a wire are pinned by isometric frames

The slots of Lemma 17.27 are the strands of the frames: a fibre coordinate of a letter at a pair of face labels
goes, by its graded frame, to the strand coordinate whose strands carry its grade and its matrix indices
(`grFrame`). When the coordinates of one grade are orthonormal on the index tuples (`GradedFramesOn`), the frame
of a letter at a pair of labels is an isometry on the coordinates at these labels (`grFrame_conj_mul`), and the frame
of a word along a label path is an isometry on the coordinate tuples fitting the path (`wordFrame_grFrame_conj_mul`).
So the coordinate space of a wire between two face labels is identified with a subspace of the product of its slots,
and an array read through the frames is determined by its matrix in the slots.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section17

open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Ordinary.TypedRecord SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon
open SymPlGH.Evaluation.Ordinary.TypedRecord.Strand SymPlGH.Evaluation.Ordinary.TypedRecord.LabelProp
open Matrix
open scoped Matrix BigOperators

variable {L : Type} {F : Alphabet L} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : L → Prop} {reader : ∀ W : Word L, Set (Mat F.dim W W)}
  (Φ : LabelledSuperFibre F J₀ line neutral evenSort reader) {n : ℕ} (σ : Fin n → L)
  {G : Type} [DecidableEq G] {k sd : ℕ} [NeZero sd] (crd : G × Fin k ↪ Fin sd) (s : Fin n → ℕ)

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

/-- Two strand coordinates of one transition each agree only at one transition, when the letter has a strand. -/
theorem trCoord_grade_eq {m : ℕ} (hm : 0 < m) {h h' : G} {ι ι' : Fin m → Fin k}
    (e : trCoord crd h ι = trCoord crd h' ι') : h = h' := by
  have e' := congrArg finFunctionFinEquiv.symm e
  simp only [trCoord, Equiv.symm_apply_apply] at e'
  exact (Prod.mk.inj (crd.injective (congrFun e' ⟨0, hm⟩))).1

open Classical in
/-- **The coordinate part of a graded frame is an isometry** on the fibre of a letter at a pair of labels. -/
theorem grFrameIdx_conj_mul (Fr : GradedFramesOn Φ σ G k s) (x : Fin n) (l l' : J₀) :
    (grFrameIdx Φ σ crd s Fr.gr Fr.B x l l')ᴴ * grFrameIdx Φ σ crd s Fr.gr Fr.B x l l' = 1 := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [conjTranspose_apply]
  -- the sum over the strand coordinates is a sum over the tuples of the grade of `i`
  have hsum : ∑ c, star (grFrameIdx Φ σ crd s Fr.gr Fr.B x l l' c i) * grFrameIdx Φ σ crd s Fr.gr Fr.B x l l' c j =
      ∑ ι, star (Fr.B x l l' ι i) * grFrameIdx Φ σ crd s Fr.gr Fr.B x l l' (trCoord crd (Fr.gr x l l' i) ι) j := by
    symm
    refine Fintype.sum_of_injective (trCoord crd (Fr.gr x l l' i)) (trCoord_injective crd _) _ _ ?_ ?_
    · intro c hc
      have h0 : grFrameIdx Φ σ crd s Fr.gr Fr.B x l l' c i = 0 := by
        unfold grFrameIdx
        rw [dite_eq_right]
        rintro ⟨ι, rfl⟩
        exact hc ⟨ι, rfl⟩
      rw [h0, star_zero, zero_mul]
    · intro ι
      rw [grFrameIdx_trCoord]
  rw [hsum]
  by_cases hg : Fr.gr x l l' i = Fr.gr x l l' j
  · have e : ∀ ι, grFrameIdx Φ σ crd s Fr.gr Fr.B x l l' (trCoord crd (Fr.gr x l l' i) ι) j = Fr.B x l l' ι j := by
      intro ι
      rw [hg, grFrameIdx_trCoord]
    simp only [e]
    rw [Fr.orth x l l' i j hg, Matrix.one_apply]
  · have e : ∀ ι, grFrameIdx Φ σ crd s Fr.gr Fr.B x l l' (trCoord crd (Fr.gr x l l' i) ι) j = 0 := by
      intro ι
      unfold grFrameIdx
      rw [dite_eq_right]
      rintro ⟨ι', e'⟩
      exact hg (trCoord_grade_eq crd (Fr.pos x) e').symm
    simp only [e, mul_zero, Finset.sum_const_zero]
    rw [Matrix.one_apply, ite_eq_right]
    rintro rfl
    exact hg rfl

open Classical in
/-- **The graded frame of a letter at a pair of labels is an isometry on the coordinates at these labels.** -/
theorem grFrame_conj_mul (Fr : GradedFramesOn Φ σ G k s) (x : Fin n) (l l' : J₀) :
    (grFrame Φ σ crd s Fr.gr Fr.B x l l')ᴴ * grFrame Φ σ crd s Fr.gr Fr.B x l l' =
      Matrix.diagonal fun t => if coordLabels Φ σ x t = (l, l') then 1 else 0 := by
  have e : (grFrame Φ σ crd s Fr.gr Fr.B x l l')ᴴ * grFrame Φ σ crd s Fr.gr Fr.B x l l' =
      letterCol Φ σ x l l' * (letterCol Φ σ x l l')ᴴ := by
    simp only [grFrame, conjTranspose_mul, conjTranspose_conjTranspose]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (grFrameIdx Φ σ crd s Fr.gr Fr.B x l l')ᴴ,
      grFrameIdx_conj_mul Φ σ crd s Fr x l l', Matrix.one_mul]
  rw [e]
  ext t t'
  rw [Matrix.mul_apply]
  simp only [conjTranspose_apply]
  rw [letterCol_mul_star, Matrix.diagonal_apply]
  by_cases h : t = t'
  · subst h
    simp
  · simp [h]

open Classical in
/-- **The frame of a word along a label path is an isometry on the coordinate tuples fitting the path.** -/
theorem wordFrame_grFrame_conj_mul (Fr : GradedFramesOn Φ σ G k s) (w : List (Fin n)) (p : Path J₀ w) :
    (wordFrame (grFrame Φ σ crd s Fr.gr Fr.B) w p)ᴴ * wordFrame (grFrame Φ σ crd s Fr.gr Fr.B) w p =
      Matrix.diagonal fun i => if Fits₀Of (coordLabels Φ σ) w p i then 1 else 0 :=
  wordFrame_conj_mul_fits (coordLabels Φ σ) (grFrame Φ σ crd s Fr.gr Fr.B)
    (fun x l l' => grFrame_conj_mul Φ σ crd s Fr x l l') w p

end SymPlGH.Paper.Section17
