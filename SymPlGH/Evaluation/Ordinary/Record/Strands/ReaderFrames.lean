module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.OneLetter

/-!
# The readers in the graded frames

See Theorem 17.23: at a fixed fibre label the projectors of the grade and of the two neutral readers
commute, since the neutral actions preserve grades and commute with each other, and their product is the identity
on the indicated corner and zero elsewhere.

A reader program puts one transition-graded letter on every strand of its letter, all at the
transition `g` of its tag, with matrices `M t` on the matrix indices (`readerKernel`). A matrix from
tuples of matrix indices to fibre coordinates is placed on the strand coordinates of one transition by
`grIdx`; the graded frames are built this way, coordinate by coordinate (`grFrameIdx_eq_grIdx`). The
reader acts on `grIdx h` by the tensor product of its matrices when `h = g`, and by zero otherwise
(`readerKernel_mul_grIdx`). So in the graded frames a reader acts by its matrices on the coordinates of
grade `g` and kills the others, and a block preserving the grades acts by its matrix; the reader
relation on a letter holds exactly when the block of the reader is, in matrix-unit coordinates, the
tensor product of the matrices of the reader on the coordinates of grade `g` and zero on the others
(`readerKernel_frame`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Odd.Record Strand LabelProp
open Matrix

section Strands

variable {G : Type} [DecidableEq G] {k sd : ℕ} (crd : G × Fin k ↪ Fin sd)

/-- The tensor product of matrices on the matrix indices of `m` strands. -/
def tensorIdx {m : ℕ} (M : Fin m → Matrix (Fin k) (Fin k) ℂ) : Matrix (Fin m → Fin k) (Fin m → Fin k) ℂ :=
  Matrix.of fun ι' ι => ∏ t, M t (ι' t) (ι t)

/-- **A matrix on tuples of matrix indices placed at the transition `h`**: the row `ι` goes to the strand
coordinate with all strands at `(h, ι t)`. -/
def grIdx {m : ℕ} {I : Type} (h : G) (Bm : Matrix (Fin m → Fin k) I ℂ) : Matrix (Fin (sd ^ m)) I ℂ :=
  fun c i => ∑ ι, if c = trCoord crd h ι then Bm ι i else 0

/-- **The kernel of a reader on `m` strands**: on every strand the graded letter at the transition `g`
with the matrix `M t`. -/
def readerKernel {m : ℕ} (g : G) (M : Fin m → Matrix (Fin k) (Fin k) ℂ) :
    Matrix (Fin (sd ^ m)) (Fin (sd ^ m)) ℂ :=
  fun c' c => ∏ t, gradedL crd (moveL g g (M t)) (finFunctionFinEquiv.symm c' t) (finFunctionFinEquiv.symm c t)

/-- The digits of a translated coordinate. -/
theorem trCoord_symm {m : ℕ} (h : G) (ι : Fin m → Fin k) (t : Fin m) :
    finFunctionFinEquiv.symm (trCoord crd h ι) t = crd (h, ι t) := by
  simp [trCoord]

/-- A coordinate all of whose strands are real at `g` is a transition coordinate. -/
theorem exists_trCoord_of_forall {m : ℕ} (g : G) (c : Fin (sd ^ m))
    (h : ∀ t, ∃ j, crd (g, j) = finFunctionFinEquiv.symm c t) : ∃ ι, trCoord crd g ι = c := by
  choose ι hι using h
  refine ⟨ι, ?_⟩
  apply finFunctionFinEquiv.symm.injective
  funext t
  rw [trCoord_symm, hι]

/-- A sum over tuples restricted to one translated coordinate. -/
theorem sum_trCoord_ite {m : ℕ} (g : G) (c : Fin (sd ^ m)) (f : (Fin m → Fin k) → ℂ) :
    (∑ ι', if c = trCoord crd g ι' then f ι' else 0) =
      if h : ∃ ι', trCoord crd g ι' = c then f h.choose else 0 := by
  classical
  by_cases h : ∃ ι', trCoord crd g ι' = c
  · rw [dite_eq_left_of_eq_true (eq_true h), Finset.sum_eq_single h.choose]
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h.choose_spec.symm)]
    · intro ι' _ hne
      refine ite_eq_right_of_eq_false _ _ (eq_false fun e => hne ?_)
      exact trCoord_injective crd g (e.symm.trans h.choose_spec.symm)
    · intro hι; exact absurd (Finset.mem_univ _) hι
  · rw [dite_eq_right_of_eq_false (eq_false h)]
    exact Finset.sum_eq_zero fun ι' _ => ite_eq_right_of_eq_false _ _ (eq_false fun e => h ⟨ι', e.symm⟩)

/-- **A reader at a transition coordinate**: the tensor product of its matrices at its own transition,
zero at the others. -/
theorem readerKernel_trCoord {m : ℕ} (hm : 0 < m) (g h : G) (M : Fin m → Matrix (Fin k) (Fin k) ℂ)
    (c' : Fin (sd ^ m)) (ι : Fin m → Fin k) :
    readerKernel crd g M c' (trCoord crd h ι) =
      if h = g then ∑ ι', (if c' = trCoord crd g ι' then tensorIdx M ι' ι else 0) else 0 := by
  classical
  unfold readerKernel
  simp only [trCoord_symm]
  rw [sum_trCoord_ite]
  by_cases hc : ∃ ι', trCoord crd g ι' = c'
  · rw [dite_eq_left_of_eq_true (eq_true hc)]
    obtain ⟨ι', rfl⟩ := hc
    have hch := trCoord_injective crd g (⟨ι', rfl⟩ : ∃ ι'', trCoord crd g ι'' = trCoord crd g ι').choose_spec
    rw [hch]
    simp only [trCoord_symm, gradedL_crd, moveL]
    by_cases hh : h = g
    · subst hh
      simp [tensorIdx]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hh)]
      refine Finset.prod_eq_zero (Finset.mem_univ ⟨0, hm⟩) ?_
      simp [hh]
  · rw [dite_eq_right_of_eq_false (eq_false hc)]
    have ht : ∃ t, ¬ ∃ j, crd (g, j) = finFunctionFinEquiv.symm c' t := by
      by_contra hall
      exact hc (exists_trCoord_of_forall crd g c' fun t => not_not.mp fun h' => hall ⟨t, h'⟩)
    obtain ⟨t, hnt⟩ := ht
    have h0 : ∏ t, gradedL crd (moveL g g (M t)) (finFunctionFinEquiv.symm c' t) (crd (h, ι t)) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ t) ?_
      by_contra hne
      obtain ⟨g', i', g'', i'', hy, -, hF⟩ := gradedL_ne_zero crd hne
      obtain ⟨rfl, -⟩ := moveL_ne_zero hF
      exact hnt ⟨i', hy.symm⟩
    rw [h0]
    split_ifs <;> rfl

end Strands

variable {L : Type} {F : Alphabet L} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : L → Prop} {reader : ∀ W : Word L, Set (Mat F.dim W W)}
  (Φ : LabelledSuperFibre F J₀ line neutral evenSort reader) {n : ℕ} (σ : Fin n → L)
  {G : Type} [DecidableEq G] {k sd : ℕ} [NeZero sd] (crd : G × Fin k ↪ Fin sd) (s : Fin n → ℕ)
  (gr : ∀ x (l l' : J₀), Φ.Idx (.letter (σ x)) l l' → G)
  (B : ∀ x (l l' : J₀), Matrix (Fin (s x) → Fin k) (Φ.Idx (.letter (σ x)) l l') ℂ)

/-- **The graded frame of a letter, coordinate by coordinate**: the column of a fibre coordinate is the
column of `B` placed at its grade. -/
theorem grFrameIdx_eq_grIdx (x : Fin n) (l l' : J₀) (c : Fin (strandDim (d := sd) s x))
    (i : Φ.Idx (.letter (σ x)) l l') :
    grFrameIdx Φ σ crd s gr B x l l' c i = grIdx crd (m := s x) (gr x l l' i) (B x l l') c i := by
  classical
  rw [grIdx, sum_trCoord_ite]
  rfl

/-- The graded frame of a letter on its Kronecker columns at its labels is its frame on the fibre
coordinates. -/
theorem grFrame_mul_letterCol (x : Fin n) (l l' : J₀) :
    grFrame Φ σ crd s gr B x l l' * letterCol Φ σ x l l' = grFrameIdx Φ σ crd s gr B x l l' := by
  classical
  rw [grFrame, Matrix.mul_assoc]
  have h1 : (letterCol Φ σ x l l')ᴴ * letterCol Φ σ x l l' = 1 := by
    ext i i'
    rw [Matrix.mul_apply]
    simp only [Matrix.conjTranspose_apply]
    rw [letterCol_gram, Matrix.one_apply]
    by_cases h : i = i'
    · subst h; simp
    · have : ¬ (⟨(l, l'), i⟩ : TotW Φ (.letter (σ x))) = ⟨(l, l'), i'⟩ :=
        fun e => h (eq_of_heq (Sigma.mk.inj e).2)
      simp [h, this]
  rw [h1, Matrix.mul_one]

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
