module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.KronRange
public import SymPlGH.Evaluation.Ordinary.Record.Strands.FibreBlocks
public import SymPlGH.Evaluation.Ordinary.Record.Strands.GradedFrames

/-!
# The frame relation of an atom read on the fibre of its words

See Lemma 17.27.

The frame relation of an atom (the hypothesis (E) of `frame_rel_fibreLaw`) is stated on Kronecker
coordinates. Composed with the Kronecker embedding of the fibre of its input word at the outer labels
of a path `p`, the frame of the input along `p` becomes a map from the fibre of the word
(`wordFrame W w p * kronAt …`). When the columns of the frames of the letters sit at their labels
(`ColumnsAtLabels`), the frame relation along `p` follows from the identity of these maps with the
configured fibre block, cut to the component of the path `p` (`frame_kernel_of_fibre`): the kernel
applied to the frame of `p` is the sum, over the output paths related to `p` by the law, of the frames
of those paths applied to the block. This is the form in which the local arrays of the text are
stated, on the fibres of the words of a coupon.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.LabelProp

open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Ordinary.TypedRecord
open SymPlGH.Evaluation.Odd.Record
open Matrix

variable {L : Type} {F : Alphabet L} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : L → Prop} {reader : ∀ W : Word L, Set (Mat F.dim W W)}
  (Φ : LabelledSuperFibre F J₀ line neutral evenSort reader) {n : ℕ} (σ : Fin n → L)
  {dS : Fin n → ℕ} (W : ∀ x (_ _ : J₀), Matrix (Fin (dS x)) (Fin (pdim Φ σ x)) ℂ)

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

/-- **The columns of the frames sit at their labels.** -/
def ColumnsAtLabels : Prop := ∀ x (l l' : J₀) c t, W x l l' c t ≠ 0 → coordLabels Φ σ x t = (l, l')

open Classical in
/-- The diagonal projection onto the coordinate tuples fitting a label path. -/
def fitDiag (w : List (Fin n)) (p : Path J₀ w) : Matrix (WordIdx (pdim Φ σ) w) (WordIdx (pdim Φ σ) w) ℂ :=
  Matrix.diagonal fun s => if LabelsFit Φ σ w p s then 1 else 0

variable {Φ σ W}

/-- **A nonzero entry of the frame of a word along a path is at a tuple fitting the path.** -/
theorem fit_of_wordFrame_ne (hW : ColumnsAtLabels Φ σ W) :
    ∀ (w : List (Fin n)) (p : Path J₀ w) (j : WordIdx dS w) (i : WordIdx (pdim Φ σ) w),
      wordFrame W w p j i ≠ 0 → LabelsFit Φ σ w p i
  | [], _, _, _, _ => trivial
  | x :: w, p, j, i, h => by
    change W x (p 0) (p (Fin.succ 0)) j.1 i.1 * wordFrame W w (fun t => p t.succ) j.2 i.2 ≠ 0 at h
    exact ⟨hW x _ _ _ _ (left_ne_zero_of_mul h), fit_of_wordFrame_ne hW w _ _ _ (right_ne_zero_of_mul h)⟩

/-- The word frame times the fitting diagonal. -/
theorem wordFrame_mul_fitDiag (hW : ColumnsAtLabels Φ σ W) (w : List (Fin n)) (p : Path J₀ w) :
    wordFrame W w p * fitDiag Φ σ w p = wordFrame W w p := by
  classical
  ext j i
  rw [fitDiag, Matrix.mul_diagonal]
  by_cases h : LabelsFit Φ σ w p i
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h), mul_one]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h), mul_zero]
    by_contra hne
    exact h (fit_of_wordFrame_ne hW w p j i (Ne.symm hne))

/-- **The frame of a word along a path factors through the fibre of the word** at the outer labels of
the path. -/
theorem wordFrame_kronAt (hW : ColumnsAtLabels Φ σ W) (w : List (Fin n)) (p : Path J₀ w) :
    wordFrame W w p * kronAt Φ σ w (p 0) (p (Fin.last _)) * (kronAt Φ σ w (p 0) (p (Fin.last _)))ᴴ =
      wordFrame W w p := by
  classical
  rw [Matrix.mul_assoc, kronAt_mul_conjTranspose]
  ext j i
  rw [Matrix.mul_diagonal]
  by_cases h : ∃ p' : Path J₀ w, p' 0 = p 0 ∧ p' (Fin.last _) = p (Fin.last _) ∧ LabelsFit Φ σ w p' i
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h), mul_one]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h), mul_zero]
    by_contra hne
    exact h ⟨p, rfl, rfl, fit_of_wordFrame_ne hW w p j i (Ne.symm hne)⟩

/-- The fitting tuples of a path lie in the range of the embedding at its outer labels. -/
theorem fitDiag_kronAt (w : List (Fin n)) (p : Path J₀ w) :
    fitDiag Φ σ w p * (kronAt Φ σ w (p 0) (p (Fin.last _)) * (kronAt Φ σ w (p 0) (p (Fin.last _)))ᴴ) *
      fitDiag Φ σ w p = fitDiag Φ σ w p := by
  classical
  rw [kronAt_mul_conjTranspose, fitDiag, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1
  funext s
  by_cases h : LabelsFit Φ σ w p s
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h),
      ite_eq_left_of_eq_true _ _ (eq_true (⟨p, rfl, rfl, h⟩ : ∃ p' : Path J₀ w, p' 0 = p 0 ∧
        p' (Fin.last _) = p (Fin.last _) ∧ LabelsFit Φ σ w p' s))]
    simp
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h)]
    simp

variable {A : Type} {inp out : A → List (Fin n)}
  (Ψ : ∀ k (a c : J₀), Matrix (Φ.Idx (ofList σ (out k)) a c) (Φ.Idx (ofList σ (inp k)) a c) ℂ)

/-- The fibre block of an atom is read through the fitting diagonals and the Kronecker embeddings. -/
theorem fibreBlkΨ_eq_fitDiag (k : A) (p : Path J₀ (inp k)) (q : Path J₀ (out k)) :
    fibreBlkΨ Φ σ Ψ k p q = fitDiag Φ σ (out k) q *
      (kronAt Φ σ (out k) (p 0) (p (Fin.last _)) * Ψ k (p 0) (p (Fin.last _)) *
        (kronAt Φ σ (inp k) (p 0) (p (Fin.last _)))ᴴ) * fitDiag Φ σ (inp k) p := by
  classical
  ext j i
  rw [fitDiag, fitDiag, Matrix.mul_diagonal, Matrix.diagonal_mul]
  unfold fibreBlkΨ
  by_cases hq : LabelsFit Φ σ (out k) q j
  · by_cases hp : LabelsFit Φ σ (inp k) p i
    · simp [hq, hp]
    · simp [hp]
  · simp [hq]

/-- **The frame relation of an atom along a path from the fibre of its words** (Lemma 17.19): if the
kernel applied to the frame of the input along `p`, read on the fibre of the input word at the outer
labels of `p`, is the sum over the output paths related to `p` by the law of the frames of those paths
applied to the block, cut to the component of `p`, then the frame relation (E) holds along `p`. -/
theorem frame_kernel_of_fibre (hW : ColumnsAtLabels Φ σ W)
    (law : ∀ k, Path J₀ (inp k) → Option (Path J₀ (out k))) (k : A)
    (K : Matrix (WordIdx dS (out k)) (WordIdx dS (inp k)) ℂ) (p : Path J₀ (inp k))
    (h : K * (wordFrame W (inp k) p * kronAt Φ σ (inp k) (p 0) (p (Fin.last _))) =
      ∑ q, if law k p = some q then
        wordFrame W (out k) q * kronAt Φ σ (out k) (p 0) (p (Fin.last _)) * Ψ k (p 0) (p (Fin.last _)) *
          ((kronAt Φ σ (inp k) (p 0) (p (Fin.last _)))ᴴ * fitDiag Φ σ (inp k) p *
            kronAt Φ σ (inp k) (p 0) (p (Fin.last _)))
      else 0) :
    K * wordFrame W (inp k) p = ∑ q, wordFrame W (out k) q * configuredBlkΨ Φ σ law Ψ k p q := by
  classical
  set kI := kronAt Φ σ (inp k) (p 0) (p (Fin.last _))
  set D := fitDiag Φ σ (inp k) p
  have hR : K * (wordFrame W (inp k) p * kI) * (kIᴴ * D) = (∑ q, if law k p = some q then
        wordFrame W (out k) q * kronAt Φ σ (out k) (p 0) (p (Fin.last _)) * Ψ k (p 0) (p (Fin.last _)) *
          (kIᴴ * D * kI) else 0) * (kIᴴ * D) := by rw [h]
  have hL : K * (wordFrame W (inp k) p * kI) * (kIᴴ * D) = K * wordFrame W (inp k) p := by
    rw [show K * (wordFrame W (inp k) p * kI) * (kIᴴ * D) = K * (wordFrame W (inp k) p * kI * kIᴴ) * D by
      simp only [Matrix.mul_assoc], wordFrame_kronAt hW, Matrix.mul_assoc, wordFrame_mul_fitDiag hW]
  rw [hL, Matrix.sum_mul] at hR
  rw [hR]
  refine Finset.sum_congr rfl fun q _ => ?_
  unfold configuredBlkΨ
  by_cases hl : law k p = some q
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hl), ite_eq_left_of_eq_true _ _ (eq_true hl),
      fibreBlkΨ_eq_fitDiag]
    set kO := kronAt Φ σ (out k) (p 0) (p (Fin.last _))
    set X := Ψ k (p 0) (p (Fin.last _))
    calc wordFrame W (out k) q * kO * X * (kIᴴ * D * kI) * (kIᴴ * D)
        = wordFrame W (out k) q * kO * X * kIᴴ * (D * (kI * kIᴴ) * D) := by simp only [Matrix.mul_assoc]
      _ = wordFrame W (out k) q * kO * X * kIᴴ * D := by rw [fitDiag_kronAt]
      _ = (wordFrame W (out k) q * fitDiag Φ σ (out k) q) * (kO * X * kIᴴ) * D := by
          rw [wordFrame_mul_fitDiag hW]; simp only [Matrix.mul_assoc]
      _ = wordFrame W (out k) q * (fitDiag Φ σ (out k) q * (kO * X * kIᴴ) * D) := by
          simp only [Matrix.mul_assoc]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hl), ite_eq_right_of_eq_false _ _ (eq_false hl),
      Matrix.zero_mul, Matrix.mul_zero]

end SymPlGH.Evaluation.Ordinary.TypedRecord.LabelProp

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon

open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary LabelProp

/-- **The columns of the graded frames sit at their labels.** -/
theorem grFrame_columnsAtLabels {L : Type} {F : Alphabet L} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
    {line neutral evenSort : L → Prop} {reader : ∀ W : Word L, Set (Mat F.dim W W)}
    (Φ : LabelledSuperFibre F J₀ line neutral evenSort reader) {n : ℕ} (σ : Fin n → L)
    {G : Type} [DecidableEq G] {k sd : ℕ} [NeZero sd] (crd : G × Fin k ↪ Fin sd) (s : Fin n → ℕ)
    (gr : ∀ x (l l' : J₀), Φ.Idx (.letter (σ x)) l l' → G)
    (B : ∀ x (l l' : J₀), Matrix (Fin (s x) → Fin k) (Φ.Idx (.letter (σ x)) l l') ℂ) :
    ColumnsAtLabels Φ σ (grFrame Φ σ crd s gr B) :=
  fun _ _ _ _ _ h => grFrame_labels Φ σ crd s gr B h

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon
