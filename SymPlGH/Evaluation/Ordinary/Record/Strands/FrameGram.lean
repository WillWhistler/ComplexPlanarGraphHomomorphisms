module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.FrameEnds
public import SymPlGH.Evaluation.Ordinary.Record.Strands.FrameBridge
public import SymPlGH.Evaluation.Ordinary.Record.Strands.GradedFrames
public import SymPlGH.Evaluation.Ordinary.Record.Strands.KronRange
public import SymPlGH.Evaluation.Ordinary.Record.Strands.FibreFrames

/-!
# The Gram matrices of the frames of label paths with a common left label

See Lemma 17.19.

If the frames of a letter at two pairs of labels with a common left label are orthogonal unless the right labels
agree, and at one pair are isometries onto the coordinates at that pair (`LetterGram`), then the frames of two
label paths of a word with a common left label are orthogonal unless the paths agree, and the frame of one path
is an isometry onto the coordinate tuples fitting it (`wordFrame_gram`). Hence the output frames are orthonormal on
every block keeping the end labels (`horth_of_gram`), the condition `horth` of `AtomFrames.ofAdjointEnds`.

The graded frames have this property (`grFrame_letterGram`) when a grade at a left label determines the right label
(the label action read on grades) and the matrix-unit coordinates of the coordinates of one grade are orthonormal.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace LabelProp

open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Odd.Record
open Matrix
open scoped Matrix BigOperators

variable {L : Type} {F : Alphabet L} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : L → Prop} {reader : ∀ W : Word L, Set (Mat F.dim W W)}
  (Φ : LabelledSuperFibre F J₀ line neutral evenSort reader) {n : ℕ} (σ : Fin n → L)
  {dS : Fin n → ℕ} (W : ∀ x (_ _ : J₀), Matrix (Fin (dS x)) (Fin (pdim Φ σ x)) ℂ)

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

open Classical in
/-- The diagonal projection onto the coordinates of a letter at a pair of labels. -/
def letterDiag (x : Fin n) (l l' : J₀) : Matrix (Fin (pdim Φ σ x)) (Fin (pdim Φ σ x)) ℂ :=
  Matrix.diagonal fun t => if coordLabels Φ σ x t = (l, l') then 1 else 0

/-- **The Gram condition of the frames of the letters**: at a common left label the frames of two right labels are
orthogonal unless the right labels agree, and the frame at one pair is an isometry onto its coordinates. -/
def LetterGram : Prop :=
  ∀ x (l l₁ l₂ : J₀), (W x l l₁)ᴴ * W x l l₂ = if l₁ = l₂ then letterDiag Φ σ x l l₁ else 0

variable {Φ σ W}

/-- Paths on `x :: w` are equal iff their first labels and tails are equal. -/
theorem path_eq_iff {w : List (Fin n)} {x : Fin n} (q q' : Path J₀ (x :: w)) :
    q = q' ↔ q 0 = q' 0 ∧ (fun t : Fin (w.length + 1) => q t.succ) = fun t => q' t.succ := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl⟩
  · rintro ⟨h0, h1⟩
    funext t
    refine Fin.cases h0 (fun t => ?_) t
    exact congrFun h1 t

/-- **The frames of two label paths with a common left label are orthogonal unless the paths agree**, and the
frame of one path is an isometry onto the coordinate tuples fitting it. -/
theorem wordFrame_gram (hW : LetterGram Φ σ W) :
    ∀ (w : List (Fin n)) (q q' : Path J₀ w), q 0 = q' 0 →
      (wordFrame W w q)ᴴ * wordFrame W w q' = if q = q' then fitDiag Φ σ w q else 0
  | [], q, q', h => by
    classical
    have hq : q = q' := funext fun t => by
      have ht : t = 0 := Fin.ext (Nat.lt_one_iff.mp t.isLt)
      rw [ht]; exact h
    subst hq
    rw [ite_eq_left_of_eq_true _ _ (eq_true rfl)]
    ext i j
    simp [wordFrame, fitDiag, LabelsFit]
  | x :: w, q, q', h => by
    classical
    have key : ∀ i k i' k', ((wordFrame W (x :: w) q)ᴴ * wordFrame W (x :: w) q') (i, i') (k, k') =
        ((W x (q 0) (q (Fin.succ 0)))ᴴ * W x (q' 0) (q' (Fin.succ 0))) i k *
          ((wordFrame W w fun t => q t.succ)ᴴ * wordFrame W w fun t => q' t.succ) i' k' := by
      intro i k i' k'
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul_sum]
      rw [← Finset.univ_product_univ, Finset.sum_product]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ => ?_
      show star (W x _ _ j i * wordFrame W w _ j' i') * (W x _ _ j k * wordFrame W w _ j' k') = _
      rw [star_mul']
      ring
    have hIH := wordFrame_gram hW w (fun t => q t.succ) (fun t => q' t.succ)
    ext ⟨i, i'⟩ ⟨k, k'⟩
    rw [key, ← h, hW x (q 0) (q (Fin.succ 0)) (q' (Fin.succ 0))]
    by_cases h1 : q (Fin.succ 0) = q' (Fin.succ 0)
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h1), hIH h1]
      by_cases ht : (fun t : Fin (w.length + 1) => q t.succ) = fun t => q' t.succ
      · have hqq : q = q' := (path_eq_iff q q').2 ⟨h, ht⟩
        subst hqq
        simp only [ite_true]
        simp only [letterDiag, fitDiag, Matrix.diagonal_apply, LabelsFit, Prod.mk.injEq]
        by_cases hik : i = k
        · subst hik
          by_cases hik' : i' = k'
          · subst hik'
            by_cases hc : coordLabels Φ σ x i = (q 0, q 1) <;>
              by_cases hf : LabelsFit Φ σ w (fun t => q t.succ) i' <;> simp_all
          · simp [hik']
        · simp [hik]
      · have hqq : q ≠ q' := fun e => ht (((path_eq_iff q q').1 e).2)
        rw [ite_eq_right_of_eq_false _ _ (eq_false ht), ite_eq_right_of_eq_false _ _ (eq_false hqq)]
        simp
    · have hqq : q ≠ q' := fun e => h1 (by rw [e])
      rw [ite_eq_right_of_eq_false _ _ (eq_false h1), ite_eq_right_of_eq_false _ _ (eq_false hqq)]
      simp

/-- **The output frames are orthonormal on every block whose rows fit its output path**, for output paths with a
common left label. -/
theorem horth_of_gram (hW : LetterGram Φ σ W) {w : List (Fin n)} {ι₃ : Type} [Fintype ι₃]
    (B : Path J₀ w → Matrix (WordIdx (pdim Φ σ) w) ι₃ ℂ)
    (hB : ∀ q, fitDiag Φ σ w q * B q = B q) (q q' : Path J₀ w) (h : q 0 = q' 0) :
    (wordFrame W w q)ᴴ * wordFrame W w q' * B q' = if q = q' then B q else 0 := by
  rw [wordFrame_gram hW w q q' h]
  by_cases hq : q = q'
  · subst hq; rw [ite_eq_left_of_eq_true _ _ (eq_true rfl), ite_eq_left_of_eq_true _ _ (eq_true rfl), hB]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hq), ite_eq_right_of_eq_false _ _ (eq_false hq), Matrix.zero_mul]

/-- The fitting diagonal is idempotent. -/
theorem fitDiag_mul_fitDiag (w : List (Fin n)) (q : Path J₀ w) :
    fitDiag Φ σ w q * fitDiag Φ σ w q = fitDiag Φ σ w q := by
  classical
  simp only [fitDiag, Matrix.diagonal_mul_diagonal]
  congr 1
  funext t
  split_ifs <;> simp

variable {A : Type} {inp out : A → List (Fin n)}

/-- The fibre blocks fit their output paths. -/
theorem fitDiag_mul_fibreBlkΨ
    (Ψ : ∀ k (a c : J₀), Matrix (Φ.Idx (ofList σ (out k)) a c) (Φ.Idx (ofList σ (inp k)) a c) ℂ) (k : A)
    (p : Path J₀ (inp k)) (q : Path J₀ (out k)) :
    fitDiag Φ σ (out k) q * fibreBlkΨ Φ σ Ψ k p q = fibreBlkΨ Φ σ Ψ k p q := by
  rw [fibreBlkΨ_eq_fitDiag, ← Matrix.mul_assoc, ← Matrix.mul_assoc, fitDiag_mul_fitDiag]

end LabelProp

namespace Ribbon

open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Odd.Record Strand LabelProp
open Matrix
open scoped Matrix BigOperators

variable {L : Type} {F : Alphabet L} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : L → Prop} {reader : ∀ W : Word L, Set (Mat F.dim W W)}
  (Φ : LabelledSuperFibre F J₀ line neutral evenSort reader) {n : ℕ} (σ : Fin n → L)
  {G : Type} [DecidableEq G] {k sd : ℕ} [NeZero sd] (crd : G × Fin k ↪ Fin sd) (s : Fin n → ℕ)
  (gr : ∀ x (l l' : J₀), Φ.Idx (.letter (σ x)) l l' → G)
  (B : ∀ x (l l' : J₀), Matrix (Fin (s x) → Fin k) (Φ.Idx (.letter (σ x)) l l') ℂ)

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

/-- Translated coordinates agree iff the group elements and the tuples agree. -/
theorem trCoord_eq_iff {m : ℕ} (hm : 0 < m) {g g' : G} {ι ι' : Fin m → Fin k} :
    trCoord crd g ι = trCoord crd g' ι' ↔ g = g' ∧ ι = ι' := by
  constructor
  · intro e
    have e' := congrArg finFunctionFinEquiv.symm e
    simp only [trCoord, Equiv.symm_apply_apply] at e'
    have h0 := Prod.mk.inj (crd.injective (congrFun e' ⟨0, hm⟩))
    refine ⟨h0.1, funext fun t => (Prod.mk.inj (crd.injective (congrFun e' t))).2⟩
  · rintro ⟨rfl, rfl⟩; rfl

/-- The graded frame index of a translated coordinate. -/
theorem grFrameIdx_trCoord_eq (x : Fin n) (hs : 0 < s x) (l l' : J₀) (g : G) (ι : Fin (s x) → Fin k)
    (j : Φ.Idx (.letter (σ x)) l l') :
    grFrameIdx Φ σ crd s gr B x l l' (trCoord crd g ι) j = if gr x l l' j = g then B x l l' ι j else 0 := by
  classical
  by_cases hg : gr x l l' j = g
  · subst hg
    rw [ite_eq_left_of_eq_true _ _ (eq_true rfl), grFrameIdx_trCoord]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hg)]
    unfold grFrameIdx
    rw [dite_eq_right_iff]
    intro he
    exact absurd ((trCoord_eq_iff crd hs).1 he.choose_spec).1 hg

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
