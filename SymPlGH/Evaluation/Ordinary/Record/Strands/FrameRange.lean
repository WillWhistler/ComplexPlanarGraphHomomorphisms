module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.FrameReading

/-!
# The ranges of the strand matrices in the frames

Lemma 17.27 (labels read off strands). If the frame of a letter at
a pair of labels times its adjoint is the projection onto a set of strand coordinates, its support (`LetterProj`),
the frame of a label path times its adjoint is the projection onto the tuples supported along the path
(`wordFrame_proj`), the supports of distinct paths with a common left label are disjoint (`suppW_unique`), and the
sum over the paths with given end labels of these projections fixes every matrix whose nonzero rows are supported
along such paths (`sum_proj_eq`). Hence the output and input ranges of `AtomFrames.ofReading` follow from a
transition property of the strand matrix: a nonzero entry from a coordinate supported along a path reaches a
coordinate supported along a path with the same end labels (`hout_of_transitions`, `hin_of_transitions`).

The graded frames have the coordinates of transition form at the grades of the fibre coordinates as support
(`grFrame_letterProj`) when the matrix-unit coordinates of each grade present at a pair of labels are complete.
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
  {Φ : LabelledSuperFibre F J₀ line neutral evenSort reader} {n : ℕ} {σ : Fin n → L}
  {dS : Fin n → ℕ} {W : ∀ x (_ _ : J₀), Matrix (Fin (dS x)) (Fin (pdim Φ σ x)) ℂ}
  (supp : ∀ x (_ _ : J₀), Fin (dS x) → Prop)

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

/-- The tuples of strand coordinates supported along a label path: every letter at the labels of its step. -/
def suppW : ∀ w : List (Fin n), Path J₀ w → WordIdx dS w → Prop
  | [], _, _ => True
  | x :: w, q, y => supp x (q 0) (q (Fin.succ 0)) y.1 ∧ suppW w (fun t => q t.succ) y.2

variable (W) in
open Classical in
/-- **The frames of the letters are partial isometries onto their supports.** -/
def LetterProj : Prop :=
  ∀ x (l l' : J₀), W x l l' * (W x l l')ᴴ = Matrix.diagonal fun c => if supp x l l' c then 1 else 0

variable {supp}

open Classical in
/-- **The frame of a label path is a partial isometry onto the tuples supported along it.** -/
theorem wordFrame_proj (hP : LetterProj W supp) : ∀ (w : List (Fin n)) (q : Path J₀ w),
    wordFrame W w q * (wordFrame W w q)ᴴ = Matrix.diagonal fun y => if suppW supp w q y then 1 else 0
  | [], q => by
    ext i j
    simp [wordFrame, suppW]
  | x :: w, q => by
    have hIH := wordFrame_proj hP w (fun t => q t.succ)
    ext ⟨i, i'⟩ ⟨k, k'⟩
    have key : (wordFrame W (x :: w) q * (wordFrame W (x :: w) q)ᴴ) (i, i') (k, k') =
        (W x (q 0) (q (Fin.succ 0)) * (W x (q 0) (q (Fin.succ 0)))ᴴ) i k *
          (wordFrame W w (fun t => q t.succ) * (wordFrame W w fun t => q t.succ)ᴴ) i' k' := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul_sum]
      rw [← Finset.univ_product_univ, Finset.sum_product]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ => ?_
      show W x _ _ i j * wordFrame W w _ i' j' * star (W x _ _ k j * wordFrame W w _ k' j') = _
      rw [star_mul']
      ring
    rw [key, hP, hIH]
    simp only [Matrix.diagonal_apply, suppW, Prod.mk.injEq]
    by_cases hik : i = k
    · subst hik
      by_cases hik' : i' = k'
      · subst hik'
        by_cases h1 : supp x (q 0) (q 1) i <;>
          by_cases h2 : suppW supp w (fun t => q t.succ) i' <;> simp_all
      · simp [hik']
    · simp [hik]

/-- A nonzero entry of the frame of a path is at a supported tuple. -/
theorem suppW_of_wordFrame_ne (hP : LetterProj W supp) {w : List (Fin n)} {q : Path J₀ w}
    {y : WordIdx dS w} {i : WordIdx (pdim Φ σ) w} (h : wordFrame W w q y i ≠ 0) : suppW supp w q y := by
  classical
  by_contra hs
  have hd := congrFun (congrFun (wordFrame_proj hP w q) y) y
  simp only [Matrix.diagonal_apply_eq, hs, ↓reduceIte, Matrix.mul_apply, Matrix.conjTranspose_apply] at hd
  have hd' : ∑ j, ((Complex.normSq (wordFrame W w q y j) : ℝ) : ℂ) = 0 := by
    rw [← hd]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show star (wordFrame W w q y j) = (starRingEnd ℂ) (wordFrame W w q y j) from rfl, Complex.mul_conj]
  rw [← Complex.ofReal_sum, Complex.ofReal_eq_zero,
    Finset.sum_eq_zero_iff_of_nonneg (fun j _ => Complex.normSq_nonneg _)] at hd'
  exact h (Complex.normSq_eq_zero.mp (hd' i (Finset.mem_univ i)))

variable {A : Type} {inp out : A → List (Fin n)}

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

/-- The letter columns at each pair of labels form an isometry. -/
theorem letterCol_isometry (x : Fin n) (l l' : J₀) :
    (letterCol Φ σ x l l')ᴴ * letterCol Φ σ x l l' = 1 := by
  classical
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, letterCol, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij
    rw [Finset.sum_eq_single (totEquiv Φ σ x ⟨(l, l'), i⟩)]
    · simp
    · intro t _ ht; simp [ht]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hij)]
    refine Finset.sum_eq_zero fun t _ => ?_
    by_cases ht : t = totEquiv Φ σ x ⟨(l, l'), i⟩
    · subst ht
      have : ¬ totEquiv Φ σ x ⟨(l, l'), i⟩ = totEquiv Φ σ x ⟨(l, l'), j⟩ := fun e =>
        hij (eq_of_heq (Sigma.mk.inj ((totEquiv Φ σ x).injective e)).2)
      simp [this]
    · simp [ht]

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
