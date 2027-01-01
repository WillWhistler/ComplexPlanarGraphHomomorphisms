module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.CompareExprs

@[expose] public section

attribute [local simp] Function.swap

/-!
# Values of plane expressions over atoms given by kernels on strand lists

See Section 17. The value of a plane expression over atoms is
read on the strand coordinates of its words (`toListS`). When the matrix of every atom is a kernel on strand lists
(no strand program needed), the value of the expression is the **list kernel** of the expression (`PExpr.kval`):
a composite sums over the strand lists of the middle word, a tensor product splits the lists at the strand length of
the left factor (`PExpr.value_eq_kval`). Every matrix on strand coordinates is a list kernel (`listKer`), so every
value is a list kernel (`PExpr.value_eq_kval_listKer`). Transport along equalities of words, embeddings into larger
sets of atoms and copies keep the list kernel; a reflected copy has the conjugate transposed list kernel
(`kval_reflectR`), and the value of a flipped expression is the conjugate transpose (`value_flipR`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Evaluation.Odd.Record Strand LabelProp
open Matrix
open scoped Matrix Kronecker BigOperators

section ListKernels

variable {n : ℕ} {A : Type} {inp out : A → List (Fin n)} {K : Type} [CommRing K] {d : ℕ} [NeZero d] (s : Fin n → ℕ)

/-- The first part of the strand list of a concatenated index. -/
theorem toListS_append_take (u u' : List (Fin n)) (i : WordIdx (strandDim (d := d) s) (u ++ u')) :
    (toListS s (u ++ u') i).take (strandLen s u) = toListS s u (appendEquiv (strandDim (d := d) s) u u' i).1 := by
  rw [toListS_append]
  exact List.take_left' (length_toListS s u _)

/-- The second part of the strand list of a concatenated index. -/
theorem toListS_append_drop (u u' : List (Fin n)) (i : WordIdx (strandDim (d := d) s) (u ++ u')) :
    (toListS s (u ++ u') i).drop (strandLen s u) = toListS s u' (appendEquiv (strandDim (d := d) s) u u' i).2 := by
  rw [toListS_append]
  exact List.drop_left' (length_toListS s u _)

/-- **Every list of the strand length of a word is the strand list of a coordinate.** -/
theorem exists_toListS : ∀ (w : List (Fin n)) (l : List (Fin d)), l.length = strandLen s w →
    ∃ i : WordIdx (strandDim (d := d) s) w, toListS s w i = l
  | [], l, hl => ⟨(), (List.eq_nil_of_length_eq_zero hl).symm⟩
  | a :: w, l, hl => by
    rw [strandLen_cons] at hl
    obtain ⟨i₂, h₂⟩ := exists_toListS w (l.drop (s a)) (by rw [List.length_drop]; omega)
    refine ⟨(finFunctionFinEquiv (fun j : Fin (s a) => l[j.val]'(by omega)), i₂), ?_⟩
    show digits s a _ ++ toListS s w i₂ = l
    rw [h₂, digits, Equiv.symm_apply_apply]
    conv_rhs => rw [← List.take_append_drop (s a) l]
    congr 1
    apply List.ext_getElem
    · simp only [List.length_ofFn, List.length_take]
      omega
    · intro m h1 h2
      simp

/-- **The list kernel of a matrix on strand coordinates**: its entry at the coordinates with the given strand lists,
and `0` at lists that are not strand lists of coordinates. -/
def listKer {u v : List (Fin n)}
    (M : Matrix (WordIdx (strandDim (d := d) s) v) (WordIdx (strandDim (d := d) s) u) K) (ys xs : List (Fin d)) : K :=
  ∑ y, ∑ x, if toListS s v y = ys ∧ toListS s u x = xs then M y x else 0

/-- The list kernel of a matrix read on strand lists recovers the matrix entries. -/
theorem listKer_toListS {u v : List (Fin n)}
    (M : Matrix (WordIdx (strandDim (d := d) s) v) (WordIdx (strandDim (d := d) s) u) K)
    (y : WordIdx (strandDim (d := d) s) v) (x : WordIdx (strandDim (d := d) s) u) :
    listKer s M (toListS s v y) (toListS s u x) = M y x := by
  unfold listKer
  rw [Finset.sum_eq_single y, Finset.sum_eq_single x]
  · simp
  · intro x' _ hx'
    exact ite_eq_right_of_eq_false _ _ (eq_false fun h => hx' (toListS_injective s u h.2))
  · intro h
    exact absurd (Finset.mem_univ x) h
  · intro y' _ hy'
    exact Finset.sum_eq_zero fun x' _ =>
      ite_eq_right_of_eq_false _ _ (eq_false fun h => hy' (toListS_injective s v h.1))
  · intro h
    exact absurd (Finset.mem_univ y) h

variable {s}

end ListKernels

end SymPlGH.Evaluation.Ordinary.TypedRecord
