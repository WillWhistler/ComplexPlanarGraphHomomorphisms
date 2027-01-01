module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.FibrePaths

/-!
# Frames of the labelled evaluation

Homogeneous matrix units are used, with the same frames on the two ends of a matched wire; all scalings, changes of
frame and scalar factors can be tabulated on bounded spaces, and a change to any prescribed basis uses the fixed
comparison and its inverse (Lemma 17.27).

Two families of blocks on different coordinates of the letters are related by **frames**: a matrix
`W x a b` from the coordinates of the letter `x` in the second family to those in the first, at
every pair of labels `(a, b)`; along a label path of a word the frames of its letters form the
frame of the word (`wordFrame`). If the blocks of every atom are intertwined by the frames of their
words at their label paths, so are the labelled evaluations of every expression
(`lvalB_frame`); for a closed expression the two evaluations agree at every exterior label
(`lvalB_frame_closed`). A ring map of the coefficients commutes with the labelled evaluation
(`lvalB_map`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.LabelProp

open SymPlGH.Evaluation.Odd.Record
open Matrix
open scoped Matrix Kronecker BigOperators

variable {n : ℕ} {Λ : Type} [Fintype Λ] [DecidableEq Λ] {A : Type} {inp out : A → List (Fin n)}
  {K : Type} [CommRing K]

/-! ## Ring maps -/

/-- **A ring map of the coefficients commutes with the labelled evaluation.** -/
theorem lvalB_map {K' : Type} [CommRing K'] (φ : K →+* K') {dim : Fin n → ℕ}
    (blk : ∀ a, Path Λ (inp a) → Path Λ (out a) → Matrix (WordIdx dim (out a)) (WordIdx dim (inp a)) K) :
    ∀ {u v : List (Fin n)} (e : PExpr A inp out u v),
      lvalB (fun a p q => (blk a p q).map φ) e = (lvalB blk e).map φ
  | _, _, .atom k => by
    ext x y
    show (if x.1 0 = y.1 0 ∧ x.1 (Fin.last _) = y.1 (Fin.last _) then (blk k y.1 x.1).map φ x.2 y.2 else 0) =
      φ (if x.1 0 = y.1 0 ∧ x.1 (Fin.last _) = y.1 (Fin.last _) then blk k y.1 x.1 x.2 y.2 else 0)
    split_ifs <;> simp
  | _, _, .id _ => by
    rw [lvalB, lvalB, Matrix.map_one φ (map_zero φ) (map_one φ)]
  | _, _, .comp f g => by
    show lvalB _ g * lvalB _ f = (lvalB blk g * lvalB blk f).map φ
    rw [lvalB_map φ blk f, lvalB_map φ blk g, Matrix.map_mul]
  | _, _, .tensor (u := u) (v := v) (u' := u') (v' := v') f g => by
    ext x y
    show lvalB _ f _ _ * lvalB _ g _ _ =
      φ (lvalB blk f (pathL v v' x.1, (appendEquiv dim v v' x.2).1) (pathL u u' y.1, (appendEquiv dim u u' y.2).1) *
        lvalB blk g (pathR v v' x.1, (appendEquiv dim v v' x.2).2) (pathR u u' y.1, (appendEquiv dim u u' y.2).2))
    rw [lvalB_map φ blk f, lvalB_map φ blk g, map_mul]
    rfl

/-! ## Frames along a label path -/

variable {dS dP : Fin n → ℕ} (W : ∀ x (_ _ : Λ), Matrix (Fin (dS x)) (Fin (dP x)) K)

/-- **The frame of a word along a label path**: the Kronecker product of the frames of its letters
at their labels. -/
def wordFrame : ∀ w : List (Fin n), Path Λ w → Matrix (WordIdx dS w) (WordIdx dP w) K
  | [], _ => 1
  | x :: w, p => fun j i => W x (p 0) (p (Fin.succ 0)) j.1 i.1 * wordFrame w (fun t => p t.succ) j.2 i.2

/-- The frame of a concatenated word is the product of the frames of the parts. -/
theorem wordFrame_append : ∀ (u u' : List (Fin n)) (p : Path Λ (u ++ u'))
    (j : WordIdx dS (u ++ u')) (i : WordIdx dP (u ++ u')),
    wordFrame W (u ++ u') p j i =
      wordFrame W u (pathL u u' p) (appendEquiv dS u u' j).1 (appendEquiv dP u u' i).1 *
        wordFrame W u' (pathR u u' p) (appendEquiv dS u u' j).2 (appendEquiv dP u u' i).2
  | [], u', p, j, i => by
    have hp : pathR [] u' p = p := funext fun t => congrArg p (Fin.ext (by simp))
    rw [hp]
    show _ = (1 : Matrix Unit Unit K) () () * _
    rw [Matrix.one_apply_eq, one_mul]
    rfl
  | x :: w, u', p, j, i => by
    obtain ⟨t, r⟩ := j
    obtain ⟨s, r'⟩ := i
    have hL : (fun t : Fin (w.length + 1) => pathL (x :: w) u' p t.succ) = pathL w u' (fun t => p t.succ) :=
      funext fun t => congrArg p (Fin.ext (by simp))
    have hR : pathR (x :: w) u' p = pathR w u' (fun t => p t.succ) :=
      funext fun t => congrArg p (Fin.ext (by simp; omega))
    have ih := wordFrame_append w u' (fun t => p t.succ) r r'
    show W x (p 0) (p (Fin.succ (0 : Fin ((w ++ u').length + 1)))) t s *
        wordFrame W (w ++ u') (fun t => p t.succ) r r' =
      (W x (pathL (x :: w) u' p 0) (pathL (x :: w) u' p (Fin.succ 0)) t s *
        wordFrame W w (fun t => pathL (x :: w) u' p t.succ) (appendEquiv dS w u' r).1
          (appendEquiv dP w u' r').1) *
        wordFrame W u' (pathR (x :: w) u' p) (appendEquiv dS w u' r).2 (appendEquiv dP w u' r').2
    rw [hL, hR, ih, mul_assoc]
    rfl

variable {blkS : ∀ a, Path Λ (inp a) → Path Λ (out a) → Matrix (WordIdx dS (out a)) (WordIdx dS (inp a)) K}
  {blkProgram : ∀ a, Path Λ (inp a) → Path Λ (out a) → Matrix (WordIdx dP (out a)) (WordIdx dP (inp a)) K}

/-- **The frames intertwine the labelled evaluations** of two families of blocks intertwined atom by
atom. -/
theorem lvalB_frame
    (hW : ∀ a p q, q 0 = p 0 → q (Fin.last _) = p (Fin.last _) → blkS a p q * wordFrame W (inp a) p = wordFrame W (out a) q * blkProgram a p q) :
    ∀ {u v : List (Fin n)} (e : PExpr A inp out u v) (p : Path Λ u) (q : Path Λ v)
      (j : WordIdx dS v) (i : WordIdx dP u),
      ∑ i', lvalB blkS e (q, j) (p, i') * wordFrame W u p i' i =
        ∑ j', wordFrame W v q j j' * lvalB blkProgram e (q, j') (p, i)
  | _, _, .atom k, p, q, j, i => by
    simp only [lvalB]
    split_ifs with h
    · have := congrFun (congrFun (hW k p q h.1 h.2) j) i
      simpa [Matrix.mul_apply] using this
    · simp
  | _, _, .id w, p, q, j, i => by
    simp only [lvalB, Matrix.one_apply, Prod.mk.injEq]
    by_cases hq : q = p
    · subst hq
      simp
    · simp [hq]
  | _, _, .comp (v := w) f g, p, q, j, i => by
    have hf := lvalB_frame hW f p
    have hg := lvalB_frame hW g
    show ∑ i', (lvalB blkS g * lvalB blkS f) (q, j) (p, i') * wordFrame W _ p i' i =
      ∑ j', wordFrame W _ q j j' * (lvalB blkProgram g * lvalB blkProgram f) (q, j') (p, i)
    simp only [Matrix.mul_apply, Fintype.sum_prod_type]
    calc ∑ i', (∑ r, ∑ m, lvalB blkS g (q, j) (r, m) * lvalB blkS f (r, m) (p, i')) * wordFrame W _ p i' i
        = ∑ r, ∑ m, lvalB blkS g (q, j) (r, m) * ∑ i', lvalB blkS f (r, m) (p, i') * wordFrame W _ p i' i := by
          simp only [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun i' _ => by ring
      _ = ∑ r, ∑ m, lvalB blkS g (q, j) (r, m) * ∑ m', wordFrame W w r m m' * lvalB blkProgram f (r, m') (p, i) := by
          simp only [hf]
      _ = ∑ r, ∑ m', (∑ m, lvalB blkS g (q, j) (r, m) * wordFrame W w r m m') * lvalB blkProgram f (r, m') (p, i) := by
          refine Finset.sum_congr rfl fun r _ => ?_
          simp only [Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun m' _ => Finset.sum_congr rfl fun m _ => by ring
      _ = ∑ r, ∑ m', (∑ j', wordFrame W _ q j j' * lvalB blkProgram g (q, j') (r, m')) * lvalB blkProgram f (r, m') (p, i) := by
          simp only [hg]
      _ = ∑ j', wordFrame W _ q j j' * ∑ r, ∑ m', lvalB blkProgram g (q, j') (r, m') * lvalB blkProgram f (r, m') (p, i) := by
          simp only [Finset.sum_mul, Finset.mul_sum]
          conv_rhs => rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun m' _ => Finset.sum_congr rfl fun j' _ => ?_
          ring
  | _, _, .tensor (u := u) (v := v) (u' := u') (v' := v') f g, p, q, j, i => by
    have hf := lvalB_frame hW f (pathL u u' p) (pathL v v' q)
    have hg := lvalB_frame hW g (pathR u u' p) (pathR v v' q)
    have hWu : ∀ i' : WordIdx dS (u ++ u'), wordFrame W (u ++ u') p i' i =
        wordFrame W u (pathL u u' p) (appendEquiv dS u u' i').1 (appendEquiv dP u u' i).1 *
          wordFrame W u' (pathR u u' p) (appendEquiv dS u u' i').2 (appendEquiv dP u u' i).2 :=
      fun i' => wordFrame_append W u u' p i' i
    have hWv : ∀ j' : WordIdx dP (v ++ v'), wordFrame W (v ++ v') q j j' =
        wordFrame W v (pathL v v' q) (appendEquiv dS v v' j).1 (appendEquiv dP v v' j').1 *
          wordFrame W v' (pathR v v' q) (appendEquiv dS v v' j).2 (appendEquiv dP v v' j').2 :=
      fun j' => wordFrame_append W v v' q j j'
    simp only [lvalB, hWu, hWv]
    rw [← (appendEquiv dS u u').symm.sum_comp, ← (appendEquiv dP v v').symm.sum_comp]
    simp only [Equiv.apply_symm_apply, Fintype.sum_prod_type]
    have e1 : ∀ (a : WordIdx dS u) (b : WordIdx dS u'),
        lvalB blkS f (pathL v v' q, (appendEquiv dS v v' j).1) (pathL u u' p, a) *
          lvalB blkS g (pathR v v' q, (appendEquiv dS v v' j).2) (pathR u u' p, b) *
          (wordFrame W u (pathL u u' p) a (appendEquiv dP u u' i).1 *
            wordFrame W u' (pathR u u' p) b (appendEquiv dP u u' i).2) =
        (lvalB blkS f (pathL v v' q, (appendEquiv dS v v' j).1) (pathL u u' p, a) *
          wordFrame W u (pathL u u' p) a (appendEquiv dP u u' i).1) *
        (lvalB blkS g (pathR v v' q, (appendEquiv dS v v' j).2) (pathR u u' p, b) *
          wordFrame W u' (pathR u u' p) b (appendEquiv dP u u' i).2) := fun a b => by ring
    have e2 : ∀ (a : WordIdx dP v) (b : WordIdx dP v'),
        wordFrame W v (pathL v v' q) (appendEquiv dS v v' j).1 a *
            wordFrame W v' (pathR v v' q) (appendEquiv dS v v' j).2 b *
          (lvalB blkProgram f (pathL v v' q, a) (pathL u u' p, (appendEquiv dP u u' i).1) *
            lvalB blkProgram g (pathR v v' q, b) (pathR u u' p, (appendEquiv dP u u' i).2)) =
        (wordFrame W v (pathL v v' q) (appendEquiv dS v v' j).1 a *
          lvalB blkProgram f (pathL v v' q, a) (pathL u u' p, (appendEquiv dP u u' i).1)) *
        (wordFrame W v' (pathR v v' q) (appendEquiv dS v v' j).2 b *
          lvalB blkProgram g (pathR v v' q, b) (pathR u u' p, (appendEquiv dP u u' i).2)) := fun a b => by ring
    simp only [e1, e2, ← Finset.sum_mul_sum, hf, hg]

/-- **For a closed expression the two labelled evaluations agree at every exterior label.** -/
theorem lvalB_frame_closed
    (hW : ∀ a p q, q 0 = p 0 → q (Fin.last _) = p (Fin.last _) → blkS a p q * wordFrame W (inp a) p = wordFrame W (out a) q * blkProgram a p q)
    (e : PExpr A inp out [] []) (x : Λ) :
    lvalB blkS e (atLabel x, ()) (atLabel x, ()) = lvalB blkProgram e (atLabel x, ()) (atLabel x, ()) := by
  have h := lvalB_frame W hW e (atLabel x) (atLabel x) () ()
  simp only [wordFrame, Fintype.sum_unique, Matrix.one_apply_eq, mul_one, one_mul] at h
  exact h

end SymPlGH.Evaluation.Ordinary.TypedRecord.LabelProp
