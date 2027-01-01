module

public import SymPlGH.Evaluation.Ordinary.Record.Bridge
public import SymPlGH.Evaluation.Ordinary.Record.Strands.LabelPropagation

/-!
# Label paths in the Kronecker coordinates of the labelled fibre

See Lemmas 17.27 and 17.16.

A coordinate of a letter in the Kronecker coordinates of the labelled fibre (`pdim`) is a fibre
coordinate at a pair of labels (`coordLabels`). A label path of a word fits a coordinate tuple when
every letter sits at the consecutive labels of the path (`LabelsFit`). The Kronecker embedding of
the fibre of a word at the outer labels `a, c` is supported on coordinate tuples fitting a path from
`a` to `c` (`exists_fit_of_kronAt_ne`), and the path is determined by its left label and the tuple
(`fit_unique`). At fixed outer labels the embedding is an isometry (`kronAt_gram`).

`lvalB`: the labelled evaluation of `LabelPropagation` for any family of blocks, and the value of a
plane expression over generated atoms in word coordinates (`physOfP`, `physMapP`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.LabelProp

open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Ordinary.TypedRecord
open Matrix
open scoped Matrix Kronecker BigOperators

/-! ## The labelled evaluation for any family of blocks -/

section Blocks

variable {n : ℕ} {Λ : Type} [Fintype Λ] [DecidableEq Λ] {A : Type} {inp out : A → List (Fin n)}
  {dim : Fin n → ℕ} {K : Type} [CommRing K]

/-- **The labelled evaluation of a family of blocks**: coordinates are a label path and coordinates of
the word; a tensor product shares its middle label, and an atom keeps its outer regions. -/
def lvalB (blk : ∀ a, Path Λ (inp a) → Path Λ (out a) → Matrix (WordIdx dim (out a)) (WordIdx dim (inp a)) K) :
    ∀ {u v : List (Fin n)}, PExpr A inp out u v → Matrix (Path Λ v × WordIdx dim v) (Path Λ u × WordIdx dim u) K
  | _, _, .atom k => fun a b =>
      if a.1 0 = b.1 0 ∧ a.1 (Fin.last _) = b.1 (Fin.last _) then blk k b.1 a.1 a.2 b.2 else 0
  | _, _, .id _ => 1
  | _, _, .comp f g => lvalB blk g * lvalB blk f
  | _, _, .tensor (u := u) (v := v) (u' := u') (v' := v') f g => fun a b =>
      lvalB blk f (pathL v v' a.1, (appendEquiv dim v v' a.2).1) (pathL u u' b.1, (appendEquiv dim u u' b.2).1) *
        lvalB blk g (pathR v v' a.1, (appendEquiv dim v v' a.2).2) (pathR u u' b.1, (appendEquiv dim u u' b.2).2)

/-- The labelled value of an expression is its block value. -/
theorem lval_eq_lvalB (T : LabelledTables A inp out dim K Λ) :
    ∀ {u v : List (Fin n)} (e : PExpr A inp out u v), lval T e = lvalB T.blk e
  | _, _, .atom _ => rfl
  | _, _, .id _ => rfl
  | _, _, .comp f g => by
    show lval T g * lval T f = lvalB T.blk g * lvalB T.blk f
    rw [lval_eq_lvalB T f, lval_eq_lvalB T g]
  | _, _, .tensor f g => by
    ext a b
    simp only [lval, lvalB, lval_eq_lvalB T f, lval_eq_lvalB T g]

end Blocks

variable {L : Type} {F : Alphabet L} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : L → Prop} {reader : ∀ W : Word L, Set (Mat F.dim W W)}
  (Φ : LabelledSuperFibre F J₀ line neutral evenSort reader) {n : ℕ} (σ : Fin n → L)

/-! ## Labels of Kronecker coordinates -/

/-- The labels of a Kronecker coordinate of a letter. -/
def coordLabels (x : Fin n) (t : Fin (pdim Φ σ x)) : J₀ × J₀ := ((totEquiv Φ σ x).symm t).1

/-- **A label path fits a coordinate tuple**: every letter sits at the consecutive labels of the path. -/
def LabelsFit : ∀ w : List (Fin n), Path J₀ w → WordIdx (pdim Φ σ) w → Prop
  | [], _, _ => True
  | x :: w, p, s => coordLabels Φ σ x s.1 = (p 0, p (Fin.succ 0)) ∧ LabelsFit w (fun i => p i.succ) s.2

/-- The labels of a total coordinate are those of its fibre index. -/
theorem coordLabels_totEquiv (x : Fin n) (a b : J₀) (i : Φ.Idx (.letter (σ x)) a b) :
    coordLabels Φ σ x (totEquiv Φ σ x ⟨(a, b), i⟩) = (a, b) := by
  simp [coordLabels]

/-- A nonzero entry of a letter column is at a coordinate with the labels of the index. -/
theorem letterCol_ne_zero {x : Fin n} {a b : J₀} {t : Fin (pdim Φ σ x)} {i : Φ.Idx (.letter (σ x)) a b}
    (h : letterCol Φ σ x a b t i ≠ 0) : coordLabels Φ σ x t = (a, b) := by
  simp only [letterCol] at h
  split_ifs at h with ht
  · rw [ht, coordLabels_totEquiv]
  · exact absurd rfl h

/-- The Kronecker embedding of the empty word is `1`. -/
theorem kronAt_nil (a c : J₀) (s : WordIdx (pdim Φ σ) []) (ξ : Φ.Idx (ofList σ []) a c) :
    kronAt Φ σ [] a c s ξ = 1 := rfl

/-- **The Kronecker embedding at outer labels is supported on tuples fitting a path between them.** -/
theorem exists_fit_of_kronAt_ne : ∀ (w : List (Fin n)) (a c : J₀) (s : WordIdx (pdim Φ σ) w)
    (ξ : Φ.Idx (ofList σ w) a c), kronAt Φ σ w a c s ξ ≠ 0 →
      ∃ p : Path J₀ w, p 0 = a ∧ p (Fin.last _) = c ∧ LabelsFit Φ σ w p s
  | [], a, c, s, ξ, _ => by
    obtain rfl := unit_eq_of_idx Φ ξ
    exact ⟨fun _ => a, rfl, rfl, trivial⟩
  | x :: v, a, c, s, ξ, h => by
    rw [kronAt_cons, Matrix.mul_apply] at h
    obtain ⟨r, _, hr⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    obtain ⟨b, i, j⟩ := r
    have hr' := left_ne_zero_of_mul hr
    simp only [Matrix.of_apply, kronRel] at hr'
    have h1 := letterCol_ne_zero Φ σ (left_ne_zero_of_mul hr')
    have h2 : kronAt Φ σ v b c s.2 j ≠ 0 := right_ne_zero_of_mul hr'
    obtain ⟨p', hp0, hpl, hfit⟩ := exists_fit_of_kronAt_ne v b c s.2 j h2
    refine ⟨Fin.cons a p', rfl, ?_, ?_⟩
    · show (Fin.cons a p' : Fin (v.length + 1 + 1) → J₀) (Fin.last (v.length + 1)) = c
      rw [← Fin.succ_last, Fin.cons_succ, hpl]
    · refine ⟨?_, ?_⟩
      · show coordLabels Φ σ x s.1 = (a, (Fin.cons a p' : Fin (v.length + 1 + 1) → J₀) (Fin.succ 0))
        rw [Fin.cons_succ, hp0, h1]
      · have e : (fun i : Fin (v.length + 1) => (Fin.cons a p' : Fin (v.length + 1 + 1) → J₀) i.succ) = p' :=
          funext fun i => Fin.cons_succ _ _ _
        exact e ▸ hfit

/-- **A fitting path is determined by its left label** and the coordinate tuple. -/
theorem fit_unique : ∀ (w : List (Fin n)) (p p' : Path J₀ w) (s : WordIdx (pdim Φ σ) w),
    p 0 = p' 0 → LabelsFit Φ σ w p s → LabelsFit Φ σ w p' s → p = p'
  | [], p, p', _, h0, _, _ => by
    funext i
    have : i = 0 := Fin.ext (by
      have h' := i.isLt
      simp only [List.length_nil, zero_add, Nat.lt_one_iff] at h'
      simp)
    subst this
    exact h0
  | x :: v, p, p', s, h0, ⟨h1, h2⟩, ⟨h1', h2'⟩ => by
    have hs : p (Fin.succ 0) = p' (Fin.succ 0) := by
      have := h1.symm.trans h1'
      exact (Prod.mk.inj this).2
    have ht := fit_unique v (fun i => p i.succ) (fun i => p' i.succ) s.2 hs h2 h2'
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact h0
    · exact congrFun ht j

/-- At fixed outer labels the Kronecker embedding is an isometry. -/
theorem kronAt_gram (w : List (Fin n)) (a c : J₀) :
    (kronAt Φ σ w a c)ᴴ * kronAt Φ σ w a c = 1 := by
  ext y y'
  have := kron_gram_same Φ σ w a c c y y'
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, kronAt] at this ⊢
  rw [this, Matrix.one_apply]
  by_cases h : y = y'
  · subst h; simp
  · have h' : ¬ (⟨c, y⟩ : Σ c, Φ.Idx (ofList σ w) a c) = ⟨c, y'⟩ := by
      intro e
      exact h (eq_of_heq (Sigma.mk.inj_iff.mp e).2)
    simp [h, h']

open Classical in
/-- Counting the fitting paths from `a` to `c` on a column of the embedding. -/
theorem sum_fit_mul (w : List (Fin n)) (a c : J₀) (s : WordIdx (pdim Φ σ) w) (z : ℂ)
    (hz : z ≠ 0 → ∃ p : Path J₀ w, p 0 = a ∧ p (Fin.last _) = c ∧ LabelsFit Φ σ w p s) :
    (∑ p : Path J₀ w, if p 0 = a ∧ p (Fin.last _) = c ∧ LabelsFit Φ σ w p s then z else 0) = z := by
  by_cases h : z = 0
  · simp [h]
  · obtain ⟨p₀, h0, hl, hf⟩ := hz h
    rw [Finset.sum_eq_single p₀]
    · simp [h0, hl, hf]
    · intro p _ hp
      refine ite_eq_right_iff.mpr ?_
      rintro ⟨h0', _, hf'⟩
      exact absurd (fit_unique Φ σ w p p₀ s (h0'.trans h0.symm) hf' hf) hp
    · simp

/-! ## Physical values of plane expressions over generated atoms -/

section Physical

variable (F) {A : Type} {inp out : A → List (Fin n)}
  (gen : ∀ a, F.homSpan (ofList σ (inp a)) (ofList σ (out a)))

/-- The atom matrices in list coordinates. -/
def physMatP (a : A) :
    Matrix (WordIdx (physDim F σ) (out a)) (WordIdx (physDim F σ) (inp a)) ℂ :=
  (gen a).1.submatrix (wordEquiv F σ (out a)) (wordEquiv F σ (inp a))

end Physical

end SymPlGH.Evaluation.Ordinary.TypedRecord.LabelProp
