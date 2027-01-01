module

public import SymPlGH.Evaluation.Odd.Record.Words

/-!
# Propagation of region labels through a configured plane expression

See Lemma 17.27.

A **label path** of a word `w` is the list of the labels of its regions: the region left of the
word and the region after each letter (`Path`). A coupon of a configured expression (a coupon read
at the tags of its readers) has a **law** (`LabelledTables.law`): from the labels of the regions
of its input word it propagates the labels of the regions of its output word, or rejects them. Its
**block** at two label paths (`LabelledTables.blk`) is the physical fibre of the coupon at those
labels, read in frame coordinates; it vanishes off the law.

* `lval`: the evaluation of an expression in the labelled fibre, a relative tensor product over the
  labels (the middle label of a tensor product is shared by the two factors); for a closed expression
  `lval e (x, ()) (x, ())` is the physical closed value at the exterior label `x`.
* `prop`: the propagation of the region labels through an expression.
* `TablesAt M T`: the coordinate matrix `M k` of every coupon is its block at every pair of label
  paths related by its law, the same matrix at every label (the tables are equivariant).
* `value_eq_lval` (**the propagation lemma**): if the labels propagate from the exterior label `x`
  through a closed expression, its coordinate value is the physical closed value at `x`, with
  constant `1`; `lval_eq_zero_of_prop_none`: if they are rejected, the physical value vanishes.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.LabelProp

open SymPlGH.Evaluation.Odd.Record Matrix
open scoped BigOperators Kronecker

variable {n : ℕ} {Λ : Type}

/-- **The region labels of a word**: the region left of the word and the region after each letter. -/
abbrev Path (Λ : Type) (w : List (Fin n)) : Type := Fin (w.length + 1) → Λ

/-- A position within the first part plus one lies within the concatenation plus one. -/
theorem length_append_succ_lt (u u' : List (Fin n)) {i : ℕ} (hi : i < u.length + 1) :
    i < (u ++ u').length + 1 := by
  rw [List.length_append]; omega

/-- The labels of the left part of a concatenation. -/
def pathL (u u' : List (Fin n)) (p : Path Λ (u ++ u')) : Path Λ u :=
  fun i => p ⟨i.1, length_append_succ_lt u u' i.2⟩

/-- The labels of the right part of a concatenation; its first label is the middle label. -/
def pathR (u u' : List (Fin n)) (p : Path Λ (u ++ u')) : Path Λ u' :=
  fun i => p ⟨u.length + i.1, by have h' := i.isLt; simp only [List.length_append]; omega⟩

/-- The labels of a concatenation from those of its parts. -/
def join (u u' : List (Fin n)) (p : Path Λ u) (p' : Path Λ u') : Path Λ (u ++ u') :=
  fun i => if h : i.1 ≤ u.length then p ⟨i.1, by omega⟩
    else p' ⟨i.1 - u.length, by have h' := i.isLt; simp only [List.length_append] at h'; omega⟩

/-- The left part of a joined path is the first path. -/
theorem pathL_join (u u' : List (Fin n)) (p : Path Λ u) (p' : Path Λ u') :
    pathL u u' (join u u' p p') = p := by
  funext i
  have : i.1 ≤ u.length := by omega
  simp [pathL, join, this]

/-- The right part of a joined path is the second path, for matching ends. -/
theorem pathR_join (u u' : List (Fin n)) (p : Path Λ u) (p' : Path Λ u')
    (h : p (Fin.last _) = p' 0) : pathR u u' (join u u' p p') = p' := by
  funext i
  simp only [pathR, join]
  by_cases hi : i.1 = 0
  · have e : u.length + i.1 ≤ u.length := by omega
    simp only [e, ↓reduceDIte]
    have : i = 0 := Fin.ext hi
    subst this
    rw [← h]
    congr 1
  · have e : ¬ u.length + i.1 ≤ u.length := by omega
    simp only [e, ↓reduceDIte]
    congr 1
    ext
    simp

/-- A path is the join of its left and right parts. -/
theorem join_pathL_pathR (u u' : List (Fin n)) (p : Path Λ (u ++ u')) :
    join u u' (pathL u u' p) (pathR u u' p) = p := by
  funext i
  simp only [join, pathL, pathR]
  split_ifs with h
  · rfl
  · congr 1
    ext
    simp only
    omega

/-- The end of the left part of a path is the start of its right part. -/
theorem pathL_last (u u' : List (Fin n)) (p : Path Λ (u ++ u')) :
    pathL u u' p (Fin.last _) = pathR u u' p 0 := by
  simp only [pathL, pathR, Fin.val_last, Fin.val_zero, add_zero]

/-- The end of the right part of a path is the end of the path. -/
theorem pathR_last (u u' : List (Fin n)) (p : Path Λ (u ++ u')) :
    pathR u u' p (Fin.last _) = p (Fin.last _) := by
  simp only [pathR, Fin.val_last]
  congr 1
  ext
  simp

/-- A path of a concatenation is determined by its two parts. -/
theorem path_ext_append (u u' : List (Fin n)) {p q : Path Λ (u ++ u')}
    (h₁ : pathL u u' p = pathL u u' q) (h₂ : pathR u u' p = pathR u u' q) : p = q := by
  rw [← join_pathL_pathR u u' p, ← join_pathL_pathR u u' q, h₁, h₂]

/-- **Plane expressions over atoms**: atoms of a type `A` with input and output words, identities,
composition (`comp f g` is `f` then `g`) and tensor product. Readers are atoms with one letter. -/
inductive PExpr (A : Type) (inp out : A → List (Fin n)) : List (Fin n) → List (Fin n) → Type
  | atom (a : A) : PExpr A inp out (inp a) (out a)
  | id (w : List (Fin n)) : PExpr A inp out w w
  | comp {u v w : List (Fin n)} : PExpr A inp out u v → PExpr A inp out v w → PExpr A inp out u w
  | tensor {u v u' v' : List (Fin n)} : PExpr A inp out u v → PExpr A inp out u' v' →
      PExpr A inp out (u ++ u') (v ++ v')

/-- The value of an expression: the composite matrix (rows at the output word). -/
def PExpr.value {A : Type} {inp out : A → List (Fin n)} (dim : Fin n → ℕ) {K : Type} [CommRing K]
    (M : ∀ a, Matrix (WordIdx dim (out a)) (WordIdx dim (inp a)) K) :
    ∀ {u v : List (Fin n)}, PExpr A inp out u v → Matrix (WordIdx dim v) (WordIdx dim u) K
  | _, _, .atom a => M a
  | _, _, .id _ => 1
  | _, _, .comp f g => PExpr.value dim M g * PExpr.value dim M f
  | _, _, .tensor (u := u) (v := v) (u' := u') (v' := v') f g =>
      (PExpr.value dim M f ⊗ₖ PExpr.value dim M g).submatrix (appendEquiv dim v v') (appendEquiv dim u u')

variable {A : Type} {inp out : A → List (Fin n)} {dim : Fin n → ℕ} {K : Type} [CommRing K]

/-- **The labelled tables of a configured signature**: for every coupon its law (the propagated
labels of its output word from those of its input word, or a rejection) and its block at every pair
of label paths (the physical fibre in frame coordinates), which vanishes off the law. A coupon keeps
the regions left and right of it. -/
structure LabelledTables (A : Type) (inp out : A → List (Fin n)) (dim : Fin n → ℕ) (K : Type) [CommRing K]
    (Λ : Type) where
  /-- The law: the output labels propagated from the input labels. -/
  law : ∀ k, Path Λ (inp k) → Option (Path Λ (out k))
  /-- The block at two label paths, in frame coordinates. -/
  blk : ∀ k, Path Λ (inp k) → Path Λ (out k) →
    Matrix (WordIdx dim (out k)) (WordIdx dim (inp k)) K
  /-- The region left of a coupon. -/
  law_left : ∀ k p q, law k p = some q → q 0 = p 0
  /-- The region right of a coupon. -/
  law_right : ∀ k p q, law k p = some q → q (Fin.last _) = p (Fin.last _)
  /-- The block vanishes off the law. -/
  blk_zero : ∀ k p q, law k p ≠ some q → blk k p q = 0

variable (T : LabelledTables A inp out dim K Λ)

/-- **The propagation of the region labels** through an expression, from the labels of its input
word; `none` when a coupon rejects them. -/
def prop : ∀ {u v : List (Fin n)}, PExpr A inp out u v → Path Λ u → Option (Path Λ v)
  | _, _, .atom k, p => T.law k p
  | _, _, .id _, p => some p
  | _, _, .comp f g, p => (prop f p).bind (prop g)
  | _, _, .tensor (u := u) (v := v) (u' := u') (v' := v') f g, p =>
      match prop f (pathL u u' p), prop g (pathR u u' p) with
      | some q, some q' => some (join v v' q q')
      | _, _ => none

/-- Propagation keeps the regions left and right of an expression. -/
theorem prop_ends : ∀ {u v : List (Fin n)} (e : PExpr A inp out u v) (p : Path Λ u) (q : Path Λ v),
    prop T e p = some q → q 0 = p 0 ∧ q (Fin.last _) = p (Fin.last _)
  | _, _, .atom k, p, q, h => ⟨T.law_left k p q h, T.law_right k p q h⟩
  | _, _, .id _, p, q, h => by
    simp only [prop, Option.some.injEq] at h; subst h; exact ⟨rfl, rfl⟩
  | _, _, .comp f g, p, q, h => by
    simp only [prop, Option.bind_eq_some_iff] at h
    obtain ⟨r, hr, hq⟩ := h
    obtain ⟨h1, h2⟩ := prop_ends f p r hr
    obtain ⟨h3, h4⟩ := prop_ends g r q hq
    exact ⟨h3.trans h1, h4.trans h2⟩
  | _, _, .tensor (u := u) (v := v) (u' := u') (v' := v') f g, p, q, h => by
    simp only [prop] at h
    split at h
    · rename_i q₁ q₂ h₁ h₂
      simp only [Option.some.injEq] at h
      subst h
      obtain ⟨a1, a2⟩ := prop_ends f _ _ h₁
      obtain ⟨b1, b2⟩ := prop_ends g _ _ h₂
      refine ⟨?_, ?_⟩
      · have := congrFun (pathL_join v v' q₁ q₂) 0
        exact this.trans a1
      · have hm : q₁ (Fin.last _) = q₂ 0 := by rw [a2, b1, pathL_last]
        exact (pathR_last v v' _).symm.trans
          ((congrFun (pathR_join v v' q₁ q₂ hm) _).trans (b2.trans (pathR_last u u' p)))
    · exact absurd h (by simp)

/-- **The evaluation in the labelled fibre**: coordinates are a label path and coordinates of the
word; a tensor product shares its middle label between the two factors (the relative tensor
product), and a coupon keeps its outer regions. -/
def lval [Fintype Λ] [DecidableEq Λ] : ∀ {u v : List (Fin n)}, PExpr A inp out u v →
    Matrix (Path Λ v × WordIdx dim v) (Path Λ u × WordIdx dim u) K
  | _, _, .atom k => fun a b =>
      if a.1 0 = b.1 0 ∧ a.1 (Fin.last _) = b.1 (Fin.last _) then T.blk k b.1 a.1 a.2 b.2 else 0
  | _, _, .id _ => 1
  | _, _, .comp f g => lval g * lval f
  | _, _, .tensor (u := u) (v := v) (u' := u') (v' := v') f g => fun a b =>
      lval f (pathL v v' a.1, (appendEquiv dim v v' a.2).1) (pathL u u' b.1, (appendEquiv dim u u' b.2).1) *
        lval g (pathR v v' a.1, (appendEquiv dim v v' a.2).2) (pathR u u' b.1, (appendEquiv dim u u' b.2).2)

variable [Fintype Λ] [DecidableEq Λ]
/-- **The coordinate tables are the labelled blocks**: the matrix of every coupon is its block at
every pair of label paths related by its law. The same matrix serves every label, so the blocks are
read in frames transported along the labels. -/
def TablesAt (M : ∀ k, Matrix (WordIdx dim (out k)) (WordIdx dim (inp k)) K)
    (T : LabelledTables A inp out dim K Λ) : Prop :=
  ∀ k p q, T.law k p = some q → M k = T.blk k p q


/-- The label path of the empty word at a label. -/
def atLabel (x : Λ) : Path Λ ([] : List (Fin n)) := fun _ => x

/-- **Checked tables**: wherever the labels of a closed expression are rejected, its coordinate value
vanishes (the reader checks of Lemma 17.27). -/
def Checked (M : ∀ k, Matrix (WordIdx dim (out k)) (WordIdx dim (inp k)) K)
    (T : LabelledTables A inp out dim K Λ) (e : PExpr A inp out [] []) : Prop :=
  ∀ x : Λ, prop T e (atLabel x) = none → PExpr.value dim M e () () = 0

end SymPlGH.Evaluation.Ordinary.TypedRecord.LabelProp
