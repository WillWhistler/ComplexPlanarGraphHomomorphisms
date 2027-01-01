module

public import SymPlGH.Evaluation.Odd.Record.Tree.TreeNormSrc
public import SymPlGH.Evaluation.Odd.Record.Tree.TreeStepDecode
public import SymPlGH.Evaluation.Odd.Record.Tree.TreeStepRoot

/-!
# The squared norms of the tree steps lie in the family

Lemma 15.23 (for Sigma_0 the tree rule of Lemmas 12.7 and 12.8 is applied to the norm at alpha),
Lemma 15.19 (a norm or a kernel uses the drawings of Lemma 15.23, each tree keeping its own root
section and `h`).

Before the `j`-th step of the tree of `m ; c` the trace of the local operator is, at the labels read before the step,
the sum over the columns of `L_h` of the squared norms of the value of the partial tree (`trace_mLoc_tree`), which is
`Tr(L_h)` times the records of the doubled partial tree `P ; P†` at the adjoint labels (`sum_normSqL_termX`). The
doubled partial tree, after an identity on the empty word, reads the labels of `m ; c` at the copied positions of `P`
and of `P†`; the label of the identity is forced to `1` and is joined to the comp label of `P ; P†` and to the
positions of label `1` of the adjoint; the new positions of `P` are free and joined to their copies in the adjoint
(`treeNormD`, `treeNormSrc`, `treeNormAli`). The sum of its records over the labels read on the legs is the record of
the doubled partial tree at the labels read before the step (`sum_treeNormD_eq`), so the trace is a doubled record on
the legs, a member of the family with zero adjoined (`norms_treeMLoc`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.Evaluation.Odd.States SymPlGH.Evaluation.Odd.Overlap
open SymPlGH.Problem.CaiChen SymPlGH.Record SymPlGH.Evaluation.Summation
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped ComplexOrder

namespace RecordDatum

variable {L : ExactFieldPresentation} (R : RecordDatum L)

/-! ### The trace of the local operator before a step -/

section Trace

variable (laws : R.Laws) {d q : ℕ} (code : R.Perms ↪ Fin d) (hr : ∀ a, R.readerCount a ≤ d)
  (CL : RecordCodeLegs R laws q)
variable {w : List (Fin R.letters)} (m : Expr R.signature [] w) (c : Expr R.signature w [])

omit laws in
/-- Casting a state keeps its squared norm. -/
theorem normSqL_castState {w₁ w₂ : List (Fin R.letters)} (h : w₁ = w₂) (v : R.Reg × WordIdx R.letterDim w₁ → L.K) :
    R.normSqL (R.castState h v) = R.normSqL v := by
  subst h
  rfl

open Classical in
/-- **The trace of the local operator before a step of the tree**: at the labels read before the step, the sum over
the columns of `L_h` of the squared norms of the value of the partial tree; zero when the labels are not read. -/
theorem trace_mLoc_tree (hm : Bend.IsFlatTreeState m) {j : ℕ} (hj : j ≤ R.treeStepCount m)
    (t : Fin (R.legArity laws CL (Expr.comp m c)) → Fin q) :
    ((R.rootData code hr CL m c).mLoc j t).trace =
      match (R.rootData code hr CL m c).labels j t with
      | some ℓ => L.complexEmbedding (∑ s, R.normSqL (R.termX laws (R.treePart m j).P
          ((R.treePart m j).lab ℓ.2.1) *ᵥ R.rootStart s))
      | none => 0 := by
  unfold StepData.mLoc
  cases hℓ : (R.rootData code hr CL m c).labels j t with
  | none => simp
  | some ℓ =>
    simp only [show (R.rootData code hr CL m c).cond j ℓ from trivial, ↓reduceIte]
    change (R.rootMKat m c laws (R.treeBound CL) j _ ((R.rootPart m c j).lab ℓ)).trace = _
    unfold rootMKat
    rw [Matrix.trace_sum, map_sum]
    have hN := R.root_fit CL m c hm j
    have hw := R.root_window m c laws hm hj
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [dite_eq_left hN, trace_reducedOperator_padState_self, trace_reducedOperator_keyState_self]
    unfold rootPassed
    rw [dite_eq_left hw, trace_reducedOperator_passedState laws, normSqL_castState]
    rfl

end Trace

/-! ### Labels mixed from two labellings -/

section Mix

variable {d : ℕ} (code : R.Perms ↪ Fin d) (hr : ∀ a, R.readerCount a ≤ d)

open Classical in
/-- **Labels with the codes of one labelling at some positions and of another elsewhere.** -/
theorem exists_labels_mix : ∀ {u v : List (Fin R.letters)} (e : Expr R.signature u v)
    (ℓ₁ ℓ₂ : Expr.Labels R.Perms R.readerCount e) (Q : ℕ → Prop), ∃ ℓ : Expr.Labels R.Perms R.readerCount e,
      ∀ i, (Expr.encode code hr e ℓ).getD i (code 1) =
        if Q i then (Expr.encode code hr e ℓ₁).getD i (code 1) else (Expr.encode code hr e ℓ₂).getD i (code 1)
  | _, _, .coupon _, ℓ₁, ℓ₂, Q => by
    refine ⟨if Q 0 then ℓ₁ else ℓ₂, fun i => ?_⟩
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · by_cases h : Q 0 <;> simp [h, Expr.encode]
    · obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
      simp [Expr.encode]
  | _, _, .id _, ℓ₁, ℓ₂, Q => by
    refine ⟨if Q 0 then ℓ₁ else ℓ₂, fun i => ?_⟩
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · by_cases h : Q 0 <;> simp [h, Expr.encode]
    · obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
      simp [Expr.encode]
  | _, _, .read _, ℓ₁, ℓ₂, Q => by
    refine ⟨(if Q 0 then ℓ₁.1 else ℓ₂.1, if Q 1 then ℓ₁.2 else ℓ₂.2), fun i => ?_⟩
    rcases (show i = 0 ∨ i = 1 ∨ 2 ≤ i by omega) with rfl | rfl | hi
    · by_cases h : Q 0 <;> simp [h, Expr.encode]
    · by_cases h : Q 1 <;> simp [h, Expr.encode]
    · obtain ⟨i', rfl⟩ : ∃ i', i = i' + 2 := ⟨i - 2, by omega⟩
      simp [Expr.encode]
  | _, _, .comp f g, ℓ₁, ℓ₂, Q => by
    obtain ⟨ℓf, hf⟩ := exists_labels_mix f ℓ₁.2.1 ℓ₂.2.1 fun i => Q (1 + i)
    obtain ⟨ℓg, hg⟩ := exists_labels_mix g ℓ₁.2.2 ℓ₂.2.2 fun i => Q (1 + Expr.arity f + i)
    refine ⟨(if Q 0 then ℓ₁.1 else ℓ₂.1, ℓf, ℓg), fun i => ?_⟩
    change (code _ :: (Expr.encode code hr f ℓf ++ Expr.encode code hr g ℓg)).getD i (code 1) =
      if Q i then (code ℓ₁.1 :: (Expr.encode code hr f ℓ₁.2.1 ++ Expr.encode code hr g ℓ₁.2.2)).getD i (code 1)
      else (code ℓ₂.1 :: (Expr.encode code hr f ℓ₂.2.1 ++ Expr.encode code hr g ℓ₂.2.2)).getD i (code 1)
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · by_cases h : Q 0 <;> simp [h]
    · obtain ⟨i', rfl⟩ : ∃ i', i = 1 + i' := ⟨i - 1, by omega⟩
      by_cases hif : i' < Expr.arity f
      · rw [getD_cons_append_left (by rw [Expr.length_encode]; exact hif),
          getD_cons_append_left (by rw [Expr.length_encode]; exact hif),
          getD_cons_append_left (by rw [Expr.length_encode]; exact hif), hf i']
      · obtain ⟨k, rfl⟩ : ∃ k, i' = Expr.arity f + k := ⟨i' - Expr.arity f, by omega⟩
        rw [← Nat.add_assoc, ← Expr.length_encode code hr f ℓf, getD_cons_append_right,
          Expr.length_encode code hr f ℓf, ← Expr.length_encode code hr f ℓ₁.2.1, getD_cons_append_right,
          Expr.length_encode code hr f ℓ₁.2.1, ← Expr.length_encode code hr f ℓ₂.2.1, getD_cons_append_right, hg k,
          Expr.length_encode code hr f ℓ₂.2.1]
  | _, _, .tensor f g, ℓ₁, ℓ₂, Q => by
    obtain ⟨ℓf, hf⟩ := exists_labels_mix f ℓ₁.2.1 ℓ₂.2.1 fun i => Q (1 + i)
    obtain ⟨ℓg, hg⟩ := exists_labels_mix g ℓ₁.2.2 ℓ₂.2.2 fun i => Q (1 + Expr.arity f + i)
    refine ⟨(if Q 0 then ℓ₁.1 else ℓ₂.1, ℓf, ℓg), fun i => ?_⟩
    change (code _ :: (Expr.encode code hr f ℓf ++ Expr.encode code hr g ℓg)).getD i (code 1) =
      if Q i then (code ℓ₁.1 :: (Expr.encode code hr f ℓ₁.2.1 ++ Expr.encode code hr g ℓ₁.2.2)).getD i (code 1)
      else (code ℓ₂.1 :: (Expr.encode code hr f ℓ₂.2.1 ++ Expr.encode code hr g ℓ₂.2.2)).getD i (code 1)
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · by_cases h : Q 0 <;> simp [h]
    · obtain ⟨i', rfl⟩ : ∃ i', i = 1 + i' := ⟨i - 1, by omega⟩
      by_cases hif : i' < Expr.arity f
      · rw [getD_cons_append_left (by rw [Expr.length_encode]; exact hif),
          getD_cons_append_left (by rw [Expr.length_encode]; exact hif),
          getD_cons_append_left (by rw [Expr.length_encode]; exact hif), hf i']
      · obtain ⟨k, rfl⟩ : ∃ k, i' = Expr.arity f + k := ⟨i' - Expr.arity f, by omega⟩
        rw [← Nat.add_assoc, ← Expr.length_encode code hr f ℓf, getD_cons_append_right,
          Expr.length_encode code hr f ℓf, ← Expr.length_encode code hr f ℓ₁.2.1, getD_cons_append_right,
          Expr.length_encode code hr f ℓ₁.2.1, ← Expr.length_encode code hr f ℓ₂.2.1, getD_cons_append_right, hg k,
          Expr.length_encode code hr f ℓ₂.2.1]

end Mix

/-! ### The doubled partial tree after an identity on the empty word -/

/-- Reading past three heads reads the first part. -/
theorem getD_three_left {α : Type} (x₀ x₁ x₂ : α) (A B : List α) {i : ℕ} (hi : i < A.length) (dflt : α) :
    (x₀ :: x₁ :: x₂ :: (A ++ B)).getD (3 + i) dflt = A.getD i dflt := by
  rw [show 3 + i = i + 1 + 1 + 1 by omega, List.getD_cons_succ, List.getD_cons_succ, List.getD_cons_succ,
    List.getD_append _ _ _ _ hi]

/-- Reading past three heads and the first part reads the second part. -/
theorem getD_three_right {α : Type} (x₀ x₁ x₂ : α) (A B : List α) (k : ℕ) (dflt : α) :
    (x₀ :: x₁ :: x₂ :: (A ++ B)).getD (3 + A.length + k) dflt = B.getD k dflt := by
  rw [show 3 + A.length + k = A.length + k + 1 + 1 + 1 by omega, List.getD_cons_succ, List.getD_cons_succ,
    List.getD_cons_succ, List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel_left]

/-- Reading past three heads and `n` entries reads the second part. -/
theorem getD_three_right' {α : Type} (x₀ x₁ x₂ : α) (A B : List α) {n : ℕ} (hA : A.length = n) (k : ℕ)
    (dflt : α) : (x₀ :: x₁ :: x₂ :: (A ++ B)).getD (3 + n + k) dflt = B.getD k dflt := by
  subst hA
  exact getD_three_right x₀ x₁ x₂ A B k dflt

section Doubled

variable {laws : R.Laws} {d q : ℕ} {code : R.Perms ↪ Fin d} {hr : ∀ a, R.readerCount a ≤ d}
  (A : R.TermAdjoints laws) (S : AdjSources A code hr)
variable {w : List (Fin R.letters)} (m : Expr R.signature [] w) (c : Expr R.signature w [])

/-- **The doubled partial tree** `P ; P†` before a step. -/
abbrev treeNormN (j : ℕ) (hG : A.Good (R.treePart m j).P) : Expr R.signature [] [] :=
  Expr.comp (R.treePart m j).P (adjExpr A (R.treePart m j).P hG)

/-- **The doubled partial tree after an identity on the empty word.** -/
abbrev treeNormD (j : ℕ) (hG : A.Good (R.treePart m j).P) : Expr R.signature [] [] :=
  Expr.comp (Expr.id []) (R.treeNormN A m j hG)

/-- The positions of `m ; c` copied by the doubled partial tree: the copied positions of the partial tree and their
copies in the adjoint. -/
def treeNormSrcN (j : ℕ) (hG : A.Good (R.treePart m j).P) (i : ℕ) : Option (ℕ × Bool) :=
  if i < 3 then none
  else if i - 3 < Expr.arity (R.treePart m j).P then (R.partSrcN m j (i - 3)).map fun p => (1 + p, false)
  else
    match adjSrcN S (R.treePart m j).P hG (i - 3 - Expr.arity (R.treePart m j).P) with
    | .copy p b => (R.partSrcN m j p).map fun p' => (1 + p', b)
    | _ => none

/-- The identified positions of the doubled partial tree: the comp label of `P ; P†` and the positions of label `1`
of the adjoint at the label of the identity, the copies in the adjoint of the new positions of the partial tree at
those positions. -/
def treeNormAliN (j : ℕ) (hG : A.Good (R.treePart m j).P) (i : ℕ) : Option (ℕ × Bool) :=
  if i = 2 then some (1, false)
  else if i < 3 then none
  else if i - 3 < Expr.arity (R.treePart m j).P then none
  else
    match adjSrcN S (R.treePart m j).P hG (i - 3 - Expr.arity (R.treePart m j).P) with
    | .copy p b => if R.partSrcN m j p = none then some (3 + p, b) else none
    | .one => some (1, false)
    | .free => none

/-- The positions of `m ; c` copied by the doubled partial tree. -/
def treeNormSrc (j : ℕ) (hG : A.Good (R.treePart m j).P) (i : Fin (Expr.arity (R.treeNormD A m j hG))) :
    Option (Fin (Expr.arity (Expr.comp m c)) × Bool) :=
  (R.treeNormSrcN A S m j hG i.val).bind fun pb =>
    if h : pb.1 < Expr.arity (Expr.comp m c) then some (⟨pb.1, h⟩, pb.2) else none

/-- The identified positions of the doubled partial tree. -/
def treeNormAli (j : ℕ) (hG : A.Good (R.treePart m j).P) (i : Fin (Expr.arity (R.treeNormD A m j hG))) :
    Option (Fin (Expr.arity (R.treeNormD A m j hG)) × Bool) :=
  (R.treeNormAliN A S m j hG i.val).bind fun rb =>
    if h : rb.1 < Expr.arity (R.treeNormD A m j hG) then some (⟨rb.1, h⟩, rb.2) else none

variable {m c} {j : ℕ} {hG : A.Good (R.treePart m j).P}

/-- A defined norm source is the numeric norm source. -/
theorem treeNormSrc_eq_some {i : Fin (Expr.arity (R.treeNormD A m j hG))} {p : Fin (Expr.arity (Expr.comp m c))}
    {b : Bool} : R.treeNormSrc A S m c j hG i = some (p, b) ↔ R.treeNormSrcN A S m j hG i.val = some (p.val, b) := by
  unfold treeNormSrc
  constructor
  · intro h
    cases hs : R.treeNormSrcN A S m j hG i.val with
    | none => rw [hs] at h; cases h
    | some pb =>
      rw [hs] at h
      simp only [Option.bind_some] at h
      split_ifs at h with hlt
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      rfl
  · intro h
    rw [h]
    simp [p.isLt]

/-- A defined norm alias is the numeric norm alias. -/
theorem treeNormAli_eq_some {i r : Fin (Expr.arity (R.treeNormD A m j hG))} {b : Bool} :
    R.treeNormAli A S m j hG i = some (r, b) ↔ R.treeNormAliN A S m j hG i.val = some (r.val, b) := by
  unfold treeNormAli
  constructor
  · intro h
    cases hs : R.treeNormAliN A S m j hG i.val with
    | none => rw [hs] at h; cases h
    | some rb =>
      rw [hs] at h
      simp only [Option.bind_some] at h
      split_ifs at h with hlt
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      rfl
  · intro h
    rw [h]
    simp [r.isLt]

/-- An undefined numeric norm source gives an undefined norm source. -/
theorem treeNormSrc_eq_none {i : Fin (Expr.arity (R.treeNormD A m j hG))}
    (h : R.treeNormSrcN A S m j hG i.val = none) : R.treeNormSrc A S m c j hG i = none := by
  unfold treeNormSrc
  rw [h]
  rfl

/-- An undefined numeric norm alias gives an undefined norm alias. -/
theorem treeNormAli_eq_none {i : Fin (Expr.arity (R.treeNormD A m j hG))}
    (h : R.treeNormAliN A S m j hG i.val = none) : R.treeNormAli A S m j hG i = none := by
  unfold treeNormAli
  rw [h]
  rfl

/-- The positions of the doubled partial tree: the outer comp label, the identity, the comp label, the partial tree,
the adjoint. -/
theorem treeNormD_cases (i : Fin (Expr.arity (R.treeNormD A m j hG))) :
    i.val < 3 ∨ (∃ i'', i.val = 3 + i'' ∧ i'' < Expr.arity (R.treePart m j).P) ∨
      ∃ i', i.val = 3 + Expr.arity (R.treePart m j).P + i' ∧ i' < Expr.arity (adjExpr A (R.treePart m j).P hG) := by
  have hi : i.val < 1 + 1 + (1 + Expr.arity (R.treePart m j).P + Expr.arity (adjExpr A (R.treePart m j).P hG)) :=
    i.isLt
  by_cases h3 : i.val < 3
  · exact Or.inl h3
  by_cases hP : i.val - 3 < Expr.arity (R.treePart m j).P
  · exact Or.inr (Or.inl ⟨i.val - 3, by omega, hP⟩)
  · exact Or.inr (Or.inr ⟨i.val - 3 - Expr.arity (R.treePart m j).P, by omega, by omega⟩)

/-- The numeric norm source below three is undefined. -/
theorem treeNormSrcN_lt3 {i : ℕ} (h : i < 3) : R.treeNormSrcN A S m j hG i = none := by
  simp [treeNormSrcN, h]

/-- The numeric norm source on the part is the shifted part source on the false side. -/
theorem treeNormSrcN_P {i'' : ℕ} (h : i'' < Expr.arity (R.treePart m j).P) :
    R.treeNormSrcN A S m j hG (3 + i'') = (R.partSrcN m j i'').map fun p => (1 + p, false) := by
  simp [treeNormSrcN, h]

/-- The numeric norm source on the adjoint part follows the adjoint source. -/
theorem treeNormSrcN_adj (i' : ℕ) :
    R.treeNormSrcN A S m j hG (3 + Expr.arity (R.treePart m j).P + i') =
      match adjSrcN S (R.treePart m j).P hG i' with
      | .copy p b => (R.partSrcN m j p).map fun p' => (1 + p', b)
      | _ => none := by
  simp only [treeNormSrcN, show ¬ 3 + Expr.arity (R.treePart m j).P + i' < 3 by omega, ↓reduceIte,
    show ¬ 3 + Expr.arity (R.treePart m j).P + i' - 3 < Expr.arity (R.treePart m j).P by omega,
    show 3 + Expr.arity (R.treePart m j).P + i' - 3 - Expr.arity (R.treePart m j).P = i' by omega]

/-- The numeric norm alias below three is defined only at `2`, pointing to `1`. -/
theorem treeNormAliN_lt3 {i : ℕ} (h : i < 3) :
    R.treeNormAliN A S m j hG i = if i = 2 then some (1, false) else none := by
  by_cases h2 : i = 2 <;> simp [treeNormAliN, h, h2]

/-- The numeric norm alias on the part is undefined. -/
theorem treeNormAliN_P {i'' : ℕ} (h : i'' < Expr.arity (R.treePart m j).P) :
    R.treeNormAliN A S m j hG (3 + i'') = none := by
  simp [treeNormAliN, h, show 3 + i'' ≠ 2 by omega]

/-- The numeric norm alias on the adjoint part follows the adjoint source. -/
theorem treeNormAliN_adj (i' : ℕ) :
    R.treeNormAliN A S m j hG (3 + Expr.arity (R.treePart m j).P + i') =
      match adjSrcN S (R.treePart m j).P hG i' with
      | .copy p b => if R.partSrcN m j p = none then some (3 + p, b) else none
      | .one => some (1, false)
      | .free => none := by
  simp only [treeNormAliN, show 3 + Expr.arity (R.treePart m j).P + i' ≠ 2 by omega,
    show ¬ 3 + Expr.arity (R.treePart m j).P + i' < 3 by omega, ↓reduceIte,
    show ¬ 3 + Expr.arity (R.treePart m j).P + i' - 3 < Expr.arity (R.treePart m j).P by omega,
    show 3 + Expr.arity (R.treePart m j).P + i' - 3 - Expr.arity (R.treePart m j).P = i' by omega]

omit S in
/-- The kind of the norm diagram is the kind at its index list. -/
theorem kindAt_treeNormD (i : Fin (Expr.arity (R.treeNormD A m j hG))) :
    Expr.kindAt (R.treeNormD A m j hG) i =
      (0 :: 0 :: 0 :: (Expr.kindIdx (R.treePart m j).P ++ Expr.kindIdx (adjExpr A (R.treePart m j).P hG))).getD
        i.val 0 := by
  rw [kindAt_eq_getD]
  rfl

/-- The kind of a composite past its head is the kind of its first factor. -/
theorem kindAt_comp_succ {i : Fin (Expr.arity (Expr.comp m c))} {p : ℕ} (h : i.val = 1 + p)
    (hp : p < Expr.arity m) : Expr.kindAt (Expr.comp m c) i = (Expr.kindIdx m).getD p 0 := by
  rw [kindAt_eq_getD]
  change (0 :: (Expr.kindIdx m ++ Expr.kindIdx c)).getD i.val 0 = _
  rw [h, getD_cons_append_left (by rw [Expr.length_kindIdx]; exact hp)]

variable (code hr) in
omit S in
/-- The code tuple of the norm diagram is read from its encoded labels. -/
theorem codeTuple_treeNormD (ℓD : Expr.Labels R.Perms R.readerCount (R.treeNormD A m j hG))
    (i : Fin (Expr.arity (R.treeNormD A m j hG))) :
    Expr.codeTuple code hr (R.treeNormD A m j hG) ℓD i =
      (code ℓD.1 :: code ℓD.2.1 :: code ℓD.2.2.1 :: (Expr.encode code hr (R.treePart m j).P ℓD.2.2.2.1 ++
        Expr.encode code hr (adjExpr A (R.treePart m j).P hG) ℓD.2.2.2.2)).getD i.val (code 1) := by
  rw [← R.getD_encode_eq_codeTuple code hr]
  rfl

variable (code hr) in
/-- The code tuple of a composite past its head is that of its first factor. -/
theorem codeTuple_comp_succ (ℓ : Expr.Labels R.Perms R.readerCount (Expr.comp m c))
    {i : Fin (Expr.arity (Expr.comp m c))} {p : ℕ} (h : i.val = 1 + p) (hp : p < Expr.arity m) :
    Expr.codeTuple code hr (Expr.comp m c) ℓ i = (Expr.encode code hr m ℓ.2.1).getD p (code 1) := by
  rw [← R.getD_encode_eq_codeTuple code hr]
  change (code ℓ.1 :: (Expr.encode code hr m ℓ.2.1 ++ Expr.encode code hr c ℓ.2.2)).getD i.val (code 1) = _
  rw [h, getD_cons_append_left (by rw [Expr.length_encode]; exact hp)]

end Doubled

/-! ### The sources of the doubled partial tree -/

section Props

variable {laws : R.Laws} {d : ℕ} {code : R.Perms ↪ Fin d} {hr : ∀ a, R.readerCount a ≤ d}
  (A : R.TermAdjoints laws) (S : AdjSources A code hr)
variable {w : List (Fin R.letters)} {m : Expr R.signature [] w} {c : Expr R.signature w []} {j : ℕ}
  {hG : A.Good (R.treePart m j).P}

/-- The kind of the norm diagram on the part is the kind of the part. -/
theorem kindAt_treeNormD_P (i : Fin (Expr.arity (R.treeNormD A m j hG))) {i'' : ℕ} (h : i.val = 3 + i'')
    (hi : i'' < Expr.arity (R.treePart m j).P) :
    Expr.kindAt (R.treeNormD A m j hG) i = (Expr.kindIdx (R.treePart m j).P).getD i'' 0 := by
  rw [R.kindAt_treeNormD A, h, getD_three_left _ _ _ _ _ (by rw [Expr.length_kindIdx]; exact hi)]

/-- The kind of the norm diagram on the adjoint part is the kind of the adjoint part. -/
theorem kindAt_treeNormD_adj (i : Fin (Expr.arity (R.treeNormD A m j hG))) {i' : ℕ}
    (h : i.val = 3 + Expr.arity (R.treePart m j).P + i') :
    Expr.kindAt (R.treeNormD A m j hG) i = (Expr.kindIdx (adjExpr A (R.treePart m j).P hG)).getD i' 0 := by
  rw [R.kindAt_treeNormD A, h, ← Expr.length_kindIdx (R.treePart m j).P, getD_three_right]

/-- The kind of the norm diagram below three is a permutation label. -/
theorem kindAt_treeNormD_lt3 (i : Fin (Expr.arity (R.treeNormD A m j hG))) (h : i.val < 3) :
    Expr.kindAt (R.treeNormD A m j hG) i = 0 := by
  rw [R.kindAt_treeNormD A]
  rcases (show i.val = 0 ∨ i.val = 1 ∨ i.val = 2 by omega) with h0 | h0 | h0 <;> rw [h0] <;> rfl

include S in
/-- A norm source has the kind of its source in the composite. -/
theorem treeNormSrc_kind (hm : Bend.IsFlatTreeState m) (i : Fin (Expr.arity (R.treeNormD A m j hG)))
    (p : Fin (Expr.arity (Expr.comp m c))) (b : Bool) (h : R.treeNormSrc A S m c j hG i = some (p, b)) :
    Expr.kindAt (R.treeNormD A m j hG) i = Expr.kindAt (Expr.comp m c) p := by
  rw [treeNormSrc_eq_some] at h
  have hspec := R.partSpec_flat code hr hm
  rcases R.treeNormD_cases A i with h3 | ⟨i'', hi, hi''⟩ | ⟨i', hi, hi'⟩
  · rw [R.treeNormSrcN_lt3 A S h3] at h
    cases h
  · rw [hi, R.treeNormSrcN_P A S hi''] at h
    obtain ⟨p', hp', hpb⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨hpv, -⟩ := Prod.mk.inj hpb
    obtain ⟨hlt, hk, -⟩ := hspec j i'' p' hi'' hp'
    rw [R.kindAt_treeNormD_P A i hi hi'', hk, R.kindAt_comp_succ hpv.symm hlt]
  · rw [hi, R.treeNormSrcN_adj A S] at h
    cases hs : adjSrcN S (R.treePart m j).P hG i' with
    | copy q b' =>
      rw [hs] at h
      obtain ⟨p', hp', hpb⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨hpv, -⟩ := Prod.mk.inj hpb
      have hq := adjSrcN_lt S _ hG i' q b' hi' hs
      obtain ⟨hlt, hk, -⟩ := hspec j q p' hq hp'
      have hka : (Expr.kindIdx (adjExpr A (R.treePart m j).P hG)).getD i' 0 =
          (Expr.kindIdx (R.treePart m j).P).getD q 0 := (srcOK_adjKinds S _ hG).1 i' q b' hi' hs
      rw [R.kindAt_treeNormD_adj A i hi, hka, hk, R.kindAt_comp_succ hpv.symm hlt]
    | one => rw [hs] at h; cases h
    | free => rw [hs] at h; cases h

/-- A norm alias has the kind of its target. -/
theorem treeNormAli_kind (i r : Fin (Expr.arity (R.treeNormD A m j hG))) (b : Bool)
    (h : R.treeNormAli A S m j hG i = some (r, b)) :
    Expr.kindAt (R.treeNormD A m j hG) i = Expr.kindAt (R.treeNormD A m j hG) r := by
  rw [treeNormAli_eq_some] at h
  rcases R.treeNormD_cases A i with h3 | ⟨i'', hi, hi''⟩ | ⟨i', hi, hi'⟩
  · rw [R.treeNormAliN_lt3 A S h3] at h
    split_ifs at h with h2
    obtain ⟨hr1, -⟩ := Prod.mk.inj (Option.some.inj h)
    rw [R.kindAt_treeNormD_lt3 A i h3, R.kindAt_treeNormD_lt3 A r (by omega)]
  · rw [hi, R.treeNormAliN_P A S hi''] at h
    cases h
  · rw [hi, R.treeNormAliN_adj A S] at h
    cases hs : adjSrcN S (R.treePart m j).P hG i' with
    | copy q b' =>
      rw [hs] at h
      dsimp only at h
      split_ifs at h with hn
      obtain ⟨hr1, -⟩ := Prod.mk.inj (Option.some.inj h)
      have hq := adjSrcN_lt S _ hG i' q b' hi' hs
      have hka : (Expr.kindIdx (adjExpr A (R.treePart m j).P hG)).getD i' 0 =
          (Expr.kindIdx (R.treePart m j).P).getD q 0 := (srcOK_adjKinds S _ hG).1 i' q b' hi' hs
      rw [R.kindAt_treeNormD_adj A i hi, hka, R.kindAt_treeNormD_P A r hr1.symm hq]
    | one =>
      rw [hs] at h
      obtain ⟨hr1, -⟩ := Prod.mk.inj (Option.some.inj h)
      have hka : (Expr.kindIdx (adjExpr A (R.treePart m j).P hG)).getD i' 0 = 0 :=
        (srcOK_adjKinds S _ hG).2 i' hi' hs
      rw [R.kindAt_treeNormD_adj A i hi, hka, R.kindAt_treeNormD_lt3 A r (by omega)]
    | free => rw [hs] at h; cases h

/-- A position with a norm alias has no norm source, and its alias target has neither a norm source
    nor a norm alias. -/
theorem treeNormAli_own (i r : Fin (Expr.arity (R.treeNormD A m j hG))) (b : Bool)
    (h : R.treeNormAli A S m j hG i = some (r, b)) :
    R.treeNormSrc A S m c j hG i = none ∧ R.treeNormSrc A S m c j hG r = none ∧ R.treeNormAli A S m j hG r = none := by
  rw [treeNormAli_eq_some] at h
  rcases R.treeNormD_cases A i with h3 | ⟨i'', hi, hi''⟩ | ⟨i', hi, hi'⟩
  · rw [R.treeNormAliN_lt3 A S h3] at h
    split_ifs at h with h2
    obtain ⟨hr1, -⟩ := Prod.mk.inj (Option.some.inj h)
    refine ⟨R.treeNormSrc_eq_none A S (R.treeNormSrcN_lt3 A S h3),
      R.treeNormSrc_eq_none A S (R.treeNormSrcN_lt3 A S (by omega)), R.treeNormAli_eq_none A S ?_⟩
    rw [R.treeNormAliN_lt3 A S (by omega)]
    simp [← hr1]
  · rw [hi, R.treeNormAliN_P A S hi''] at h
    cases h
  · rw [hi, R.treeNormAliN_adj A S] at h
    cases hs : adjSrcN S (R.treePart m j).P hG i' with
    | copy q b' =>
      rw [hs] at h
      dsimp only at h
      split_ifs at h with hn
      obtain ⟨hr1, -⟩ := Prod.mk.inj (Option.some.inj h)
      have hq := adjSrcN_lt S _ hG i' q b' hi' hs
      refine ⟨R.treeNormSrc_eq_none A S ?_, R.treeNormSrc_eq_none A S ?_, R.treeNormAli_eq_none A S ?_⟩
      · rw [hi, R.treeNormSrcN_adj A S, hs]
        simp [hn]
      · rw [← hr1, R.treeNormSrcN_P A S hq, hn]
        rfl
      · rw [← hr1, R.treeNormAliN_P A S hq]
    | one =>
      rw [hs] at h
      obtain ⟨hr1, -⟩ := Prod.mk.inj (Option.some.inj h)
      refine ⟨R.treeNormSrc_eq_none A S ?_, R.treeNormSrc_eq_none A S (R.treeNormSrcN_lt3 A S (by omega)),
        R.treeNormAli_eq_none A S ?_⟩
      · rw [hi, R.treeNormSrcN_adj A S, hs]
      · rw [R.treeNormAliN_lt3 A S (by omega)]
        simp [← hr1]
    | free => rw [hs] at h; cases h

/-- A position whose norm source carries the flag `true` has kind `0`, a permutation label. -/
theorem treeNormSrc_perm (i : Fin (Expr.arity (R.treeNormD A m j hG))) (p : Fin (Expr.arity (Expr.comp m c)))
    (h : R.treeNormSrc A S m c j hG i = some (p, true)) : Expr.kindAt (R.treeNormD A m j hG) i = 0 := by
  rw [treeNormSrc_eq_some] at h
  rcases R.treeNormD_cases A i with h3 | ⟨i'', hi, hi''⟩ | ⟨i', hi, hi'⟩
  · rw [R.treeNormSrcN_lt3 A S h3] at h
    cases h
  · rw [hi, R.treeNormSrcN_P A S hi''] at h
    obtain ⟨p', -, hpb⟩ := Option.map_eq_some_iff.mp h
    cases (Prod.mk.inj hpb).2
  · rw [hi, R.treeNormSrcN_adj A S] at h
    cases hs : adjSrcN S (R.treePart m j).P hG i' with
    | copy q b' =>
      rw [hs] at h
      obtain ⟨p', -, hpb⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨-, rfl⟩ := Prod.mk.inj hpb
      have hka : (Expr.kindIdx (adjExpr A (R.treePart m j).P hG)).getD i' 0 =
          (Expr.kindIdx (R.treePart m j).P).getD q 0 := (srcOK_adjKinds S _ hG).1 i' q true hi' hs
      rw [R.kindAt_treeNormD_adj A i hi, hka, adjSrcN_perm S _ hG i' q hi' hs]
    | one => rw [hs] at h; cases h
    | free => rw [hs] at h; cases h

/-- A position whose norm alias carries the flag `true` has kind `0`, a permutation label. -/
theorem treeNormAli_perm (i r : Fin (Expr.arity (R.treeNormD A m j hG)))
    (h : R.treeNormAli A S m j hG i = some (r, true)) : Expr.kindAt (R.treeNormD A m j hG) i = 0 := by
  rw [treeNormAli_eq_some] at h
  rcases R.treeNormD_cases A i with h3 | ⟨i'', hi, hi''⟩ | ⟨i', hi, hi'⟩
  · exact R.kindAt_treeNormD_lt3 A i h3
  · rw [hi, R.treeNormAliN_P A S hi''] at h
    cases h
  · rw [hi, R.treeNormAliN_adj A S] at h
    cases hs : adjSrcN S (R.treePart m j).P hG i' with
    | copy q b' =>
      rw [hs] at h
      dsimp only at h
      split_ifs at h with hn
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      have hka : (Expr.kindIdx (adjExpr A (R.treePart m j).P hG)).getD i' 0 =
          (Expr.kindIdx (R.treePart m j).P).getD q 0 := (srcOK_adjKinds S _ hG).1 i' q true hi' hs
      rw [R.kindAt_treeNormD_adj A i hi, hka, adjSrcN_perm S _ hG i' q hi' hs]
    | one =>
      rw [hs] at h
      cases (Prod.mk.inj (Option.some.inj h)).2
    | free => rw [hs] at h; cases h

end Props

/-! ### The records of the doubled partial tree read on the legs -/

section Sum

variable {laws : R.Laws} {d q : ℕ} (code : R.Perms ↪ Fin d) (hr : ∀ a, R.readerCount a ≤ d)
  (CL : RecordCodeLegs R laws q) (A : R.TermAdjoints laws) (S : AdjSources A code hr)
variable {w : List (Fin R.letters)} (m : Expr R.signature [] w) (c : Expr R.signature w [])

/-- The positions read before a step are the positions copied by the partial tree, shifted past the root label. -/
theorem pre_iff_partSrcN (hm : Bend.IsFlatTreeState m) {j : ℕ} (hj : j ≤ R.treeStepCount m)
    (p : Fin (Expr.arity (Expr.comp m c))) :
    (R.rootData code hr CL m c).pre j p ↔
      ∃ p', p.val = 1 + p' ∧ ∃ i < Expr.arity (R.treePart m j).P, R.partSrcN m j i = some p' := by
  change (∃ j' < j, R.RootKeyPos m c j' p) ↔ _
  have himg := R.partImage_flat hm j hj
  constructor
  · rintro ⟨j', hj', hk⟩
    rw [R.rootKeyPos_iff_mem m c hm, R.rootKeyList_of_lt m (by omega)] at hk
    obtain ⟨p', hp', hpv⟩ := List.mem_map.mp hk
    exact ⟨p', by omega, (himg p').mp ⟨j', hj', hp'⟩⟩
  · rintro ⟨p', hpv, hex⟩
    obtain ⟨j', hj', hp'⟩ := (himg p').mpr hex
    refine ⟨j', hj', ?_⟩
    rw [R.rootKeyPos_iff_mem m c hm, R.rootKeyList_of_lt m (by omega)]
    exact List.mem_map.mpr ⟨p', hp', by omega⟩

variable {m c}

/-- The labels of the doubled partial tree at labels of `m ; c` and inner labels of the adjoint. -/
abbrev treeNormLab {j : ℕ} (hG : A.Good (R.treePart m j).P) (ℓ : Expr.Labels R.Perms R.readerCount (Expr.comp m c))
    (x : adjInner A _ hG) : Expr.Labels R.Perms R.readerCount (R.treeNormD A m j hG) :=
  (R.topLabel (R.treeNormN A m j hG) ((1 : R.Perms), (R.treePart m j).lab ℓ.2.1,
      adjLabels A _ hG ((R.treePart m j).lab ℓ.2.1) x),
    (1 : R.Perms), (1 : R.Perms), (R.treePart m j).lab ℓ.2.1, adjLabels A _ hG ((R.treePart m j).lab ℓ.2.1) x)

/-- **The doubled partial tree at the labels read before the step satisfies the conditions.** -/
theorem treeNormCond_image (hm : Bend.IsFlatTreeState m) {j : ℕ} (hj : j ≤ R.treeStepCount m)
    (hG : A.Good (R.treePart m j).P) (t : Fin (R.legArity laws CL (Expr.comp m c)) → Fin q)
    {ℓ : Expr.Labels R.Perms R.readerCount (Expr.comp m c)} (hℓ : (R.rootData code hr CL m c).labels j t = some ℓ)
    (g0 : R.Perms) (x : adjInner A _ hG) :
    (∀ i p b, R.treeNormSrc A S m c j hG i = some (p, b) → CL.termBlocks code (Expr.comp m c) p
        (R.maskCode code b (Expr.codeTuple code hr (R.treeNormD A m j hG) (g0, (1 : R.Perms), (1 : R.Perms),
          (R.treePart m j).lab ℓ.2.1, adjLabels A _ hG ((R.treePart m j).lab ℓ.2.1) x) i)) =
          some (blocksOf (CL.termWidth (Expr.comp m c)) t p)) ∧
      (∀ i r b, R.treeNormAli A S m j hG i = some (r, b) →
        Expr.codeTuple code hr (R.treeNormD A m j hG) (g0, (1 : R.Perms), (1 : R.Perms),
          (R.treePart m j).lab ℓ.2.1, adjLabels A _ hG ((R.treePart m j).lab ℓ.2.1) x) i =
          R.maskCode code b (Expr.codeTuple code hr (R.treeNormD A m j hG) (g0, (1 : R.Perms), (1 : R.Perms),
            (R.treePart m j).lab ℓ.2.1, adjLabels A _ hG ((R.treePart m j).lab ℓ.2.1) x) r)) := by
  obtain ⟨-, hblk, -⟩ := (R.rootData code hr CL m c).labels_spec hℓ
  have hspec := R.partSpec_flat code hr hm
  refine ⟨fun i p b hs => ?_, fun i r b hs => ?_⟩
  · rw [treeNormSrc_eq_some] at hs
    rcases R.treeNormD_cases A i with h3 | ⟨i'', hi, hi''⟩ | ⟨i', hi, hi'⟩
    · rw [R.treeNormSrcN_lt3 A S h3] at hs
      cases hs
    · rw [hi, R.treeNormSrcN_P A S hi''] at hs
      obtain ⟨p', hp', hpb⟩ := Option.map_eq_some_iff.mp hs
      obtain ⟨hpv, rfl⟩ := Prod.mk.inj hpb
      obtain ⟨hlt, -, hcode⟩ := hspec j i'' p' hi'' hp'
      rw [R.codeTuple_treeNormD code hr A, hi, getD_three_left _ _ _ _ _ (by rw [Expr.length_encode]; exact hi'')]
      change CL.termBlocks code (Expr.comp m c) p ((Expr.encode code hr (R.treePart m j).P
        ((R.treePart m j).lab ℓ.2.1)).getD i'' (code 1)) = _
      rw [hcode ℓ.2.1, ← R.codeTuple_comp_succ code hr ℓ hpv.symm hlt]
      exact hblk p ((R.pre_iff_partSrcN code hr CL m c hm hj p).mpr ⟨p', hpv.symm, i'', hi'', hp'⟩)
    · rw [hi, R.treeNormSrcN_adj A S] at hs
      cases hsq : adjSrcN S (R.treePart m j).P hG i' with
      | copy q' b' =>
        rw [hsq] at hs
        dsimp only at hs
        obtain ⟨p', hp', hpb⟩ := Option.map_eq_some_iff.mp hs
        obtain ⟨hpv, rfl⟩ := Prod.mk.inj hpb
        have hq := adjSrcN_lt S _ hG i' q' b' hi' hsq
        obtain ⟨hlt, -, hcode⟩ := hspec j q' p' hq hp'
        have hok := (srcOK_adjLabels S _ hG ((R.treePart m j).lab ℓ.2.1) x).1 i' q' b' hi' hsq
        rw [R.codeTuple_treeNormD code hr A, hi,
          getD_three_right' _ _ _ _ _ (Expr.length_encode code hr (R.treePart m j).P ((R.treePart m j).lab ℓ.2.1))]
        change CL.termBlocks code (Expr.comp m c) p (R.maskCode code b' ((Expr.encode code hr
          (adjExpr A (R.treePart m j).P hG) (adjLabels A _ hG ((R.treePart m j).lab ℓ.2.1) x)).getD i' (code 1))) = _
        rw [hok, R.maskCode_maskCode code, hcode ℓ.2.1, ← R.codeTuple_comp_succ code hr ℓ hpv.symm hlt]
        exact hblk p ((R.pre_iff_partSrcN code hr CL m c hm hj p).mpr ⟨p', hpv.symm, q', hq, hp'⟩)
      | one => rw [hsq] at hs; cases hs
      | free => rw [hsq] at hs; cases hs
  · rw [treeNormAli_eq_some] at hs
    rcases R.treeNormD_cases A i with h3 | ⟨i'', hi, hi''⟩ | ⟨i', hi, hi'⟩
    · rw [R.treeNormAliN_lt3 A S h3] at hs
      split_ifs at hs with h2
      obtain ⟨hr1, rfl⟩ := Prod.mk.inj (Option.some.inj hs)
      rw [R.codeTuple_treeNormD code hr A, R.codeTuple_treeNormD code hr A, h2, ← hr1]
      rfl
    · rw [hi, R.treeNormAliN_P A S hi''] at hs
      cases hs
    · rw [hi, R.treeNormAliN_adj A S] at hs
      cases hsq : adjSrcN S (R.treePart m j).P hG i' with
      | copy q' b' =>
        rw [hsq] at hs
        dsimp only at hs
        split_ifs at hs with hn
        obtain ⟨hr1, rfl⟩ := Prod.mk.inj (Option.some.inj hs)
        have hq := adjSrcN_lt S _ hG i' q' b' hi' hsq
        have hok := (srcOK_adjLabels S _ hG ((R.treePart m j).lab ℓ.2.1) x).1 i' q' b' hi' hsq
        rw [R.codeTuple_treeNormD code hr A, R.codeTuple_treeNormD code hr A, hi, ← hr1,
          getD_three_right' _ _ _ _ _ (Expr.length_encode code hr (R.treePart m j).P ((R.treePart m j).lab ℓ.2.1)),
          getD_three_left _ _ _ _ _ (by rw [Expr.length_encode]; exact hq)]
        exact hok
      | one =>
        rw [hsq] at hs
        obtain ⟨hr1, rfl⟩ := Prod.mk.inj (Option.some.inj hs)
        have hok := (srcOK_adjLabels S _ hG ((R.treePart m j).lab ℓ.2.1) x).2 i' hi' hsq
        rw [R.codeTuple_treeNormD code hr A, R.codeTuple_treeNormD code hr A, hi, ← hr1,
          getD_three_right' _ _ _ _ _ (Expr.length_encode code hr (R.treePart m j).P ((R.treePart m j).lab ℓ.2.1))]
        exact hok
      | free => rw [hsq] at hs; cases hs

open Classical in
/-- **Labels of the doubled partial tree with the identity and the comp label `1`, satisfying the conditions, with a
nonzero value of the partial tree**, are the labels read before the step and an adjoint labelling. -/
theorem treeNormCond_core (hm : Bend.IsFlatTreeState m) {j : ℕ} (hj : j ≤ R.treeStepCount m)
    (hG : A.Good (R.treePart m j).P) (hn : Nonempty (Expr.Labels R.Perms R.readerCount (Expr.comp m c)))
    (t : Fin (R.legArity laws CL (Expr.comp m c)) → Fin q) (g0 : R.Perms)
    (a : Expr.Labels R.Perms R.readerCount (R.treePart m j).P)
    (bb : Expr.Labels R.Perms R.readerCount (adjExpr A (R.treePart m j).P hG))
    (hC1 : ∀ i p b, R.treeNormSrc A S m c j hG i = some (p, b) → CL.termBlocks code (Expr.comp m c) p
        (R.maskCode code b (Expr.codeTuple code hr (R.treeNormD A m j hG) (g0, 1, 1, a, bb) i)) =
          some (blocksOf (CL.termWidth (Expr.comp m c)) t p))
    (hC2 : ∀ i r b, R.treeNormAli A S m j hG i = some (r, b) →
        Expr.codeTuple code hr (R.treeNormD A m j hG) (g0, 1, 1, a, bb) i =
          R.maskCode code b (Expr.codeTuple code hr (R.treeNormD A m j hG) (g0, 1, 1, a, bb) r))
    (hX : R.termX laws (R.treePart m j).P a ≠ 0) :
    ∃ ℓ, (R.rootData code hr CL m c).labels j t = some ℓ ∧ a = (R.treePart m j).lab ℓ.2.1 ∧
      ∃ x, bb = adjLabels A _ hG ((R.treePart m j).lab ℓ.2.1) x := by
  have hspec := R.partSpec_flat code hr hm
  have harD : Expr.arity (R.treeNormD A m j hG) =
      3 + Expr.arity (R.treePart m j).P + Expr.arity (adjExpr A (R.treePart m j).P hG) := by
    simp only [Expr.arity]
    omega
  have hA : ∀ i'' p', i'' < Expr.arity (R.treePart m j).P → R.partSrcN m j i'' = some p' →
      ∀ hp : 1 + p' < Expr.arity (Expr.comp m c),
        CL.termBlocks code (Expr.comp m c) ⟨1 + p', hp⟩ ((Expr.encode code hr (R.treePart m j).P a).getD i''
          (code 1)) = some (blocksOf (CL.termWidth (Expr.comp m c)) t ⟨1 + p', hp⟩) := by
    intro i'' p' hi hp hp1
    have h1 := hC1 ⟨3 + i'', by omega⟩ ⟨1 + p', hp1⟩ false
      (by rw [treeNormSrc_eq_some, R.treeNormSrcN_P A S hi, hp]; rfl)
    rw [R.codeTuple_treeNormD code hr A, getD_three_left _ _ _ _ _ (by rw [Expr.length_encode]; exact hi)] at h1
    exact h1
  have hd : 0 < d := (code 1).pos
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, (R.rootData code hr CL m c).labels j t = some ℓ := by
    obtain ⟨ℓt, -, hℓt⟩ := R.exists_labels_legCodes code hr CL hd (Expr.comp m c) t hn
    obtain ⟨ℓ', hℓ'⟩ := R.exists_labels_mix code hr (Expr.comp m c) ℓt (Classical.choice hn)
      fun p => ∃ p', p = 1 + p' ∧ ∃ i < Expr.arity (R.treePart m j).P, R.partSrcN m j i = some p'
    refine (R.rootData code hr CL m c).labels_isSome hn ℓ' (fun i hpre => ?_) (fun i hpre => ?_)
    · have hq := (R.pre_iff_partSrcN code hr CL m c hm hj i).mp hpre
      obtain ⟨p', hpv, i'', hi'', hp'⟩ := hq
      have e1 := hℓ' i.val
      rw [ite_eq_left ⟨p', hpv, i'', hi'', hp'⟩, R.getD_encode_eq_codeTuple code hr,
        R.getD_encode_eq_codeTuple code hr] at e1
      rw [e1]
      have h1 := hA i'' p' hi'' hp' (by rw [← hpv]; exact i.isLt)
      rw [show (⟨1 + p', by rw [← hpv]; exact i.isLt⟩ : Fin (Expr.arity (Expr.comp m c))) = i from
        Fin.ext hpv.symm] at h1
      exact hℓt i ⟨_, h1⟩
    · have e1 := hℓ' i.val
      rw [ite_eq_right fun hq => hpre ((R.pre_iff_partSrcN code hr CL m c hm hj i).mpr hq),
        R.getD_encode_eq_codeTuple code hr, R.getD_encode_eq_codeTuple code hr] at e1
      exact e1
  refine ⟨ℓ, hℓ, ?_⟩
  obtain ⟨-, hblk, -⟩ := (R.rootData code hr CL m c).labels_spec hℓ
  have ha : a = (R.treePart m j).lab ℓ.2.1 := by
    refine R.partForce_flat laws code hr hm j ℓ.2.1 a hX fun i'' p' hi hp => ?_
    obtain ⟨hlt, -, hcode⟩ := hspec j i'' p' hi hp
    have hp1 : 1 + p' < Expr.arity (Expr.comp m c) := by simp only [Expr.arity]; omega
    have h1 := hA i'' p' hi hp hp1
    have h2 := hblk ⟨1 + p', hp1⟩
      ((R.pre_iff_partSrcN code hr CL m c hm hj _).mpr ⟨p', rfl, i'', hi, hp⟩)
    rw [R.codeTuple_comp_succ code hr ℓ rfl hlt] at h2
    have h3 := CL.termBlocks_injective code (Expr.comp m c) ⟨1 + p', hp1⟩ _ _ _ h1 h2
    rw [h3, ← hcode ℓ.2.1]
  subst ha
  have hsrc : SrcOK (R.maskCode code) (code 1) (code 1) (adjSrcN S (R.treePart m j).P hG)
      (Expr.arity (adjExpr A (R.treePart m j).P hG)) (Expr.encode code hr (R.treePart m j).P
        ((R.treePart m j).lab ℓ.2.1)) (Expr.encode code hr (adjExpr A (R.treePart m j).P hG) bb) := by
    refine ⟨fun i' q' b hi' hs => ?_, fun i' hi' hs => ?_⟩
    · have hq := adjSrcN_lt S _ hG i' q' b hi' hs
      cases hpq : R.partSrcN m j q' with
      | some p' =>
        obtain ⟨hlt, -, hcode⟩ := hspec j q' p' hq hpq
        have hp1 : 1 + p' < Expr.arity (Expr.comp m c) := by simp only [Expr.arity]; omega
        have h1 := hC1 ⟨3 + Expr.arity (R.treePart m j).P + i', by omega⟩ ⟨1 + p', hp1⟩ b
          (by rw [treeNormSrc_eq_some, R.treeNormSrcN_adj A S, hs]; simp [hpq])
        rw [R.codeTuple_treeNormD code hr A, getD_three_right' _ _ _ _ _
          (Expr.length_encode code hr (R.treePart m j).P ((R.treePart m j).lab ℓ.2.1))] at h1
        have h2 := hblk ⟨1 + p', hp1⟩ ((R.pre_iff_partSrcN code hr CL m c hm hj _).mpr ⟨p', rfl, q', hq, hpq⟩)
        rw [R.codeTuple_comp_succ code hr ℓ rfl hlt] at h2
        have h3 := CL.termBlocks_injective code (Expr.comp m c) ⟨1 + p', hp1⟩ _ _ _ h1 h2
        rw [hcode ℓ.2.1, ← h3, R.maskCode_maskCode code]
      | none =>
        have h1 := hC2 ⟨3 + Expr.arity (R.treePart m j).P + i', by omega⟩ ⟨3 + q', by omega⟩ b
          (by rw [treeNormAli_eq_some, R.treeNormAliN_adj A S, hs]; simp [hpq])
        rw [R.codeTuple_treeNormD code hr A, R.codeTuple_treeNormD code hr A,
          getD_three_right' _ _ _ _ _ (Expr.length_encode code hr (R.treePart m j).P ((R.treePart m j).lab ℓ.2.1)),
          getD_three_left _ _ _ _ _ (by rw [Expr.length_encode]; exact hq)] at h1
        exact h1
    · have h1 := hC2 ⟨3 + Expr.arity (R.treePart m j).P + i', by omega⟩ ⟨1, by omega⟩ false
        (by rw [treeNormAli_eq_some, R.treeNormAliN_adj A S, hs])
      rw [R.codeTuple_treeNormD code hr A, R.codeTuple_treeNormD code hr A,
        getD_three_right' _ _ _ _ _ (Expr.length_encode code hr (R.treePart m j).P ((R.treePart m j).lab ℓ.2.1))] at h1
      exact h1
  obtain ⟨x, rfl⟩ := exists_adjLabels_of_srcOK S _ hG _ bb hsrc
  exact ⟨rfl, x, rfl⟩

open Classical in
/-- **A labelling of the doubled partial tree satisfying the conditions with a nonzero record** is the doubled partial
tree at the labels read before the step. -/
theorem treeNormCond_rec (hm : Bend.IsFlatTreeState m) {j : ℕ} (hj : j ≤ R.treeStepCount m)
    (hG : A.Good (R.treePart m j).P) (hn : Nonempty (Expr.Labels R.Perms R.readerCount (Expr.comp m c)))
    (t : Fin (R.legArity laws CL (Expr.comp m c)) → Fin q)
    (ℓD : Expr.Labels R.Perms R.readerCount (R.treeNormD A m j hG))
    (hC1 : ∀ i p b, R.treeNormSrc A S m c j hG i = some (p, b) → CL.termBlocks code (Expr.comp m c) p
        (R.maskCode code b (Expr.codeTuple code hr (R.treeNormD A m j hG) ℓD i)) =
          some (blocksOf (CL.termWidth (Expr.comp m c)) t p))
    (hC2 : ∀ i r b, R.treeNormAli A S m j hG i = some (r, b) →
        Expr.codeTuple code hr (R.treeNormD A m j hG) ℓD i =
          R.maskCode code b (Expr.codeTuple code hr (R.treeNormD A m j hG) ℓD r))
    (hrec : R.recordOf laws (R.treeNormD A m j hG) ℓD ≠ 0) :
    ∃ ℓ, (R.rootData code hr CL m c).labels j t = some ℓ ∧ ∃ x, ℓD = R.treeNormLab A hG ℓ x := by
  have harD : Expr.arity (R.treeNormD A m j hG) =
      3 + Expr.arity (R.treePart m j).P + Expr.arity (adjExpr A (R.treePart m j).P hG) := by
    simp only [Expr.arity]
    omega
  obtain ⟨g0, z, gc, a, bb⟩ := ℓD
  rw [R.recordOf_comp_id] at hrec
  split_ifs at hrec with hcz
  swap
  · exact absurd rfl hrec
  obtain ⟨htop, hz⟩ := hcz
  subst hz
  have hgc : gc = 1 := by
    have h2 := hC2 ⟨2, by omega⟩ ⟨1, by omega⟩ false (by rw [treeNormAli_eq_some]; simp [treeNormAliN])
    rw [R.codeTuple_treeNormD code hr A, R.codeTuple_treeNormD code hr A] at h2
    exact code.injective h2
  subst hgc
  have hX : R.termX laws (R.treePart m j).P a ≠ 0 := by
    intro h0
    apply hrec
    rw [R.recordOf_eq_weight laws]
    simp [R.atUnit_term_comp laws, h0]
  obtain ⟨ℓ, hℓ, rfl, x, rfl⟩ := R.treeNormCond_core code hr CL A S hm hj hG hn t g0 a bb hC1 hC2 hX
  exact ⟨ℓ, hℓ, x, by rw [← htop, mul_one]⟩

open Classical in
/-- **The records of the doubled partial tree read on the legs** are the records of the doubled partial tree at the
labels read before the step, summed over the inner labels of the adjoint; zero when the labels are not read. -/
theorem sum_treeNormD_eq (hm : Bend.IsFlatTreeState m) {j : ℕ} (hj : j ≤ R.treeStepCount m)
    (hG : A.Good (R.treePart m j).P) (hn : Nonempty (Expr.Labels R.Perms R.readerCount (Expr.comp m c)))
    (t : Fin (R.legArity laws CL (Expr.comp m c)) → Fin q) :
    (∑ ℓD : Expr.Labels R.Perms R.readerCount (R.treeNormD A m j hG),
      if (∀ i p b, R.treeNormSrc A S m c j hG i = some (p, b) → CL.termBlocks code (Expr.comp m c) p
            (R.maskCode code b (Expr.codeTuple code hr (R.treeNormD A m j hG) ℓD i)) =
              some (blocksOf (CL.termWidth (Expr.comp m c)) t p)) ∧
          (∀ i r b, R.treeNormAli A S m j hG i = some (r, b) →
            Expr.codeTuple code hr (R.treeNormD A m j hG) ℓD i =
              R.maskCode code b (Expr.codeTuple code hr (R.treeNormD A m j hG) ℓD r))
      then R.recordOf laws (R.treeNormD A m j hG) ℓD else 0) =
      match (R.rootData code hr CL m c).labels j t with
      | some ℓ => ∑ x, R.recordOf laws (R.treeNormN A m j hG) ((1 : R.Perms), (R.treePart m j).lab ℓ.2.1,
          adjLabels A _ hG ((R.treePart m j).lab ℓ.2.1) x)
      | none => 0 := by
  cases hℓ : (R.rootData code hr CL m c).labels j t with
  | none =>
    refine Finset.sum_eq_zero fun ℓD _ => ?_
    split_ifs with hc
    · by_contra hne
      obtain ⟨ℓ, hℓ', -⟩ := R.treeNormCond_rec code hr CL A S hm hj hG hn t ℓD hc.1 hc.2 hne
      rw [hℓ] at hℓ'
      cases hℓ'
    · rfl
  | some ℓ =>
    dsimp only
    rw [← Finset.sum_filter]
    have hsub : Finset.univ.image (R.treeNormLab A hG ℓ) ⊆ Finset.univ.filter fun ℓD =>
        (∀ i p b, R.treeNormSrc A S m c j hG i = some (p, b) → CL.termBlocks code (Expr.comp m c) p
            (R.maskCode code b (Expr.codeTuple code hr (R.treeNormD A m j hG) ℓD i)) =
              some (blocksOf (CL.termWidth (Expr.comp m c)) t p)) ∧
          (∀ i r b, R.treeNormAli A S m j hG i = some (r, b) →
            Expr.codeTuple code hr (R.treeNormD A m j hG) ℓD i =
              R.maskCode code b (Expr.codeTuple code hr (R.treeNormD A m j hG) ℓD r)) := by
      intro ℓD hD
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hD
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, R.treeNormCond_image code hr CL A S hm hj hG t hℓ _ x⟩
    rw [← Finset.sum_subset hsub fun ℓD hD hnot => by
      by_contra hne
      obtain ⟨ℓ', hℓ', x, hx⟩ :=
        R.treeNormCond_rec code hr CL A S hm hj hG hn t ℓD (Finset.mem_filter.mp hD).2.1
          (Finset.mem_filter.mp hD).2.2 hne
      rw [hℓ] at hℓ'
      obtain rfl := Option.some.inj hℓ'
      exact hnot (Finset.mem_image.mpr ⟨x, Finset.mem_univ _, hx.symm⟩)]
    rw [Finset.sum_image fun x _ y _ hxy => adjLabels_injective S _ hG _ (congrArg (fun z => z.2.2.2.2) hxy)]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [R.recordOf_comp_id]
    simp

end Sum

/-! ### The squared norms of the tree steps lie in the family -/

section Family

variable {laws : R.Laws} {d q : ℕ} (code : R.Perms ↪ Fin d) (hr : ∀ a, R.readerCount a ≤ d)
  (CL : RecordCodeLegs R laws q) {A : R.TermAdjoints laws} (S : AdjSources A code hr)
variable {w : List (Fin R.letters)} (m : Expr R.signature [] w) (c : Expr R.signature w [])

open Classical in
include S in
/-- **The squared norm before every step of the tree lies in the family of the code legs with zero adjoined**
(Lemmas 15.19, 15.23, 12.7 and 12.8): it is `Tr(L_h)` times the doubled record of the doubled partial tree on
the legs. -/
theorem norms_treeMLoc (hRS : R.RootScalarAt laws) (hself : R.star R.root = R.root) (hm : Bend.IsFlatTreeState m)
    (hgood : A.Good m) {j : ℕ} (hj : j < R.treeStepCount m + 1) :
    ∃ f ∈ (planarFamily R laws CL).withZero.scaled.functions (R.legArity laws CL (Expr.comp m c)),
      ∀ t, L.complexEmbedding (f t) = ((R.treeRule code hr CL m c hm).M j t).trace := by
  have hj' : j ≤ R.treeStepCount m := by omega
  have hG := R.good_treePart A hm hgood j
  have hzero : (∀ t, ((R.treeRule code hr CL m c hm).M j t).trace = 0) →
      ∃ f ∈ (planarFamily R laws CL).withZero.scaled.functions (R.legArity laws CL (Expr.comp m c)),
        ∀ t, L.complexEmbedding (f t) = ((R.treeRule code hr CL m c hm).M j t).trace :=
    fun h => ⟨0, ⟨1, one_ne_zero, 0, Or.inr rfl, (one_smul _ _).symm⟩, fun t => by
      rw [h t]; exact map_zero L.complexEmbedding⟩
  have hM : ∀ t, ((R.treeRule code hr CL m c hm).M j t).trace = ((R.rootData code hr CL m c).mLoc j t).trace :=
    fun t => rfl
  by_cases hn : Nonempty (Expr.Labels R.Perms R.readerCount (Expr.comp m c))
  · by_cases htr : R.rootMat.trace = 0
    · refine hzero fun t => ?_
      rw [hM, R.trace_mLoc_tree laws code hr CL m c hm hj' t]
      cases (R.rootData code hr CL m c).labels j t with
      | none => rfl
      | some ℓ =>
        dsimp only
        rw [R.sum_normSqL_termX A hRS hself _ hG, htr, zero_mul, map_zero]
    · obtain ⟨f, hf, hfe⟩ := exists_mem_withZero_of_doubledB code
        (maskedRecordsInFamily_planarFamily R laws CL code hr)
        (R.doubledRecordB_of_srcA code hr CL (Expr.comp m c) (R.treeNormD A m j hG) (R.treeNormSrc A S m c j hG)
          (R.treeNormAli A S m j hG) (R.treeNormSrc_kind A S hm) (R.treeNormAli_kind A S) (R.treeNormAli_own A S)
          (R.treeNormSrc_perm A S) (R.treeNormAli_perm A S) _ htr)
      refine ⟨f, hf, fun t => ?_⟩
      rw [hfe t, hM, R.trace_mLoc_tree laws code hr CL m c hm hj' t, R.sum_treeNormD_eq code hr CL A S hm hj' hG hn t]
      cases (R.rootData code hr CL m c).labels j t with
      | none => simp
      | some ℓ =>
        dsimp only
        rw [R.sum_normSqL_termX A hRS hself _ hG]
  · refine hzero fun t => ?_
    have h0 : (R.rootData code hr CL m c).labels j t = none := by
      unfold StepData.labels
      simp [hn]
    rw [hM, R.trace_mLoc_tree laws code hr CL m c hm hj' t, h0]

end Family

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
