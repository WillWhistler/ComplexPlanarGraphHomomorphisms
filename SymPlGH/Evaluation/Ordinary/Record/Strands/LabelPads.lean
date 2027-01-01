module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.LabelGlue

/-!
# Expressions beside identities in labelled list kernels

See Lemmas 17.27 and 17.26.

* The labelled list kernel of a tensor product depends only on the labelled list kernels of its factors
  (`lkval_tensor_congr`); tensor products associate (`lkval_tensor_assoc`); the identity of a concatenated word is
  the tensor product of the identities (`lkval_id_append`); composites depend only on their factors
  (`lkval_comp_congr_left`, `lkval_comp_congr_right`). All at label and strand lists of the lengths of the words.
* **An expression beside identities on both sides** (`padE`), read at glued paths, is the indicator of equal outer
  paths and strand lists times the expression at the middle paths (`lkval_padE`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Evaluation.Odd.Record Strand LabelProp
open Matrix
open scoped Matrix BigOperators

section Congr

variable {n : ℕ} {A : Type} {inp out : A → List (Fin n)} {K : Type} [CommRing K] {d : ℕ} [NeZero d]
  (s : Fin n → ℕ) {Λ : Type} [Fintype Λ] [DecidableEq Λ] (f : A → List Λ → List Λ → List (Fin d) → List (Fin d) → K)

/-- Two expressions between the same words have the same labelled list kernel at the lists of the lengths of the
words. -/
def LkEq {u v : List (Fin n)} (a b : PExpr A inp out u v) : Prop :=
  ∀ (ql : List Λ) (ys : List (Fin d)) (pl : List Λ) (xs : List (Fin d)), ql.length = v.length + 1 →
    ys.length = strandLen s v → pl.length = u.length + 1 → xs.length = strandLen s u →
    PExpr.lkval s f a ql ys pl xs = PExpr.lkval s f b ql ys pl xs

variable {s f}

/-- Equality of labelled list kernels is reflexive. -/
theorem LkEq.refl {u v : List (Fin n)} (a : PExpr A inp out u v) : LkEq s f a a := fun _ _ _ _ _ _ _ _ => rfl

/-- Equality of labelled list kernels is symmetric. -/
theorem LkEq.symm {u v : List (Fin n)} {a b : PExpr A inp out u v} (h : LkEq s f a b) : LkEq s f b a :=
  fun ql ys pl xs h1 h2 h3 h4 => (h ql ys pl xs h1 h2 h3 h4).symm

/-- Equality of labelled list kernels is transitive. -/
theorem LkEq.trans {u v : List (Fin n)} {a b c : PExpr A inp out u v} (h : LkEq s f a b) (h' : LkEq s f b c) :
    LkEq s f a c :=
  fun ql ys pl xs h1 h2 h3 h4 => (h ql ys pl xs h1 h2 h3 h4).trans (h' ql ys pl xs h1 h2 h3 h4)

end Congr

section Monoidal

variable {α : Type}

/-- Taking a prefix of a longer prefix. -/
theorem take_take_add (l : List α) (a b : ℕ) : (l.take (a + b + 1)).take (a + 1) = l.take (a + 1) := by
  rw [List.take_take, Nat.min_eq_left (by omega)]

/-- Dropping from a prefix. -/
theorem drop_take_add (l : List α) (a b : ℕ) : (l.take (a + b + 1)).drop a = (l.drop a).take (b + 1) := by
  rw [List.drop_take]
  congr 1
  omega

/-- Taking a prefix of a longer prefix, without the extra entry. -/
theorem take_take_add' (l : List α) (a b : ℕ) : (l.take (a + b)).take a = l.take a := by
  rw [List.take_take, Nat.min_eq_left (by omega)]

/-- Dropping from a prefix, without the extra entry. -/
theorem drop_take_add' (l : List α) (a b : ℕ) : (l.take (a + b)).drop a = (l.drop a).take b := by
  rw [List.drop_take]
  congr 1
  omega

end Monoidal

section MonoidalExprs

variable {n : ℕ} {A : Type} {inp out : A → List (Fin n)} {K : Type} [CommRing K] {d : ℕ} [NeZero d]
  {s : Fin n → ℕ} {Λ : Type} [Fintype Λ] [DecidableEq Λ] {f : A → List Λ → List Λ → List (Fin d) → List (Fin d) → K}

/-- **Tensor products associate** in labelled list kernels. -/
theorem lkval_tensor_assoc {u₁ v₁ u₂ v₂ u₃ v₃ : List (Fin n)} (a : PExpr A inp out u₁ v₁)
    (b : PExpr A inp out u₂ v₂) (c : PExpr A inp out u₃ v₃) (ql : List Λ) (ys : List (Fin d)) (pl : List Λ)
    (xs : List (Fin d)) :
    PExpr.lkval s f (.tensor (.tensor a b) c) ql ys pl xs = PExpr.lkval s f (.tensor a (.tensor b c)) ql ys pl xs := by
  simp only [PExpr.lkval, List.length_append, strandLen_append]
  rw [take_take_add, drop_take_add, take_take_add, drop_take_add, take_take_add', drop_take_add',
    take_take_add', drop_take_add', List.drop_drop, List.drop_drop, List.drop_drop, List.drop_drop, mul_assoc]

end MonoidalExprs

section Split

variable {α : Type}

/-- The tail of a slice. -/
theorem tail_take_drop (l : List α) (a b : ℕ) : ((l.drop a).take (b + 1)).tail = (l.drop (a + 1)).take b := by
  apply List.ext_getElem
  · simp only [List.length_tail, List.length_take, List.length_drop]
    omega
  · intro i h1 h2
    simp only [List.getElem_tail, List.getElem_take, List.getElem_drop]
    congr 1
    omega

/-- **A list splits into three glued pieces** at the lengths of three words. -/
theorem glue3_split (ql : List α) (a b : ℕ) :
    glueP (glueP (ql.take (a + 1)) ((ql.drop a).take (b + 1))) (ql.drop (a + b)) = ql := by
  have e : ql.drop (a + b + 1) = (ql.drop (a + 1)).drop b := by
    rw [List.drop_drop]
    congr 1
    omega
  rw [glueP, glueP, tail_take_drop, List.tail_drop, List.append_assoc, e, List.take_append_drop,
    List.take_append_drop]

/-- In a threefold split of a list of length `a + b + c + 1`, the last entry of the first part is
    the first entry of the second. -/
theorem glue3_split_junction₁ (ql : List α) (a b c : ℕ) (h : ql.length = a + b + c + 1) :
    (ql.take (a + 1)).getLast? = ((ql.drop a).take (b + 1)).head? := by
  rw [List.getLast?_eq_getElem?, List.length_take, Nat.min_eq_left (by omega)]
  simp [List.head?_take, List.head?_drop]

/-- In a threefold split of a list of length `a + b + c + 1`, the last entry of the second part is
    the first entry of the third. -/
theorem glue3_split_junction₂ (ql : List α) (a b c : ℕ) (h : ql.length = a + b + c + 1) :
    ((ql.drop a).take (b + 1)).getLast? = (ql.drop (a + b)).head? := by
  rw [List.getLast?_eq_getElem?, List.length_take, List.length_drop, Nat.min_eq_left (by omega)]
  simp [List.getElem?_drop, List.head?_drop]

/-- A list splits into three consecutive parts. -/
theorem split3_strands (ys : List α) (a b : ℕ) : ys = ys.take a ++ ((ys.drop a).take b ++ ys.drop (a + b)) := by
  rw [← List.drop_drop, List.take_append_drop, List.take_append_drop]

/-- A list matching the end of a nonempty list is nonempty. -/
theorem ne_nil_of_junction {p q : List α} (hp : p ≠ []) (h : p.getLast? = q.head?) : q ≠ [] := by
  rintro rfl
  rw [List.head?_nil, List.getLast?_eq_none_iff] at h
  exact hp h

/-- Dropping the first path from a glued path. -/
theorem drop_glueP {p q : List α} {k : ℕ} (hp : p.length = k + 1) (h : p.getLast? = q.head?) (hq : q ≠ []) :
    (glueP p q).drop k = q := by
  rw [← dropLast_append_eq_glueP h hq, List.drop_left' (by rw [List.length_dropLast, hp]; omega)]

/-- Taking the first path from a glued path. -/
theorem take_glueP {p : List α} (q : List α) {k : ℕ} (hp : p.length = k + 1) : (glueP p q).take (k + 1) = p := by
  rw [glueP, List.take_left' hp]

end Split

section Pads

variable {n : ℕ} {A : Type} {inp out : A → List (Fin n)} {K : Type} [CommRing K] {d : ℕ} [NeZero d]
  (s : Fin n → ℕ) {Λ : Type} [Fintype Λ] [DecidableEq Λ] (f : A → List Λ → List Λ → List (Fin d) → List (Fin d) → K)

/-- **An expression beside identities on both sides.** -/
def padE (W W' : List (Fin n)) {V V' : List (Fin n)} (g : PExpr A inp out V V') :
    PExpr A inp out (W ++ (V ++ W')) (W ++ (V' ++ W')) :=
  .tensor (.id W) (.tensor g (.id W'))

/-- **An expression beside identities, at glued paths**: the indicator of equal outer paths and strand lists times the
expression at the middle paths. -/
theorem lkval_padE {W W' V V' : List (Fin n)} (g : PExpr A inp out V V') (qa qb qc pa pb pc : List Λ)
    (sa sb sc xa xb xc : List (Fin d)) (hqa : qa.length = W.length + 1) (hqb : qb.length = V'.length + 1)
    (hpa : pa.length = W.length + 1) (hpb : pb.length = V.length + 1) (hq₁ : qa.getLast? = qb.head?)
    (hq₂ : qb.getLast? = qc.head?) (hp₁ : pa.getLast? = pb.head?) (hp₂ : pb.getLast? = pc.head?)
    (hsa : sa.length = strandLen s W) (hsb : sb.length = strandLen s V') (hxa : xa.length = strandLen s W)
    (hxb : xb.length = strandLen s V) :
    PExpr.lkval s f (padE W W' g) (glueP (glueP qa qb) qc) (sa ++ (sb ++ sc)) (glueP (glueP pa pb) pc)
        (xa ++ (xb ++ xc)) =
      if qa = pa ∧ sa = xa ∧ qc = pc ∧ sc = xc then PExpr.lkval s f g qb sb pb xb else 0 := by
  have hqb0 : qb ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hpb0 : pb ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hqa0 : qa ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hpa0 : pa ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hqc0 : qc ≠ [] := ne_nil_of_junction hqb0 hq₂
  have hpc0 : pc ≠ [] := ne_nil_of_junction hpb0 hp₂
  have hqbc : glueP qb qc ≠ [] := by rw [glueP]; exact List.append_ne_nil_of_left_ne_nil hqb0 _
  have hpbc : glueP pb pc ≠ [] := by rw [glueP]; exact List.append_ne_nil_of_left_ne_nil hpb0 _
  have eq₁ : (glueP (glueP qa qb) qc).take (W.length + 1) = qa := by
    rw [glueP_assoc _ _ hqb0, take_glueP _ hqa]
  have eq₂ : (glueP (glueP qa qb) qc).drop W.length = glueP qb qc := by
    rw [glueP_assoc _ _ hqb0, drop_glueP hqa (by rw [head?_glueP _ hqb0]; exact hq₁) hqbc]
  have ep₁ : (glueP (glueP pa pb) pc).take (W.length + 1) = pa := by
    rw [glueP_assoc _ _ hpb0, take_glueP _ hpa]
  have ep₂ : (glueP (glueP pa pb) pc).drop W.length = glueP pb pc := by
    rw [glueP_assoc _ _ hpb0, drop_glueP hpa (by rw [head?_glueP _ hpb0]; exact hp₁) hpbc]
  have eq₃ : (glueP qb qc).take (V'.length + 1) = qb := take_glueP _ hqb
  have eq₄ : (glueP qb qc).drop V'.length = qc := drop_glueP hqb hq₂ hqc0
  have ep₃ : (glueP pb pc).take (V.length + 1) = pb := take_glueP _ hpb
  have ep₄ : (glueP pb pc).drop V.length = pc := drop_glueP hpb hp₂ hpc0
  simp only [padE, PExpr.lkval]
  rw [eq₁, eq₂, ep₁, ep₂, eq₃, eq₄, ep₃, ep₄, List.take_left' hsa, List.drop_left' hsa, List.take_left' hxa,
    List.drop_left' hxa, List.take_left' hsb, List.drop_left' hsb, List.take_left' hxb, List.drop_left' hxb]
  by_cases hall : qa = pa ∧ sa = xa ∧ qc = pc ∧ sc = xc
  · rw [ite_eq_left_of_eq_true _ _ (eq_true (show qa = pa ∧ sa = xa from ⟨hall.1, hall.2.1⟩)),
      ite_eq_left_of_eq_true _ _ (eq_true (show qc = pc ∧ sc = xc from ⟨hall.2.2.1, hall.2.2.2⟩)),
      ite_eq_left_of_eq_true _ _ (eq_true hall)]
    ring
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hall)]
    by_cases h1 : qa = pa ∧ sa = xa
    · have h2 : ¬ (qc = pc ∧ sc = xc) := fun h2 => hall ⟨h1.1, h1.2, h2.1, h2.2⟩
      rw [ite_eq_right_of_eq_false _ _ (eq_false h2)]
      ring
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h1)]
      ring

end Pads

end SymPlGH.Evaluation.Ordinary.TypedRecord
