module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.ListKernels
public import SymPlGH.Evaluation.Ordinary.Record.Strands.FibrePaths

/-!
# Labelled evaluations on lists of labels and strands

See Lemma 17.27. The labelled evaluation of a plane expression
(`lvalB`) is read on the lists of labels of the faces and on the strand coordinates of its words: the **labelled list
kernel** (`PExpr.lkval`) sums a composite over the label lists and strand lists of its middle word, splits a tensor
product at the lengths of its left factor (the middle label shared), and reads an atom at its label lists when it
keeps its outer labels (`lvalB_eq_lkval`). A family of blocks on pairs of label paths has a labelled list kernel
(`lkerL`). Transport along equalities of words and embeddings into larger sets of atoms keep the labelled list kernel
(`lkval_castP`, `lkval_embedL`); composites associate (`lkval_comp_assoc`), and a composite with an identity is the
expression (`lkval_comp_id`).

Two composites are read in closed form. A state inserted in the middle of a word, beside identities, is the state read
at the labels of its part from the common end label of that part times the composite with the part removed
(`lkval_comp_ins`); an expression applied to the back of a word sums over the label paths and strand lists of its input
word, whose first label is the label at the front of its output (`lkval_comp_back`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Evaluation.Odd.Record Strand LabelProp
open Matrix
open scoped Matrix Kronecker BigOperators

section LabelKernels

variable {n : ℕ} {A : Type} {inp out : A → List (Fin n)} {K : Type} [CommRing K] {d : ℕ} [NeZero d]
  (s : Fin n → ℕ) {Λ : Type} [Fintype Λ] [DecidableEq Λ]

/-- **The labelled list kernel of a plane expression** over atoms given by kernels on label lists and strand lists:
an atom keeps its outer labels, an identity is the indicator of equal lists, a composite sums over the label lists and
the strand lists of its middle word, a tensor product splits the lists at the lengths of its left factor, sharing the
middle label. -/
def PExpr.lkval (f : A → List Λ → List Λ → List (Fin d) → List (Fin d) → K) :
    ∀ {u v : List (Fin n)}, PExpr A inp out u v → List Λ → List (Fin d) → List Λ → List (Fin d) → K
  | _, _, .atom a => fun ql ys pl xs =>
      if ql.head? = pl.head? ∧ ql.getLast? = pl.getLast? then f a pl ql ys xs else 0
  | _, _, .id _ => fun ql ys pl xs => if ql = pl ∧ ys = xs then 1 else 0
  | _, _, .comp (v := v) e₁ e₂ => fun ql ys pl xs =>
      ∑ r : Fin (v.length + 1) → Λ, ∑ zs : Fin (strandLen s v) → Fin d,
        PExpr.lkval f e₂ ql ys (List.ofFn r) (List.ofFn zs) * PExpr.lkval f e₁ (List.ofFn r) (List.ofFn zs) pl xs
  | _, _, .tensor (u := u) (v := v) e₁ e₂ => fun ql ys pl xs =>
      PExpr.lkval f e₁ (ql.take (v.length + 1)) (ys.take (strandLen s v)) (pl.take (u.length + 1))
          (xs.take (strandLen s u)) *
        PExpr.lkval f e₂ (ql.drop v.length) (ys.drop (strandLen s v)) (pl.drop u.length) (xs.drop (strandLen s u))

/-- The listed left part of a path is the first `u.length + 1` labels of the listed path. -/
theorem ofFn_pathL (u u' : List (Fin n)) (p : Path Λ (u ++ u')) :
    List.ofFn (pathL u u' p) = (List.ofFn p).take (u.length + 1) := by
  apply List.ext_getElem
  · simp only [List.length_ofFn, List.length_take, List.length_append]; omega
  · intro i h1 h2
    simp only [List.getElem_ofFn, List.getElem_take, pathL]

/-- The listed right part of a path is the listed path with its first `u.length` labels dropped. -/
theorem ofFn_pathR (u u' : List (Fin n)) (p : Path Λ (u ++ u')) :
    List.ofFn (pathR u u' p) = (List.ofFn p).drop u.length := by
  apply List.ext_getElem
  · simp only [List.length_ofFn, List.length_drop, List.length_append]; omega
  · intro i h1 h2
    simp only [List.getElem_ofFn, List.getElem_drop, pathR]

/-- The head of a listed path is its first label. -/
theorem head?_ofFn_path {w : List (Fin n)} (p : Path Λ w) : (List.ofFn p).head? = some (p 0) := by
  rw [List.ofFn_succ]; rfl

/-- The last entry of a listed path is its last label. -/
theorem getLast?_ofFn_path {w : List (Fin n)} (p : Path Λ w) : (List.ofFn p).getLast? = some (p (Fin.last _)) := by
  rw [List.ofFn_succ', List.concat_eq_append, List.getLast?_concat]

/-- **The labelled evaluation is the labelled list kernel** read at the label lists and the strand coordinates, when
the block of every atom at two label paths is its kernel at their label lists. -/
theorem lvalB_eq_lkval
    (blk : ∀ a, Path Λ (inp a) → Path Λ (out a) →
      Matrix (WordIdx (strandDim (d := d) s) (out a)) (WordIdx (strandDim (d := d) s) (inp a)) K)
    (f : A → List Λ → List Λ → List (Fin d) → List (Fin d) → K)
    (hf : ∀ a p q y x, blk a p q y x = f a (List.ofFn p) (List.ofFn q) (toListS s (out a) y) (toListS s (inp a) x)) :
    ∀ {u v : List (Fin n)} (e : PExpr A inp out u v) (q : Path Λ v) (y : WordIdx (strandDim (d := d) s) v)
      (p : Path Λ u) (x : WordIdx (strandDim (d := d) s) u),
      lvalB blk e (q, y) (p, x) = PExpr.lkval s f e (List.ofFn q) (toListS s v y) (List.ofFn p) (toListS s u x)
  | _, _, .atom a, q, y, p, x => by
    show (if q 0 = p 0 ∧ q (Fin.last _) = p (Fin.last _) then blk a p q y x else 0) = _
    rw [hf]
    simp only [PExpr.lkval, head?_ofFn_path, getLast?_ofFn_path, Option.some.injEq]
  | _, _, .id w, q, y, p, x => by
    show (1 : Matrix (Path Λ w × WordIdx (strandDim (d := d) s) w) _ K) (q, y) (p, x) = _
    simp only [PExpr.lkval, Matrix.one_apply, Prod.mk.injEq]
    by_cases hq : q = p
    · subst hq
      by_cases hy : y = x
      · subst hy; simp
      · rw [ite_eq_right_of_eq_false _ _ (eq_false fun h => hy h.2),
          ite_eq_right_of_eq_false _ _ (eq_false fun h => hy (toListS_injective s w h.2))]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false fun h => hq h.1),
        ite_eq_right_of_eq_false _ _ (eq_false fun h => hq (List.ofFn_injective h.1))]
  | _, _, .comp (u := u) (v := v) (w := w) e₁ e₂, q, y, p, x => by
    show (lvalB blk e₂ * lvalB blk e₁) (q, y) (p, x) = _
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [PExpr.lkval]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [lvalB_eq_lkval blk f hf e₁, lvalB_eq_lkval blk f hf e₂]
    exact sum_toListS s v (fun l => PExpr.lkval s f e₂ (List.ofFn q) (toListS s w y) (List.ofFn r) l *
      PExpr.lkval s f e₁ (List.ofFn r) l (List.ofFn p) (toListS s u x))
  | _, _, .tensor (u := u) (v := v) (u' := u') (v' := v') e₁ e₂, q, y, p, x => by
    show lvalB blk e₁ (pathL v v' q, (appendEquiv (strandDim (d := d) s) v v' y).1)
        (pathL u u' p, (appendEquiv (strandDim (d := d) s) u u' x).1) *
      lvalB blk e₂ (pathR v v' q, (appendEquiv (strandDim (d := d) s) v v' y).2)
        (pathR u u' p, (appendEquiv (strandDim (d := d) s) u u' x).2) = _
    rw [lvalB_eq_lkval blk f hf e₁, lvalB_eq_lkval blk f hf e₂, ofFn_pathL, ofFn_pathL, ofFn_pathR, ofFn_pathR]
    simp only [PExpr.lkval]
    rw [toListS_append_take, toListS_append_take, toListS_append_drop, toListS_append_drop]

/-- **The labelled list kernel of a family of blocks** on pairs of label paths: the list kernel of the block at the
paths with the given label lists, and `0` at label lists of other lengths. -/
def lkerL {u v : List (Fin n)}
    (blk : Path Λ u → Path Λ v → Matrix (WordIdx (strandDim (d := d) s) v) (WordIdx (strandDim (d := d) s) u) K)
    (pl ql : List Λ) (ys xs : List (Fin d)) : K :=
  if h : pl.length = u.length + 1 ∧ ql.length = v.length + 1 then
    listKer s (blk (fun i => pl[i.1]'(by rw [h.1]; exact i.2)) (fun i => ql[i.1]'(by rw [h.2]; exact i.2))) ys xs
  else 0

/-- The labelled kernel at listed paths and strand lists is the corresponding block entry. -/
theorem lkerL_ofFn {u v : List (Fin n)}
    (blk : Path Λ u → Path Λ v → Matrix (WordIdx (strandDim (d := d) s) v) (WordIdx (strandDim (d := d) s) u) K)
    (p : Path Λ u) (q : Path Λ v) (y : WordIdx (strandDim (d := d) s) v) (x : WordIdx (strandDim (d := d) s) u) :
    lkerL s blk (List.ofFn p) (List.ofFn q) (toListS s v y) (toListS s u x) = blk p q y x := by
  unfold lkerL
  rw [dite_eq_left ⟨List.length_ofFn, List.length_ofFn⟩]
  simp only [List.getElem_ofFn]
  exact listKer_toListS s (blk p q) y x

variable {s}

/-- Casting does not change the labelled kernel. -/
theorem lkval_castP (f : A → List Λ → List Λ → List (Fin d) → List (Fin d) → K) {u u' v v' : List (Fin n)}
    (hu : u = u') (hv : v = v') (e : PExpr A inp out u v) :
    PExpr.lkval s f (castP hu hv e) = PExpr.lkval s f e := by
  subst hu; subst hv; rfl

/-- The labelled kernel of a left embedding uses the left kernels. -/
theorem lkval_embedL {B : Type} {inp' out' : B → List (Fin n)}
    (f : A ⊕ B → List Λ → List Λ → List (Fin d) → List (Fin d) → K) :
    ∀ {u v : List (Fin n)} (e : PExpr A inp out u v),
      PExpr.lkval s f (PExpr.embedL (inp' := inp') (out' := out') e) = PExpr.lkval s (fun a => f (Sum.inl a)) e
  | _, _, .atom _ => rfl
  | _, _, .id _ => rfl
  | _, _, .comp e₁ e₂ => by
    funext ql ys pl xs
    simp only [PExpr.embedL, PExpr.lkval, lkval_embedL f e₁, lkval_embedL f e₂]
  | _, _, .tensor e₁ e₂ => by
    funext ql ys pl xs
    simp only [PExpr.embedL, PExpr.lkval, lkval_embedL f e₁, lkval_embedL f e₂]

end LabelKernels

/-! ## Sums over label and strand lists -/

section Sums

variable {K : Type} [CommRing K] {α : Type} [Fintype α]

/-- A sum over the functions on `Fin (m + k)` splits into the two blocks. -/
theorem sum_ofFnL_append (m k : ℕ) (F : List α → K) :
    ∑ z : Fin (m + k) → α, F (List.ofFn z) = ∑ x : Fin m → α, ∑ y : Fin k → α, F (List.ofFn x ++ List.ofFn y) := by
  rw [← (Fin.appendEquiv m k).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  show F (List.ofFn (Fin.append x y)) = _
  rw [List.ofFn_fin_append]

/-- A sum over tuples is invariant under equality of lengths. -/
theorem sum_ofFnL_cast {m k : ℕ} (h : m = k) (F : List α → K) :
    ∑ z : Fin m → α, F (List.ofFn z) = ∑ z : Fin k → α, F (List.ofFn z) := by
  subst h; rfl

variable [DecidableEq α]

/-- A sum over the functions on `Fin m` against the indicator of one list picks that list. -/
theorem sum_ofFnL_ite (v : List α) (m : ℕ) (g : List α → K) :
    ∑ z : Fin m → α, (if List.ofFn z = v then g (List.ofFn z) else 0) = if v.length = m then g v else 0 := by
  by_cases hv : v.length = m
  · subst hv
    rw [Finset.sum_eq_single (fun j => v.get j)]
    · simp
    · intro z _ hz
      have : List.ofFn z ≠ v := fun h => hz (List.ofFn_injective (h.trans (List.ofFn_get v).symm))
      simp [this]
    · simp
  · simp only [hv, ↓reduceIte]
    refine Finset.sum_eq_zero fun z _ => ?_
    have : List.ofFn z ≠ v := fun h => hv (by rw [← h]; simp)
    simp [this]

end Sums

section Lists

variable {α : Type}

/-- `[a]` is the first entry of `l` iff `l` starts with `a`. -/
theorem singleton_eq_take_one_iff (l : List α) (a : α) : [a] = l.take 1 ↔ l.head? = some a := by
  cases l with
  | nil => simp
  | cons b l' => simp [eq_comm]

/-- Taking one past the first part of a concatenation adds the head of the second. -/
theorem take_succ_append_of_head? (L Q : List α) {k : ℕ} (hk : L.length = k) {a : α} (h : Q.head? = some a) :
    (L ++ Q).take (k + 1) = L ++ [a] := by
  subst hk
  obtain ⟨Q', rfl⟩ := List.head?_eq_some_iff.mp h
  rw [List.take_length_add_append]
  rfl

/-- Dropping all but the last entry of the first part of a concatenation. -/
theorem drop_of_getLast? (Q R : List α) {k : ℕ} (hk : Q.length = k + 1) {a : α} (h : Q.getLast? = some a) :
    (Q ++ R).drop k = a :: R := by
  obtain ⟨Q', rfl⟩ := List.getLast?_eq_some_iff.mp h
  have h' : Q'.length = k := by simp only [List.length_append, List.length_singleton] at hk; omega
  rw [List.append_assoc, List.drop_left' h']
  rfl

end Lists

/-! ## Expressions beside identities -/

section Insert

variable {n : ℕ} {A : Type} {inp out : A → List (Fin n)} {K : Type} [CommRing K] {d : ℕ} [NeZero d]
  (s : Fin n → ℕ) {Λ : Type} [Fintype Λ] [DecidableEq Λ]

/-- **A state inserted in the middle of a word** (labelled list kernels): the composite with a state beside
identities on both sides is the state read at the labels of its part from the common end label of that part, times
the composite read with the part removed; it vanishes when the end labels of the part differ. -/
theorem lkval_comp_ins (f : A → List Λ → List Λ → List (Fin d) → List (Fin d) → K) {u M M' W X W' : List (Fin n)}
    (hu : W ++ ([] ++ W') = M) (hv : W ++ (X ++ W') = M') (e : PExpr A inp out u M) (g : PExpr A inp out [] X)
    (LL XQ RL : List Λ) {lh ll : Λ} (hLL : LL.length = W.length) (hXQ : XQ.length = X.length + 1)
    (hRL : RL.length = W'.length) (hh : XQ.head? = some lh) (hl : XQ.getLast? = some ll)
    (left mid right : List (Fin d)) (hleft : left.length = strandLen s W) (hmid : mid.length = strandLen s X)
    (hright : right.length = strandLen s W') (pl : List Λ) (xs : List (Fin d)) :
    PExpr.lkval s f (.comp e (castP hu hv (.tensor (.id W) (.tensor g (.id W'))))) (LL ++ (XQ ++ RL))
        (left ++ (mid ++ right)) pl xs =
      if lh = ll then PExpr.lkval s f g XQ mid [ll] [] * PExpr.lkval s f e (LL ++ ll :: RL) (left ++ right) pl xs
      else 0 := by
  subst hu hv
  simp only [PExpr.lkval, lkval_castP, List.length_nil, zero_add, strandLen_nil, List.take_zero, List.drop_zero]
  rw [take_succ_append_of_head? LL (XQ ++ RL) hLL (by rw [List.head?_append, hh]; rfl), List.drop_left' hLL,
    List.take_left' hXQ, drop_of_getLast? XQ RL hXQ hl, List.take_left' hleft, List.drop_left' hleft,
    List.take_left' hmid, List.drop_left' hmid]
  have key : ∀ (r : Fin ((W ++ ([] ++ W')).length + 1) → Λ) (z : Fin (strandLen s (W ++ ([] ++ W'))) → Fin d),
      (if LL ++ [lh] = (List.ofFn r).take (W.length + 1) ∧ left = (List.ofFn z).take (strandLen s W) then (1 : K)
        else 0) *
        (PExpr.lkval s f g XQ mid (((List.ofFn r).drop W.length).take 1) [] *
          if ll :: RL = (List.ofFn r).drop W.length ∧ right = (List.ofFn z).drop (strandLen s W) then 1 else 0) *
        PExpr.lkval s f e (List.ofFn r) (List.ofFn z) pl xs =
      if List.ofFn z = left ++ right then
        (if List.ofFn r = LL ++ ll :: RL then
          (if lh = ll then PExpr.lkval s f g XQ mid [ll] [] * PExpr.lkval s f e (List.ofFn r) (List.ofFn z) pl xs
            else 0) else 0) else 0 := by
    intro r z
    by_cases hz : List.ofFn z = left ++ right
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hz)]
      have hz1 : left = (List.ofFn z).take (strandLen s W) := by rw [hz, List.take_left' hleft]
      have hz2 : right = (List.ofFn z).drop (strandLen s W) := by rw [hz, List.drop_left' hleft]
      by_cases hr : List.ofFn r = LL ++ ll :: RL
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hr)]
        have hr2 : ll :: RL = (List.ofFn r).drop W.length := by rw [hr, List.drop_left' hLL]
        have hr3 : ((List.ofFn r).drop W.length).take 1 = [ll] := by rw [← hr2]; rfl
        have hc3 : ll :: RL = (List.ofFn r).drop W.length ∧ right = (List.ofFn z).drop (strandLen s W) := ⟨hr2, hz2⟩
        rw [hr3, ite_eq_left_of_eq_true _ _ (eq_true hc3)]
        by_cases hlh : lh = ll
        · subst hlh
          have hr1 : LL ++ [lh] = (List.ofFn r).take (W.length + 1) ∧ left = (List.ofFn z).take (strandLen s W) := by
            refine ⟨?_, hz1⟩
            rw [hr, ← hLL, List.take_length_add_append]; rfl
          rw [ite_eq_left_of_eq_true _ _ (eq_true hr1), ite_eq_left_of_eq_true _ _ (eq_true (rfl : lh = lh))]
          ring
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hlh)]
          have hr1 : ¬ (LL ++ [lh] = (List.ofFn r).take (W.length + 1) ∧
              left = (List.ofFn z).take (strandLen s W)) := by
            rintro ⟨h1, -⟩
            rw [hr, ← hLL, List.take_length_add_append] at h1
            exact hlh (by simpa using h1)
          rw [ite_eq_right_of_eq_false _ _ (eq_false hr1)]
          ring
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hr)]
        by_cases hc : LL ++ [lh] = (List.ofFn r).take (W.length + 1) ∧ left = (List.ofFn z).take (strandLen s W)
        · have hc2 : ¬ (ll :: RL = (List.ofFn r).drop W.length ∧ right = (List.ofFn z).drop (strandLen s W)) := by
            rintro ⟨h2, -⟩
            have h3 : (List.ofFn r).take W.length = LL := by
              have e1 := congrArg (List.take W.length) hc.1
              rw [List.take_take, Nat.min_eq_left (Nat.le_succ _), List.take_left' hLL] at e1
              exact e1.symm
            exact hr (by rw [← List.take_append_drop W.length (List.ofFn r), h3, ← h2])
          rw [ite_eq_right_of_eq_false _ _ (eq_false hc2)]
          ring
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hc)]
          ring
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hz)]
      by_cases hc : LL ++ [lh] = (List.ofFn r).take (W.length + 1) ∧ left = (List.ofFn z).take (strandLen s W)
      · have hc2 : ¬ (ll :: RL = (List.ofFn r).drop W.length ∧ right = (List.ofFn z).drop (strandLen s W)) := by
          rintro ⟨-, h2⟩
          exact hz (by rw [← List.take_append_drop (strandLen s W) (List.ofFn z), ← hc.2, ← h2])
        rw [ite_eq_right_of_eq_false _ _ (eq_false hc2)]
        ring
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hc)]
        ring
  simp only [key]
  have hlz : (left ++ right).length = strandLen s (W ++ ([] ++ W')) := by
    rw [List.length_append, hleft, hright, List.nil_append, strandLen_append]
  have hlr : (LL ++ ll :: RL).length = (W ++ ([] ++ W')).length + 1 := by
    simp only [List.length_append, List.length_cons, List.nil_append, hLL, hRL]; omega
  rw [Finset.sum_congr rfl fun r _ => sum_ofFn_ite (left ++ right) _ (fun lz =>
      if List.ofFn r = LL ++ ll :: RL then
        (if lh = ll then PExpr.lkval s f g XQ mid [ll] [] * PExpr.lkval s f e (List.ofFn r) lz pl xs else 0) else 0)]
  simp only [hlz, ↓reduceIte]
  rw [sum_ofFnL_ite (LL ++ ll :: RL) _ (fun lr =>
      if lh = ll then PExpr.lkval s f g XQ mid [ll] [] * PExpr.lkval s f e lr (left ++ right) pl xs else 0),
    ite_eq_left_of_eq_true _ _ (eq_true hlr)]

/-- Four nested sums with the inner pair taken outside. -/
theorem sum_comm22 {β γ δ ε : Type} [Fintype β] [Fintype γ] [Fintype δ] [Fintype ε] (F : β → γ → δ → ε → K) :
    ∑ b, ∑ c, ∑ x, ∑ y, F b c x y = ∑ x, ∑ y, ∑ b, ∑ c, F b c x y := by
  calc ∑ b, ∑ c, ∑ x, ∑ y, F b c x y = ∑ b, ∑ x, ∑ c, ∑ y, F b c x y :=
        Finset.sum_congr rfl fun b _ => Finset.sum_comm
    _ = ∑ x, ∑ b, ∑ c, ∑ y, F b c x y := Finset.sum_comm
    _ = ∑ x, ∑ b, ∑ y, ∑ c, F b c x y :=
        Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun b _ => Finset.sum_comm
    _ = ∑ x, ∑ y, ∑ b, ∑ c, F b c x y := Finset.sum_congr rfl fun x _ => Finset.sum_comm

end Insert

end SymPlGH.Evaluation.Ordinary.TypedRecord
