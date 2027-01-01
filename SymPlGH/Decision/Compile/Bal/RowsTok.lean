module

public import SymPlGH.Decision.Compile.Bal.RowsSpec

/-!
# Values of matrix expression tokens

Theorem 45.2 and Section 43: the identities of a certificate in row form are
postfix token lists over the matrices of the shape (`mres`). A token list *evaluates* to a sized flat
matrix `v` (`Ev`) when the stack machine pushes exactly `v` on every stack. Evaluation is compositional:
matrices, identities, products of matching sizes, Kronecker products, adjoints and sums of equal sizes
(`ev_mat`, `ev_id`, `ev_mul`, `ev_kron`, `ev_adj`, `ev_add`, `ev_sumTerms`), and an evaluating list is
the value of `mres` (`mres_of_ev`). So an identity of the shape between two evaluating lists, at passing
matrices, is the equality of their values on their common box (`extra_of_ev`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Decision.Compile.Bal.RowsTok

open SymPlGH.Decision.Compile

variable (mat : ℕ → FM) (rows cols : ℕ → ℕ)

/-- **A token list evaluates to the sized matrix `v`**: it pushes `v` on every stack. -/
def Ev (ts : List MTok) (v : ℕ × ℕ × FM) : Prop :=
  ∀ st, ts.foldl (mstep (fOps mat) rows cols) (some st) = some (v :: st)

variable {mat rows cols}

/-- A slot token evaluates to the matrix of the slot with its dimensions. -/
theorem ev_mat (k z : ℕ) : Ev mat rows cols [(0, k, z)] (rows k, cols k, mat k) := fun _ => rfl

/-- An identity token evaluates to the `n × n` identity. -/
theorem ev_id (n z : ℕ) : Ev mat rows cols [(1, n, z)] (n, n, fid n) := fun _ => rfl

/-- If `a` and `b` evaluate to composable matrices, `a ++ b` followed by a product token evaluates
    to the product. -/
theorem ev_mul {a b : List MTok} {r n c : ℕ} {A B : FM} (ha : Ev mat rows cols a (r, n, A))
    (hb : Ev mat rows cols b (n, c, B)) (x y : ℕ) :
    Ev mat rows cols (a ++ b ++ [(2, x, y)]) (r, c, fmul r n c A B) := by
  intro st
  rw [List.foldl_append, List.foldl_append, ha, hb]
  simp [mstep, fOps]

/-- If `a` and `b` evaluate to matrices, `a ++ b` followed by a Kronecker token evaluates to their
    Kronecker product. -/
theorem ev_kron {a b : List MTok} {r c r' c' : ℕ} {A B : FM} (ha : Ev mat rows cols a (r, c, A))
    (hb : Ev mat rows cols b (r', c', B)) (x y : ℕ) :
    Ev mat rows cols (a ++ b ++ [(3, x, y)]) (r * r', c * c', fkron r c r' c' A B) := by
  intro st
  rw [List.foldl_append, List.foldl_append, ha, hb]
  simp [mstep, fOps]

/-- If `a` evaluates to a matrix, `a` followed by an adjoint token evaluates to its conjugate
    transpose. -/
theorem ev_adj {a : List MTok} {r c : ℕ} {A : FM} (ha : Ev mat rows cols a (r, c, A)) (x y : ℕ) :
    Ev mat rows cols (a ++ [(4, x, y)]) (c, r, fadj r c A) := by
  intro st
  rw [List.foldl_append, ha]
  simp [mstep, fOps]

/-- If `a` and `b` evaluate to matrices of the same size, `a ++ b` followed by a sum token
    evaluates to their sum. -/
theorem ev_add {a b : List MTok} {r c : ℕ} {A B : FM} (ha : Ev mat rows cols a (r, c, A))
    (hb : Ev mat rows cols b (r, c, B)) (x y : ℕ) :
    Ev mat rows cols (a ++ b ++ [(5, x, y)]) (r, c, fbox r c (A + B)) := by
  intro st
  rw [List.foldl_append, List.foldl_append, ha, hb]
  simp [mstep, fOps]

/-- Evaluation of token expressions respects equality of results. -/
theorem ev_congr {ts : List MTok} {v w : ℕ × ℕ × FM} (h : Ev mat rows cols ts v) (e : v = w) :
    Ev mat rows cols ts w := e ▸ h

/-- Evaluation of token expressions respects equality of the dimensions. -/
theorem ev_sizes {ts : List MTok} {r c r' c' : ℕ} {F : FM} (h : Ev mat rows cols ts (r, c, F))
    (hr : r = r') (hc : c = c') : Ev mat rows cols ts (r', c', F) := hr ▸ hc ▸ h

/-- **An evaluating list is the value of `mres`.** -/
theorem mres_of_ev {ts : List MTok} {v : ℕ × ℕ × FM} (h : Ev mat rows cols ts v) :
    mres (fOps mat) rows cols ts = some v := by
  unfold mres
  rw [h []]

/-- A token expression evaluates to at most one result. -/
theorem ev_unique {ts : List MTok} {v w : ℕ × ℕ × FM} (h : Ev mat rows cols ts v)
    (h' : Ev mat rows cols ts w) : v = w := by
  have := (h []).symm.trans (h' [])
  simpa using this

/-- The tail of a sum of terms, added one after the other to an accumulated value. -/
theorem foldl_addTerms {r c : ℕ} {β : Type} (T : β → List MTok) (f : β → FM) {l : List β}
    (hT : ∀ x ∈ l, Ev mat rows cols (T x) (r, c, f x)) (hb : ∀ x ∈ l, Boxed r c (f x))
    {acc : FM} (hacc : Boxed r c acc) (st : List (ℕ × ℕ × FM)) :
    (l.flatMap fun x => T x ++ [((5, 0, 0) : MTok)]).foldl (mstep (fOps mat) rows cols)
      (some ((r, c, acc) :: st)) = some ((r, c, acc + (l.map f).sum) :: st) := by
  induction l generalizing acc with
  | nil => simp
  | cons x l ih =>
    rw [List.flatMap_cons, List.foldl_append, List.foldl_append,
      hT x List.mem_cons_self]
    have e : (List.foldl (mstep (fOps mat) rows cols) (some ((r, c, f x) :: (r, c, acc) :: st))
        [((5, 0, 0) : MTok)]) = some ((r, c, acc + f x) :: st) := by
      simp only [List.foldl_cons, List.foldl_nil, mstep, fOps, and_self, ite_true]
      rw [fbox_of_boxed (hacc.add (hb x List.mem_cons_self))]
    rw [e, ih (fun y hy => hT y (List.mem_cons_of_mem _ hy)) (fun y hy => hb y (List.mem_cons_of_mem _ hy))
      (hacc.add (hb x List.mem_cons_self))]
    simp [add_assoc]

/-- **A sum of terms of equal sizes evaluates to the sum of their values.** -/
theorem ev_sumTerms {r c : ℕ} {β : Type} (T : β → List MTok) (f : β → FM) {l : List β} (hl : l ≠ [])
    (hT : ∀ x ∈ l, Ev mat rows cols (T x) (r, c, f x)) (hb : ∀ x ∈ l, Boxed r c (f x)) :
    Ev mat rows cols (sumTerms (l.map T)) (r, c, (l.map f).sum) := by
  obtain ⟨x, l, rfl⟩ := List.exists_cons_of_ne_nil hl
  intro st
  simp only [List.map_cons, sumTerms, List.flatMap_map, List.foldl_append]
  rw [hT x List.mem_cons_self, foldl_addTerms T f (fun y hy => hT y (List.mem_cons_of_mem _ hy))
    (fun y hy => hb y (List.mem_cons_of_mem _ hy)) (hb x List.mem_cons_self)]
  simp

/-- **An identity of the shape between two evaluating lists** holds on the common box of the values. -/
theorem extra_of_ev {s : Shape} {A : ℕ → FM} (h : s.Extra A) {e : List MTok × List MTok}
    (he : e ∈ s.extra) {v w : ℕ × ℕ × FM} (hv : Ev (s.mat A) s.rows s.cols e.1 v)
    (hw : Ev (s.mat A) s.rows s.cols e.2 w) :
    v.1 = w.1 ∧ v.2.1 = w.2.1 ∧ fbox v.1 v.2.1 v.2.2 = fbox v.1 v.2.1 w.2.2 := by
  obtain ⟨r, c, F, G, h1, h2, h3⟩ := h e he
  rw [mres_of_ev hv] at h1
  rw [mres_of_ev hw] at h2
  cases h1; cases h2
  exact ⟨rfl, rfl, h3⟩

/-- An identity whose left side evaluates has a right side well formed of the same sizes. -/
theorem extra_right {s : Shape} {A : ℕ → FM} (h : s.Extra A) {e : List MTok × List MTok}
    (he : e ∈ s.extra) {v : ℕ × ℕ × FM} (hv : Ev (s.mat A) s.rows s.cols e.1 v) :
    ∃ G, mres (fOps (s.mat A)) s.rows s.cols e.2 = some (v.1, v.2.1, G) ∧
      fbox v.1 v.2.1 v.2.2 = fbox v.1 v.2.1 G := by
  obtain ⟨r, c, F, G, h1, h2, h3⟩ := h e he
  rw [mres_of_ev hv] at h1
  cases h1
  exact ⟨G, h2, h3⟩

end SymPlGH.Decision.Compile.Bal.RowsTok
