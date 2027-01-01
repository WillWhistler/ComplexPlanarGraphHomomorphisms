module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.LabelRotations

/-!
# Glued label paths

See Lemmas 17.27 and 17.26.

* **Two label paths of consecutive words glue at their common label** (`glueP`): the second path without its first
  label behind the first. A sum over the label paths of a concatenated word is the sum over the label paths of the
  two words with a common label at the junction, at the glued path (`sum_glueP`).
* Read at glued paths, a state inserted in the middle of a word is the state at its path, when the two ends of its
  path agree, times the composite at the glued outer paths (`lkval_comp_insP`); an expression inserted in the middle
  of a word sums over the label paths of its input word with the ends of its output path (`lkval_comp_midP`); the
  rotation by a word reads the state at the glued path in the other order (`lkval_rotWordEP`).
* The embedding of an expression into the atoms with their reflections, and a copy of an expression, keep the
  labelled list kernel (`lkval_embedR`, `lkval_copyAt`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Evaluation.Odd.Record Strand LabelProp
open Matrix
open scoped Matrix BigOperators

section Glue

variable {α : Type}

/-- **Two label paths glued at their common label**: the second path, without its first label, behind the
first. -/
def glueP (p q : List α) : List α := p ++ q.tail

/-- Gluing onto `h :: t` drops the shared head. -/
theorem glueP_cons (p : List α) (h : α) (t : List α) : glueP p (h :: t) = p ++ t := rfl

/-- The length of a glued path. -/
theorem length_glueP (p q : List α) {b : ℕ} (hq : q.length = b + 1) : (glueP p q).length = p.length + b := by
  rw [glueP, List.length_append, List.length_tail, hq, Nat.add_sub_cancel]

/-- The head of a glued path is the head of the first path. -/
theorem head?_glueP {p : List α} (q : List α) (hp : p ≠ []) : (glueP p q).head? = p.head? := by
  obtain ⟨h, t, rfl⟩ := List.exists_cons_of_ne_nil hp
  rfl

/-- The last entry of a glued path is that of the second path. -/
theorem getLast?_glueP {p q : List α} (h : p.getLast? = q.head?) : (glueP p q).getLast? = q.getLast? := by
  match q, h with
  | [], h =>
    have hp : p = [] := List.getLast?_eq_none_iff.mp h
    subst hp
    rfl
  | [c], h => simp [glueP, h]
  | c :: d :: t, _ =>
    rw [glueP, List.tail_cons, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil d t), List.getLast?_cons_cons]

/-- Gluing paths is associative. -/
theorem glueP_assoc (p : List α) {q : List α} (r : List α) (hq : q ≠ []) :
    glueP (glueP p q) r = glueP p (glueP q r) := by
  obtain ⟨h, t, rfl⟩ := List.exists_cons_of_ne_nil hq
  simp only [glueP, List.tail_cons, List.cons_append, List.append_assoc]

/-- Dropping the last entry and appending is gluing, for matching ends. -/
theorem dropLast_append_eq_glueP {p q : List α} (h : p.getLast? = q.head?) (hq : q ≠ []) :
    p.dropLast ++ q = glueP p q := by
  obtain ⟨c, t, rfl⟩ := List.exists_cons_of_ne_nil hq
  have hp : p ≠ [] := by
    rintro rfl
    simp at h
  have hc : p.getLast hp = c := by
    have e := List.getLast?_eq_some_getLast hp
    rw [h] at e
    simpa using e.symm
  rw [glueP_cons]
  conv_rhs => rw [← List.dropLast_append_getLast hp, hc]
  simp

/-- The head of `List.ofFn p` is `p 0`. -/
theorem head?_ofFn_succ {k : ℕ} (p : Fin (k + 1) → α) : (List.ofFn p).head? = some (p 0) := by
  rw [List.ofFn_succ]
  rfl

/-- The last entry of `List.ofFn p` is `p (last)`. -/
theorem getLast?_ofFn_succ {k : ℕ} (p : Fin (k + 1) → α) : (List.ofFn p).getLast? = some (p (Fin.last k)) := by
  rw [List.ofFn_succ', List.concat_eq_append, List.getLast?_concat]

/-- `List.ofFn` of `Fin.cons h t` is `h :: List.ofFn t`. -/
theorem ofFn_cons_fin {k : ℕ} (h : α) (t : Fin k → α) :
    List.ofFn (Fin.cons h t : Fin (k + 1) → α) = h :: List.ofFn t := by
  rw [List.ofFn_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]

/-- The tail of `List.ofFn q` is `List.ofFn` of the shifted function. -/
theorem tail_ofFn_succ {k : ℕ} (q : Fin (k + 1) → α) : (List.ofFn q).tail = List.ofFn fun i : Fin k => q i.succ := by
  rw [List.ofFn_succ]
  rfl

/-- The tail of `List.ofFn q ++ Y`. -/
theorem tail_ofFn_succ_append {k : ℕ} (q : Fin (k + 1) → α) (Y : List α) :
    (List.ofFn q ++ Y).tail = (List.ofFn fun i : Fin k => q i.succ) ++ Y := by
  rw [List.ofFn_succ]
  rfl

/-- `List.ofFn` of a nonempty tuple is nonempty. -/
theorem ne_nil_ofFn_succ {k : ℕ} (q : Fin (k + 1) → α) : List.ofFn q ≠ [] := by
  rw [List.ofFn_succ]
  exact List.cons_ne_nil _ _

end Glue

section GlueSums

variable {K : Type} [CommRing K] {Λ : Type} [Fintype Λ] [DecidableEq Λ]

/-- A sum over paths of length `b + 1` splits off the first label. -/
theorem sum_fun_cons (b : ℕ) (F : (Fin (b + 1) → Λ) → K) :
    ∑ q : Fin (b + 1) → Λ, F q = ∑ h : Λ, ∑ t : Fin b → Λ, F (Fin.cons h t) := by
  rw [← (Fin.consEquiv fun _ => Λ).sum_comp, Fintype.sum_prod_type]
  rfl

/-- **A sum over the label paths of a concatenated word** is the sum over the label paths of the two words with a
common label at the junction, at the glued path. -/
theorem sum_glueP (a b : ℕ) (G : List Λ → K) :
    ∑ p : Fin (a + 1) → Λ, ∑ q : Fin (b + 1) → Λ,
      (if (List.ofFn p).getLast? = (List.ofFn q).head? then G (glueP (List.ofFn p) (List.ofFn q)) else 0) =
    ∑ L : Fin (a + 1 + b) → Λ, G (List.ofFn L) := by
  rw [sum_ofFnL_append (a + 1) b G]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [sum_fun_cons]
  simp only [ofFn_cons_fin, List.head?_cons, glueP_cons, getLast?_ofFn_succ, Option.some.injEq]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.sum_ite_eq]
  simp

/-- **A sum over the label paths of a word of three parts** is the sum over the label paths of the three parts with
common labels at the two junctions, at the glued path. -/
theorem sum_glueP3 (a b c : ℕ) (G : List Λ → K) :
    ∑ L : Fin (a + b + c + 1) → Λ, G (List.ofFn L) =
      ∑ p : Fin (a + 1) → Λ, ∑ q : Fin (b + 1) → Λ, ∑ r : Fin (c + 1) → Λ,
        if p (Fin.last a) = q 0 ∧ q (Fin.last b) = r 0 then
          G (glueP (glueP (List.ofFn p) (List.ofFn q)) (List.ofFn r)) else 0 := by
  rw [sum_ofFnL_cast (show a + b + c + 1 = a + b + 1 + c by omega), ← sum_glueP (a + b) c,
    sum_ofFnL_cast (show a + b + 1 = a + 1 + b by omega) (fun Lp => ∑ r : Fin (c + 1) → Λ,
      if Lp.getLast? = (List.ofFn r).head? then G (glueP Lp (List.ofFn r)) else 0),
    ← sum_glueP a b (fun Lp => ∑ r : Fin (c + 1) → Λ,
      if Lp.getLast? = (List.ofFn r).head? then G (glueP Lp (List.ofFn r)) else 0)]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  simp only [getLast?_ofFn_succ, head?_ofFn_succ, Option.some.injEq]
  by_cases h : p (Fin.last a) = q 0
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h)]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [getLast?_glueP (by rw [getLast?_ofFn_succ, head?_ofFn_succ, h]), getLast?_ofFn_succ]
    simp only [Option.some.injEq]
    by_cases h' : q (Fin.last b) = r 0
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h'), ite_eq_left_of_eq_true _ _ (eq_true ⟨h, h'⟩)]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h'), ite_eq_right_of_eq_false _ _ (eq_false fun h'' => h' h''.2)]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h)]
    exact (Finset.sum_eq_zero fun r _ => ite_eq_right_of_eq_false _ _ (eq_false fun h'' => h h''.1)).symm

/-- A sum over the functions on `Fin (a + (b + c))` splits into the three blocks. -/
theorem sum_ofFnL_split3 {α : Type} [Fintype α] (a b c : ℕ) (G : List α → K) :
    ∑ z : Fin (a + (b + c)) → α, G (List.ofFn z) =
      ∑ x : Fin a → α, ∑ y : Fin b → α, ∑ w : Fin c → α, G (List.ofFn x ++ (List.ofFn y ++ List.ofFn w)) := by
  rw [sum_ofFnL_append a (b + c)]
  exact Finset.sum_congr rfl fun x _ => sum_ofFnL_append b c (fun l => G (List.ofFn x ++ l))

end GlueSums

section PathExprs

variable {n : ℕ} {A : Type} {inp out : A → List (Fin n)} {K : Type} [CommRing K] {d : ℕ} [NeZero d]
  (s : Fin n → ℕ) {Λ : Type} [Fintype Λ] [DecidableEq Λ]

/-- The labelled kernel of a right embedding uses the right kernels. -/
theorem lkval_embedR (f : A ⊕ A → List Λ → List Λ → List (Fin d) → List (Fin d) → K) :
    ∀ {u v : List (Fin n)} (e : PExpr A inp out u v),
      PExpr.lkval s f (PExpr.embedR e) = PExpr.lkval s (fun a => f (Sum.inl a)) e
  | _, _, .atom _ => rfl
  | _, _, .id _ => rfl
  | _, _, .comp e₁ e₂ => by
    funext ql ys pl xs
    simp only [PExpr.embedR, PExpr.lkval, lkval_embedR f e₁, lkval_embedR f e₂]
  | _, _, .tensor e₁ e₂ => by
    funext ql ys pl xs
    simp only [PExpr.embedR, PExpr.lkval, lkval_embedR f e₁, lkval_embedR f e₂]

/-- The labelled kernel of a copied expression uses the kernels of the copy. -/
theorem lkval_copyAt (b : Bool) (f : Bool × A → List Λ → List Λ → List (Fin d) → List (Fin d) → K) :
    ∀ {u v : List (Fin n)} (e : PExpr A inp out u v),
      PExpr.lkval s f (PExpr.copyAt b e) = PExpr.lkval s (fun a => f (b, a)) e
  | _, _, .atom _ => rfl
  | _, _, .id _ => rfl
  | _, _, .comp e₁ e₂ => by
    funext ql ys pl xs
    simp only [PExpr.copyAt, PExpr.lkval, lkval_copyAt b f e₁, lkval_copyAt b f e₂]
  | _, _, .tensor e₁ e₂ => by
    funext ql ys pl xs
    simp only [PExpr.copyAt, PExpr.lkval, lkval_copyAt b f e₁, lkval_copyAt b f e₂]

/-- **A state inserted in the middle of a word, at glued paths**: the composite at the glued paths of the left word,
the state and the right word is the state at its path, when the two ends of its path agree, times the composite at
the glued paths of the left and the right word. -/
theorem lkval_comp_insP (f : A → List Λ → List Λ → List (Fin d) → List (Fin d) → K) {u M M' W X W' : List (Fin n)}
    (hu : W ++ ([] ++ W') = M) (hv : W ++ (X ++ W') = M') (e : PExpr A inp out u M) (g : PExpr A inp out [] X)
    (pW pX pW' : List Λ) (hW : pW.length = W.length + 1) (hX : pX.length = X.length + 1)
    (hW' : pW'.length = W'.length + 1) (h1 : pW.getLast? = pX.head?) (h2 : pX.getLast? = pW'.head?)
    (left mid right : List (Fin d)) (hleft : left.length = strandLen s W) (hmid : mid.length = strandLen s X)
    (hright : right.length = strandLen s W') (pl : List Λ) (xs : List (Fin d)) :
    PExpr.lkval s f (.comp e (castP hu hv (.tensor (.id W) (.tensor g (.id W'))))) (glueP (glueP pW pX) pW')
        (left ++ (mid ++ right)) pl xs =
      if pX.head? = pX.getLast? then
        PExpr.lkval s f g pX mid (pX.take 1) [] * PExpr.lkval s f e (glueP pW pW') (left ++ right) pl xs
      else 0 := by
  have hpX : pX ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hpW' : pW' ≠ [] := List.ne_nil_of_length_pos (by omega)
  obtain ⟨lh, hlh⟩ : ∃ lh, pX.head? = some lh := ⟨pX.head hpX, List.head?_eq_some_head hpX⟩
  obtain ⟨ll, hll⟩ : ∃ ll, pX.getLast? = some ll := ⟨pX.getLast hpX, List.getLast?_eq_some_getLast hpX⟩
  have e1 : glueP (glueP pW pX) pW' = pW.dropLast ++ (pX ++ pW'.tail) := by
    rw [← dropLast_append_eq_glueP h1 hpX, glueP, List.append_assoc]
  rw [e1, lkval_comp_ins s f hu hv e g pW.dropLast pX pW'.tail (by rw [List.length_dropLast, hW]; omega) hX
    (by rw [List.length_tail, hW']; omega) hlh hll left mid right hleft hmid hright pl xs, hlh, hll]
  by_cases hc : lh = ll
  · subst hc
    rw [ite_eq_left_of_eq_true _ _ (eq_true rfl), ite_eq_left_of_eq_true _ _ (eq_true rfl),
      ← (singleton_eq_take_one_iff pX lh).mpr hlh]
    have hW'h : pW'.head? = some lh := by rw [← h2, hll]
    rw [List.cons_head?_tail hW'h, dropLast_append_eq_glueP (by rw [h1, hlh, hW'h]) hpW']
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hc),
      ite_eq_right_of_eq_false _ _ (eq_false fun h => hc (Option.some.inj h))]

/-- **An expression inserted in the middle of a word, at glued paths**: the composite sums over the label paths and
strand lists of the input word of the expression whose two ends are those of its output path, at the glued
paths. -/
theorem lkval_comp_midP (f : A → List Λ → List Λ → List (Fin d) → List (Fin d) → K)
    {u M M' W V V' W' : List (Fin n)} (hu : W ++ (V ++ W') = M) (hv : W ++ (V' ++ W') = M')
    (e : PExpr A inp out u M) (g : PExpr A inp out V V') (pW pG pW' : List Λ) (hW : pW.length = W.length + 1)
    (hG : pG.length = V'.length + 1) (hW' : pW'.length = W'.length + 1) (h1 : pW.getLast? = pG.head?)
    (h2 : pG.getLast? = pW'.head?) (left mid right : List (Fin d)) (hleft : left.length = strandLen s W)
    (hmid : mid.length = strandLen s V') (hright : right.length = strandLen s W') (pl : List Λ) (xs : List (Fin d)) :
    PExpr.lkval s f (.comp e (castP hu hv (.tensor (.id W) (.tensor g (.id W'))))) (glueP (glueP pW pG) pW')
        (left ++ (mid ++ right)) pl xs =
      ∑ p : Fin (V.length + 1) → Λ, ∑ z : Fin (strandLen s V) → Fin d,
        if (List.ofFn p).head? = pG.head? ∧ (List.ofFn p).getLast? = pG.getLast? then
          PExpr.lkval s f g pG mid (List.ofFn p) (List.ofFn z) *
            PExpr.lkval s f e (glueP (glueP pW (List.ofFn p)) pW') (left ++ (List.ofFn z ++ right)) pl xs
        else 0 := by
  have hpG : pG ≠ [] := List.ne_nil_of_length_pos (by omega)
  obtain ⟨lh, hlh⟩ : ∃ lh, pG.head? = some lh := ⟨pG.head hpG, List.head?_eq_some_head hpG⟩
  obtain ⟨ll, hll⟩ : ∃ ll, pG.getLast? = some ll := ⟨pG.getLast hpG, List.getLast?_eq_some_getLast hpG⟩
  have e1 : glueP (glueP pW pG) pW' = pW.dropLast ++ (pG ++ pW'.tail) := by
    rw [← dropLast_append_eq_glueP h1 hpG, glueP, List.append_assoc]
  rw [e1, lkval_comp_mid s f hu hv e g pW.dropLast pG pW'.tail (by rw [List.length_dropLast, hW]; omega) hG
    (by rw [List.length_tail, hW']; omega) hlh hll left mid right hleft hmid hright pl xs, hlh, hll]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun z _ => ?_
  by_cases hc : (List.ofFn p).head? = some lh ∧ (List.ofFn p).getLast? = some ll
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hc), ite_eq_left_of_eq_true _ _ (eq_true hc)]
    have hp : List.ofFn p ≠ [] := by
      intro h
      rw [h] at hc
      simp at hc
    have hW'h : (List.ofFn p).getLast? = pW'.head? := by rw [hc.2, ← hll, h2]
    rw [← dropLast_append_eq_glueP (by rw [h1, hlh, hc.1]) hp, glueP, List.append_assoc]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hc), ite_eq_right_of_eq_false _ _ (eq_false hc)]

end PathExprs

section PathRotations

variable {n N : ℕ} {A : Type} {inp out : A → List (Fin n)} (letter : CompiledLetter N → Fin n)
  (cup : CompiledLetter N → A) (hin : ∀ x, inp (cup x) = [])
  (hout : ∀ x, out (cup x) = [letter (CompiledLetter.dualL x), letter x])
  {K : Type} [CommRing K] {sd : ℕ} [NeZero sd] (s : Fin n → ℕ) (σ : K →+* K) {Λ : Type} [Fintype Λ]
  [DecidableEq Λ] (f : A → List Λ → List Λ → List (Fin sd) → List (Fin sd) → K)

open Classical in
/-- **A rotation by a word at glued paths**: the rotated state at the outer label `a`, at the path of the rest glued
with the path of the word, reads the state at the outer label `m₀` at the path of the word glued with the path of
the rest, when the path of the rest starts and the path of the word ends at `a`, restricted to the conditions of the
cups letter by letter at the labels of the faces of the word. -/
theorem lkval_rotWordEP (j : Fin sd → Fin sd) (P : CompiledLetter N → Λ → Λ → List (Fin sd) → Prop)
    (hj : Function.Involutive j) (hsd : ∀ x, s (letter (CompiledLetter.dualL x)) = s (letter x))
    (hcup : ∀ x (l m : Λ) (a c : List (Fin sd)), a.length = s (letter (CompiledLetter.dualL x)) →
      f (cup x) [l] [l, m, l] (a ++ c) [] = if P x l m c ∧ a.map j = c.reverse then 1 else 0)
    (w : List (CompiledLetter N)) {r : List (Fin n)}
    (E : PExpr (A ⊕ A) (inpR inp out) (outR inp out) [] (w.map letter ++ r)) (pR pW : List Λ) {m₀ : Λ}
    (er cw : List (Fin sd)) (a : Λ) (hR : pR.length = r.length + 1) (hW : pW.length = w.length + 1)
    (hRl : pR.getLast? = some m₀) (hWh : pW.head? = some m₀) (her : er.length = strandLen s r)
    (hcw : cw.length = strandLen s (w.map letter)) :
    PExpr.lkval s (kerRL σ f) (rotWordE letter cup hin hout w E) (glueP pR pW) (er ++ cw) [a] [] =
      if pR.head? = some a ∧ pW.getLast? = some a then
        (if LetterwiseAt letter s P w pW cw then 1 else 0) *
          PExpr.lkval s (kerRL σ f) E (glueP pW pR) (cw ++ er) [m₀] []
      else 0 := by
  obtain ⟨a₀, RQ, rfl⟩ : ∃ a₀ RQ, pR = a₀ :: RQ := List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos (by omega))
  obtain ⟨LQ, rfl⟩ : ∃ LQ, pW = m₀ :: LQ := ⟨pW.tail, (List.cons_head?_tail hWh).symm⟩
  rw [glueP_cons, glueP_cons, lkval_rotWordE letter cup hin hout s σ f j P hj hsd hcup w E a₀ RQ LQ er cw a
    (by simpa using hR) (by simpa using hW) hRl her hcw]
  simp only [List.head?_cons, Option.some.injEq, List.cons_append]

end PathRotations

end SymPlGH.Evaluation.Ordinary.TypedRecord
