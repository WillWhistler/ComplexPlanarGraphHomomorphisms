module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.LabelTrace

/-!
# The labelled comparison with weighted cups

See Lemmas 17.26 and 12.8.

In a gauged frame the cup of a letter need not be the pure cup: on the coordinates of type Q it carries a sign of the
bit. Here the cup kernel of a letter at the outer label `l` and the inner label `m` is the pure-cup indicator times a
weight `wt x l m c` of the letter half `c`, with `σ (wt x l m c) * wt x l m c = 1` (for instance a sign).

* **A rotation by a letter reads its cup and its own reflected cup at the same labels and the same letter half**, so
  the weights enter as `σ(wt) * wt = 1`: the rotations by a letter, by a word and at glued paths read exactly as for
  the pure cups (`lkval_rotLetterEW`, `lkval_rotWordEW`, `lkval_rotWordEPW`).
* **The four-copy comparison with weighted cups is the trace** `Tr(M_z^x M_w)` of the reduced operators of the two
  copies, with no weight left on any leg (`lkval_cmpE_traceW`, `lkval_cmpE_sum_traceW`, `sum_lkval_cmpEW`). The
  pure cups are the weight `1`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary Strand LabelProp CodeLegs
open Matrix
open scoped Matrix BigOperators

section Pairs

variable {K : Type} [CommRing K] (σ : K →+* K) {sd : ℕ} [NeZero sd] (j : Fin sd → Fin sd)

open Classical in
/-- **A weighted cup against its own reflected cup**: the pairing of the dual half with the two letter halves forces
them equal, and the weights meet as `σ(w) * w = 1`. -/
theorem cup_pair_indW (hj : Function.Involutive j) (w : List (Fin sd) → K) (X c a : List (Fin sd)) (PX Pc : Prop)
    (hPX : X = c → (PX ↔ Pc)) (e : K) (hw : σ (w c) * w c = 1) :
    (if PX ∧ a.map j = X.reverse then σ (w X) else 0) * (e * if Pc ∧ a.map j = c.reverse then w c else 0) =
      (if c.reverse.map j = a then (1 : K) else 0) *
        ((if c = X then (1 : K) else 0) * ((if Pc then 1 else 0) * e)) := by
  by_cases hX : c = X
  · have hP : c = c → (PX ↔ Pc) := fun _ => hPX hX.symm
    rw [← hX]
    have h1 : (if PX ∧ a.map j = c.reverse then σ (w c) else 0) =
        σ (w c) * (if PX ∧ a.map j = c.reverse then (1 : K) else 0) := by
      split_ifs <;> ring
    have h2 : (if Pc ∧ a.map j = c.reverse then w c else 0) =
        w c * (if Pc ∧ a.map j = c.reverse then (1 : K) else 0) := by
      split_ifs <;> ring
    rw [h1, h2, ← cup_pair_ind j hj c c a PX Pc hP e]
    linear_combination (e * (if PX ∧ a.map j = c.reverse then (1 : K) else 0) *
      (if Pc ∧ a.map j = c.reverse then (1 : K) else 0)) * hw
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hX), zero_mul, mul_zero]
    by_cases h1 : PX ∧ a.map j = X.reverse
    · have h2 : ¬ (Pc ∧ a.map j = c.reverse) := fun h2 => hX (List.reverse_injective (h2.2.symm.trans h1.2))
      rw [ite_eq_right_of_eq_false _ _ (eq_false h2), mul_zero, mul_zero]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h1), zero_mul]

end Pairs

section Rotations

variable {n N : ℕ} {A : Type} {inp out : A → List (Fin n)} (letter : CompiledLetter N → Fin n)
  (cup : CompiledLetter N → A) (hin : ∀ x, inp (cup x) = [])
  (hout : ∀ x, out (cup x) = [letter (CompiledLetter.dualL x), letter x])
  {K : Type} [CommRing K] {sd : ℕ} [NeZero sd] (s : Fin n → ℕ) (σ : K →+* K) {Λ : Type} [Fintype Λ]
  [DecidableEq Λ] (f : A → List Λ → List Λ → List (Fin sd) → List (Fin sd) → K)

open Classical in
/-- **A rotation by a letter at label lists**: the rotated state at the outer label `a`, whose first label is `a`,
reads the state at the outer label `m` (the label in front of the moved letter) with the label list `m :: Q` and the
strand list of the moved letter in front, restricted to the condition of the cup at the outer label `a` and the
inner label `m`, when the cup of every letter at every pair of labels pairs the reversed letter half with the dual
half after the involution `j`, over the condition `P` on the letter half, with a weight `wt` of the letter half
satisfying `σ(wt) * wt = 1`: the cup and its own reflected cup meet at the same labels and letter half. -/
theorem lkval_rotLetterEW (j : Fin sd → Fin sd) (P : CompiledLetter N → Λ → Λ → List (Fin sd) → Prop)
    (hj : Function.Involutive j) (hsd : ∀ x, s (letter (CompiledLetter.dualL x)) = s (letter x))
    (wt : CompiledLetter N → Λ → Λ → List (Fin sd) → K) (hwt : ∀ x l m c, σ (wt x l m c) * wt x l m c = 1)
    (hcupW : ∀ x (l m : Λ) (a c : List (Fin sd)), a.length = s (letter (CompiledLetter.dualL x)) →
      f (cup x) [l] [l, m, l] (a ++ c) [] = if P x l m c ∧ a.map j = c.reverse then wt x l m c else 0)
    (x : CompiledLetter N) {r : List (Fin n)} (E : PExpr (A ⊕ A) (inpR inp out) (outR inp out) [] (letter x :: r))
    (Q : List Λ) (b : Λ) {m : Λ} (hQ : Q.length = r.length + 1) (hm : Q.getLast? = some m)
    (er c : List (Fin sd)) (her : er.length = strandLen s r) (hc : c.length = s (letter x)) (a : Λ) :
    PExpr.lkval s (kerRL σ f) (rotLetterE letter cup hin hout x E) (Q ++ [b]) (er ++ c) [a] [] =
      if Q.head? = some a ∧ b = a then
        (if P x a m c then 1 else 0) * PExpr.lkval s (kerRL σ f) E (m :: Q) (c ++ er) [m] []
      else 0 := by
  obtain ⟨q₀, Qt, rfl⟩ : ∃ q₀ Qt, Q = q₀ :: Qt := by
    cases Q with
    | nil => simp at hQ
    | cons q₀ Qt => exact ⟨q₀, Qt, rfl⟩
  have hQt : Qt.length = r.length := by simpa using hQ
  by_cases hab : (q₀ :: Qt).head? = some a ∧ b = a
  swap
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hab)]
    by_contra hne
    obtain ⟨h1, h2⟩ := lkval_ends s (kerRL σ f) (rotLetterE letter cup hin hout x E) _ _ _ _
      (by simp [hQt]) rfl hne
    apply hab
    refine ⟨by simpa using h1, ?_⟩
    rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil b []), List.getLast?_singleton] at h2
    simpa using h2
  rw [ite_eq_left_of_eq_true _ _ (eq_true hab)]
  obtain ⟨hq, hb⟩ := hab
  have hq' : q₀ = a := by simpa using hq
  rw [hb]
  subst hq'
  have hpair : strandLen s [letter (CompiledLetter.dualL x), letter x] =
      s (letter (CompiledLetter.dualL x)) + s (letter x) := by
    rw [strandLen_cons, strandLen_cons, strandLen_nil, Nat.add_zero]
  have hzlen : ∀ z : Fin (strandLen s [letter (CompiledLetter.dualL x), letter x]) → Fin sd,
      (List.ofFn z).length = s (letter (CompiledLetter.dualL x)) + s (letter x) := fun z => by
    rw [List.length_ofFn, hpair]
  set T : List (Fin sd) → K := fun zs => σ (f (cup x) [q₀] [q₀, m, q₀] zs []) *
    (PExpr.lkval s (kerRL σ f) E (m :: q₀ :: Qt) (zs.drop (s (letter (CompiledLetter.dualL x))) ++ er) [m] [] *
      f (cup x) [q₀] [q₀, m, q₀] (zs.take (s (letter (CompiledLetter.dualL x))) ++ c) []) with hT
  unfold rotLetterE
  rw [show (q₀ :: Qt) ++ [q₀] = [q₀] ++ (Qt ++ [q₀]) from rfl, show er ++ c = [] ++ (er ++ c) from rfl,
    lkval_comp_front s (kerRL σ f) _ _ _ _ [q₀] (Qt ++ [q₀]) (ll := q₀) rfl (by simp [hQt]) rfl [] (er ++ c) rfl
      (by rw [List.length_append, her, hc, strandLen_append, strandLen_cons, strandLen_nil, Nat.add_zero]) [q₀] []]
  calc _ = ∑ z : Fin (strandLen s [letter (CompiledLetter.dualL x), letter x]) → Fin sd,
        ∑ p : Fin ([letter (CompiledLetter.dualL x), letter x].length + 1) → Λ,
          (if List.ofFn p = [q₀, m, q₀] then T (List.ofFn z) else 0) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun p _ => ?_
        obtain ⟨p0, p1, p2, hp⟩ := exists_three_of_length (show (List.ofFn p).length = 3 by simp)
        rw [hp, lkval_letterCapE]
        by_cases h2 : p2 = q₀
        · subst h2
          rw [show [p0, p1, p2] ++ (Qt ++ [p2]) = [p0] ++ ((p1 :: p2 :: Qt) ++ [p2]) from rfl,
            lkval_rot_inner letter cup hin hout s σ f x E _ _ p0 p2 (p1 :: p2 :: Qt) (lh := p1) (ll := m)
              (by simp [hQt]) rfl (by rw [List.getLast?_cons_cons]; exact hm) er c (List.ofFn z) her hc (hzlen z) p2]
          by_cases h0 : p0 = p2
          · subst h0
            by_cases h1 : p1 = m
            · subst h1
              simp only [List.getLast?_cons_cons, List.getLast?_singleton, and_self, ↓reduceIte, hT]
            · have hne : ¬ ([p0, p1, p0] = [p0, m, p0]) := by simpa using h1
              rw [ite_eq_right_of_eq_false _ _ (eq_false hne), ite_eq_right_of_eq_false _ _ (eq_false h1)]
              simp
          · have hne : ¬ ([p0, p1, p2] = [p2, m, p2]) := by simp [h0]
            have hc0 : ¬ (p2 = p0 ∧ p2 = p2) := fun h => h0 h.1.symm
            rw [ite_eq_right_of_eq_false _ _ (eq_false hne), ite_eq_right_of_eq_false _ _ (eq_false hc0)]
            simp
        · have hne : ¬ ([p0, p1, p2] = [q₀, m, q₀]) := by simp [h2]
          have hl : ¬ ([p0, p1, p2].getLast? = some q₀) := by simpa using h2
          rw [ite_eq_right_of_eq_false _ _ (eq_false hne), ite_eq_right_of_eq_false _ _ (eq_false hl)]
    _ = ∑ z : Fin (strandLen s [letter (CompiledLetter.dualL x), letter x]) → Fin sd, T (List.ofFn z) := by
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [sum_ofFnL_ite [q₀, m, q₀] _ (fun _ => T (List.ofFn z))]
        exact ite_eq_left_of_eq_true _ _ (eq_true rfl)
    _ = ∑ cA : Fin (s (letter (CompiledLetter.dualL x))) → Fin sd, ∑ eX : Fin (s (letter x)) → Fin sd,
          T (List.ofFn cA ++ List.ofFn eX) := by
        rw [sum_ofFnL_cast hpair T, sum_ofFnL_append]
    _ = _ := by
        have key : ∀ (cA : Fin (s (letter (CompiledLetter.dualL x))) → Fin sd) (eX : Fin (s (letter x)) → Fin sd),
            T (List.ofFn cA ++ List.ofFn eX) =
              (if c.reverse.map j = List.ofFn cA then (1 : K) else 0) * ((if c = List.ofFn eX then (1 : K) else 0) *
                ((if P x q₀ m c then 1 else 0) *
                  PExpr.lkval s (kerRL σ f) E (m :: q₀ :: Qt) (List.ofFn eX ++ er) [m] [])) := fun cA eX => by
          simp only [hT]
          rw [List.take_left' List.length_ofFn, List.drop_left' List.length_ofFn, hcupW x q₀ m _ _ List.length_ofFn,
            hcupW x q₀ m _ _ List.length_ofFn, apply_ite σ, map_zero]
          exact cup_pair_indW σ j hj (wt x q₀ m) (List.ofFn eX) c (List.ofFn cA)
            (P x q₀ m (List.ofFn eX)) (P x q₀ m c) (fun h => by rw [h]) _ (hwt x q₀ m c)
        simp only [key, ← Finset.mul_sum]
        rw [sum_ofFn_ind _ (c.reverse.map j) (by rw [List.length_map, List.length_reverse, hc, hsd]) (fun _ =>
            ∑ eX : Fin (s (letter x)) → Fin sd, (if c = List.ofFn eX then (1 : K) else 0) *
              ((if P x q₀ m c then 1 else 0) *
                PExpr.lkval s (kerRL σ f) E (m :: q₀ :: Qt) (List.ofFn eX ++ er) [m] [])),
          sum_ofFn_ind _ c hc (fun l => (if P x q₀ m c then 1 else 0) *
            PExpr.lkval s (kerRL σ f) E (m :: q₀ :: Qt) (l ++ er) [m] [])]
open Classical in
/-- **A rotation by a word at label lists**: the rotated state at the outer label `a`, whose first label is `a`,
reads the state at the outer label `m₀` (the label in front of the word in the state, the last label of the rest of
the rotated state) with the labels `LQ` of the letters of the word in front of the labels `RQ` of the rest and the
strand list of the word in front, restricted to the conditions of the cups letter by letter at the labels of the
faces of the word in the state, for weighted cups with `σ(wt) * wt = 1`. -/
theorem lkval_rotWordEW (j : Fin sd → Fin sd) (P : CompiledLetter N → Λ → Λ → List (Fin sd) → Prop)
    (hj : Function.Involutive j) (hsd : ∀ x, s (letter (CompiledLetter.dualL x)) = s (letter x))
    (wt : CompiledLetter N → Λ → Λ → List (Fin sd) → K) (hwt : ∀ x l m c, σ (wt x l m c) * wt x l m c = 1)
    (hcupW : ∀ x (l m : Λ) (a c : List (Fin sd)), a.length = s (letter (CompiledLetter.dualL x)) →
      f (cup x) [l] [l, m, l] (a ++ c) [] = if P x l m c ∧ a.map j = c.reverse then wt x l m c else 0) :
    ∀ (l : List (CompiledLetter N)) {r : List (Fin n)}
      (E : PExpr (A ⊕ A) (inpR inp out) (outR inp out) [] (l.map letter ++ r)) (a₀ : Λ) (RQ LQ : List Λ) {m₀ : Λ}
      (er cl : List (Fin sd)) (a : Λ), RQ.length = r.length → LQ.length = l.length →
      (a₀ :: RQ).getLast? = some m₀ → er.length = strandLen s r → cl.length = strandLen s (l.map letter) →
      PExpr.lkval s (kerRL σ f) (rotWordE letter cup hin hout l E) ((a₀ :: RQ) ++ LQ) (er ++ cl) [a] [] =
        if a₀ = a ∧ (m₀ :: LQ).getLast? = some a then
          (if LetterwiseAt letter s P l (m₀ :: LQ) cl then 1 else 0) *
            PExpr.lkval s (kerRL σ f) E (m₀ :: (LQ ++ RQ)) (cl ++ er) [m₀] []
        else 0
  | [], r, E, a₀, RQ, LQ, m₀, er, cl, a, h_rq, h_lq, hm₀, her, hcl => by
    have hLQ' : LQ = [] := List.eq_nil_of_length_eq_zero h_lq
    have hcl' : cl = [] := List.eq_nil_of_length_eq_zero (by rw [hcl]; rfl)
    subst hLQ' hcl'
    have h0 : LetterwiseAt letter s P [] [m₀] ([] : List (Fin sd)) := rfl
    simp only [rotWordE, lkval_castP, List.append_nil, List.nil_append]
    rw [ite_eq_left_of_eq_true _ _ (eq_true h0), one_mul]
    by_cases hc : a₀ = a ∧ [m₀].getLast? = some a
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hc)]
      obtain ⟨h1, h2⟩ := hc
      have h2' : m₀ = a := by simpa using h2
      rw [h1, h2']
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hc)]
      by_contra hne
      obtain ⟨h1, h2⟩ := lkval_ends s (kerRL σ f) E _ _ _ _ (by simp [h_rq]) rfl hne
      apply hc
      refine ⟨by simpa using h1, ?_⟩
      rw [hm₀] at h2
      simpa using h2
  | x :: l, r, E, a₀, RQ, LQ, m₀, er, cl, a, h_rq, h_lq, hm₀, her, hcl => by
    obtain ⟨p₁, LQ', rfl⟩ : ∃ p₁ LQ', LQ = p₁ :: LQ' := by
      cases LQ with
      | nil => simp at h_lq
      | cons p₁ LQ' => exact ⟨p₁, LQ', rfl⟩
    have hLQ' : LQ'.length = l.length := by simpa using h_lq
    have hl : strandLen s ((x :: l).map letter) = s (letter x) + strandLen s (l.map letter) := by
      rw [List.map_cons, strandLen_cons]
    rw [hl] at hcl
    simp only [rotWordE, lkval_castP]
    have e1 : (a₀ :: RQ) ++ p₁ :: LQ' = (a₀ :: (RQ ++ [p₁])) ++ LQ' := by simp
    have e2 : er ++ cl = (er ++ cl.take (s (letter x))) ++ cl.drop (s (letter x)) := by
      rw [List.append_assoc, List.take_append_drop]
    rw [e1, e2, lkval_rotWordEW j P hj hsd wt hwt hcupW l _ a₀ (RQ ++ [p₁]) LQ' (m₀ := p₁) _ _ a
      (by rw [List.length_append, List.length_append, h_rq]; rfl) hLQ'
      (by rw [← List.cons_append, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil p₁ []), List.getLast?_singleton])
      (by rw [List.length_append, List.length_take, her, strandLen_append, strandLen_cons, strandLen_nil]; omega)
      (by rw [List.length_drop]; omega), List.getLast?_cons_cons]
    by_cases hc : a₀ = a ∧ (p₁ :: LQ').getLast? = some a
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hc), ite_eq_left_of_eq_true _ _ (eq_true hc), lkval_castP]
      have hQl : (p₁ :: (LQ' ++ RQ)).getLast? = some m₀ :=
        getLast?_append_of_ends (X := p₁ :: LQ') (Y := RQ) (List.cons_ne_nil _ _)
          (by rw [List.getLast?_cons_cons]; exact hc.2) (by rw [← hc.1]; exact hm₀)
      rw [show p₁ :: (LQ' ++ (RQ ++ [p₁])) = (p₁ :: (LQ' ++ RQ)) ++ [p₁] by simp,
        show cl.drop (s (letter x)) ++ (er ++ cl.take (s (letter x))) =
          (cl.drop (s (letter x)) ++ er) ++ cl.take (s (letter x)) by simp,
        lkval_rotLetterEW letter cup hin hout s σ f j P hj hsd wt hwt hcupW x _ (p₁ :: (LQ' ++ RQ)) p₁
          (by simp [hLQ', h_rq]) hQl _ _ (by rw [List.length_append, List.length_drop, her, strandLen_append]; omega)
          (by rw [List.length_take]; omega) p₁,
        ite_eq_left_of_eq_true _ _ (eq_true (show (p₁ :: (LQ' ++ RQ)).head? = some p₁ ∧ p₁ = p₁ from ⟨rfl, rfl⟩)),
        lkval_castP, ← List.append_assoc, List.take_append_drop,
        List.cons_append]
      simp only [LetterwiseAt]
      by_cases h1 : P x p₁ m₀ (cl.take (s (letter x))) <;>
        by_cases h2 : LetterwiseAt letter s P l (p₁ :: LQ') (cl.drop (s (letter x))) <;> simp [h1, h2]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hc), ite_eq_right_of_eq_false _ _ (eq_false hc)]

open Classical in
/-- **A rotation by a word at glued paths**: the rotated state at the outer label `a`, at the path of the rest glued
with the path of the word, reads the state at the outer label `m₀` at the path of the word glued with the path of
the rest, when the path of the rest starts and the path of the word ends at `a`, restricted to the conditions of the
cups letter by letter at the labels of the faces of the word, for weighted cups with `σ(wt) * wt = 1`. -/
theorem lkval_rotWordEPW (j : Fin sd → Fin sd) (P : CompiledLetter N → Λ → Λ → List (Fin sd) → Prop)
    (hj : Function.Involutive j) (hsd : ∀ x, s (letter (CompiledLetter.dualL x)) = s (letter x))
    (wt : CompiledLetter N → Λ → Λ → List (Fin sd) → K) (hwt : ∀ x l m c, σ (wt x l m c) * wt x l m c = 1)
    (hcupW : ∀ x (l m : Λ) (a c : List (Fin sd)), a.length = s (letter (CompiledLetter.dualL x)) →
      f (cup x) [l] [l, m, l] (a ++ c) [] = if P x l m c ∧ a.map j = c.reverse then wt x l m c else 0)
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
  rw [glueP_cons, glueP_cons, lkval_rotWordEW letter cup hin hout s σ f j P hj hsd wt hwt hcupW w E a₀ RQ LQ er cw a
    (by simpa using hR) (by simpa using hW) hRl her hcw]
  simp only [List.head?_cons, Option.some.injEq, List.cons_append]

end Rotations

namespace Ribbon

section Trace

variable {N : ℕ} {W : Type} {L : PlanarCounting.Statement.ExactFieldPresentation} {T : TypedRecordTables L}
  (ρ : CompiledRoles T N W) {K : Type} [CommRing K] {sd : ℕ} [NeZero sd] (s : Fin T.letters → ℕ) (σ : K →+* K)
  {Λ : Type} [Fintype Λ] [DecidableEq Λ]
  (f : CmpAtom T N → List Λ → List Λ → List (Fin sd) → List (Fin sd) → K) (j : Fin sd → Fin sd)
  (P : CompiledLetter N → Λ → Λ → List (Fin sd) → Prop)

open Classical in
/-- **The four-copy comparison at the exterior label `x` is the trace of the reduced operators** `Tr(M_z^x M_w)`:
the reduced operator of the first copy on `U` at the exterior label `x`, and the reduced operator of the second copy
on `U` over all exteriors, when the cups of the rotations are weighted pure cups at the labels of their faces (a
condition `P` on the letter half at the outer and the inner label, the involution `j` on the dual half, and a weight
`wt` of the letter half with `σ(wt) * wt = 1`), and the second copy vanishes off these conditions on the letters of
`L U`. No weight remains on the legs of `U`. -/
theorem lkval_cmpE_traceW (hσ : ∀ z, σ (σ z) = z) (hj : Function.Involutive j)
    (hsd : ∀ x, s (ρ.letter (CompiledLetter.dualL x)) = s (ρ.letter x))
    (wt : CompiledLetter N → Λ → Λ → List (Fin sd) → K) (hwt : ∀ x l m c, σ (wt x l m c) * wt x l m c = 1)
    (hcupW : ∀ x (l m : Λ) (a c : List (Fin sd)), a.length = s (ρ.letter (CompiledLetter.dualL x)) →
      f (cmpCup x) [l] [l, m, l] (a ++ c) [] = if P x l m c ∧ a.map j = c.reverse then wt x l m c else 0)
    (l u r : List (CompiledLetter N)) (Q : PExpr (BentAtom T N) inpB (outB ρ) [] ((l ++ u ++ r).map ρ.letter))
    (hsupp : ∀ (pl : Fin ((l.map ρ.letter).length + 1) → Λ) (pu : Fin ((u.map ρ.letter).length + 1) → Λ)
      (pr : Fin ((r.map ρ.letter).length + 1) → Λ) (cl : Fin (strandLen s (l.map ρ.letter)) → Fin sd)
      (cu : Fin (strandLen s (u.map ρ.letter)) → Fin sd) (cr : Fin (strandLen s (r.map ρ.letter)) → Fin sd) (y : Λ),
      PExpr.lkval s (fun a => f (true, a)) Q (glueP (glueP (List.ofFn pl) (List.ofFn pu)) (List.ofFn pr))
        (List.ofFn cl ++ (List.ofFn cu ++ List.ofFn cr)) [y] [] ≠ 0 →
      LetterwiseAt ρ.letter s P (l ++ u) (glueP (List.ofFn pl) (List.ofFn pu)) (List.ofFn cl ++ List.ofFn cu))
    (x : Λ) :
    PExpr.lkval s (kerRL σ f) (cmpE ρ l u r Q) [x] [] [x] [] =
      (redOpK σ (stateCoefAt s (fun a => f (false, a)) Q (l.map ρ.letter) (u.map ρ.letter) (r.map ρ.letter) x) *
        redOpK σ (stateCoefAll s (fun a => f (true, a)) Q (l.map ρ.letter) (u.map ρ.letter)
          (r.map ρ.letter))).trace := by
  set cF := stateCoefAt s (fun a => f (false, a)) Q (l.map ρ.letter) (u.map ρ.letter) (r.map ρ.letter) x with hcF
  set cT := stateCoefAll s (fun a => f (true, a)) Q (l.map ρ.letter) (u.map ρ.letter) (r.map ρ.letter) with hcT
  have hR : (redOpK σ cF * redOpK σ cT).trace =
      ∑ l1, ∑ ue, ∑ r1, σ (cF (l1, ue, r1)) * ∑ ud, redOpK σ cT ue ud * cF (l1, ud, r1) := by
    have hMF : ∀ b b', redOpK σ cF b b' = ∑ a, ∑ c, cF (a, b, c) * σ (cF (a, b', c)) := fun _ _ => rfl
    rw [Matrix.trace_mul_comm]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, hMF, Finset.mul_sum]
    symm
    calc ∑ l1, ∑ ue, ∑ r1, ∑ ud, σ (cF (l1, ue, r1)) * (redOpK σ cT ue ud * cF (l1, ud, r1))
        = ∑ ue, ∑ l1, ∑ r1, ∑ ud, σ (cF (l1, ue, r1)) * (redOpK σ cT ue ud * cF (l1, ud, r1)) :=
          Finset.sum_comm
      _ = ∑ ue, ∑ l1, ∑ ud, ∑ r1, σ (cF (l1, ue, r1)) * (redOpK σ cT ue ud * cF (l1, ud, r1)) :=
          Finset.sum_congr rfl fun ue _ => Finset.sum_congr rfl fun l1 _ => Finset.sum_comm
      _ = ∑ ue, ∑ ud, ∑ l1, ∑ r1, σ (cF (l1, ue, r1)) * (redOpK σ cT ue ud * cF (l1, ud, r1)) :=
          Finset.sum_congr rfl fun ue _ => Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun ue _ => Finset.sum_congr rfl fun ud _ =>
            Finset.sum_congr rfl fun l1 _ => Finset.sum_congr rfl fun r1 _ => ?_
          ring
  have hA : ∀ l1 ue r1, ∑ ud, redOpK σ cT ue ud * cF (l1, ud, r1) =
      ∑ pr2, ∑ pl2, ∑ pu_d, ∑ er, ∑ el, ∑ du,
        cT ((pl2, el), ue, (pr2, er)) * σ (cT ((pl2, el), (pu_d, du), (pr2, er))) * cF (l1, (pu_d, du), r1) := by
    intro l1 ue r1
    have hMT : ∀ b b', redOpK σ cT b b' = ∑ a, ∑ c, cT (a, b, c) * σ (cT (a, b', c)) := fun _ _ => rfl
    simp only [hMT, Finset.sum_mul]
    rw [sum_rev3_comm (fun ud l2 r2 => cT (l2, ue, r2) * σ (cT (l2, ud, r2)) * cF (l1, ud, r1))]
    exact sum_pairs3 (fun r2 l2 ud => cT (l2, ue, r2) * σ (cT (l2, ud, r2)) * cF (l1, ud, r1))
  rw [hR, sum_pairs3 (fun l1 ue r1 => σ (cF (l1, ue, r1)) * ∑ ud, redOpK σ cT ue ud * cF (l1, ud, r1))]
  rw [cmpE, lkval_four s σ f hσ List.map_append _ _ _ _ _ _ _ x]
  rw [lkval_embedR_copyAt s σ f false Q]
  refine Finset.sum_congr rfl fun pl1 _ => Finset.sum_congr rfl fun pu_e _ => Finset.sum_congr rfl fun pr1 _ =>
    Finset.sum_congr rfl fun dl _ => Finset.sum_congr rfl fun eu _ => Finset.sum_congr rfl fun dr _ => ?_
  rw [hA]
  by_cases hj1 : pl1 (Fin.last _) = pu_e 0 ∧ pu_e (Fin.last _) = pr1 0
  swap
  · have hcF0 : cF ((pl1, dl), (pu_e, eu), (pr1, dr)) = 0 := by
      rw [hcF, stateCoefAt_apply, ite_eq_right_of_eq_false _ _ (eq_false hj1)]
    rw [ite_eq_right_of_eq_false _ _ (eq_false hj1), hcF0, map_zero, zero_mul]
  have hcFe : cF ((pl1, dl), (pu_e, eu), (pr1, dr)) = PExpr.lkval s (fun a => f (false, a)) Q
      (glueP (glueP (List.ofFn pl1) (List.ofFn pu_e)) (List.ofFn pr1)) (List.ofFn dl ++ (List.ofFn eu ++ List.ofFn dr))
      [x] [] := by
    rw [hcF, stateCoefAt_apply, ite_eq_left_of_eq_true _ _ (eq_true hj1)]
  rw [ite_eq_left_of_eq_true _ _ (eq_true hj1), hcFe]
  apply congrArg (HMul.hMul _)
  refine Finset.sum_congr rfl fun pr2 _ => Finset.sum_congr rfl fun pl2 _ => Finset.sum_congr rfl fun pu_d _ =>
    Finset.sum_congr rfl fun er _ => Finset.sum_congr rfl fun el _ => Finset.sum_congr rfl fun du _ => ?_
  rw [hcT, hcF, stateCoefAll_apply, stateCoefAll_apply, stateCoefAt_apply]
  by_cases hC : ((pr2 (Fin.last _) = pl2 0 ∧ pl2 (Fin.last _) = pu_d 0) ∧ pr2 0 = pu_e (Fin.last _) ∧
      pu_d (Fin.last _) = pu_e (Fin.last _)) ∧ pu_e 0 = pl2 (Fin.last _)
  · obtain ⟨⟨⟨c1, c2⟩, c3, c4⟩, c5⟩ := hC
    rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨⟨c1, c2⟩, c3, c4⟩), ite_eq_left_of_eq_true _ _ (eq_true c5),
      ite_eq_left_of_eq_true _ _ (eq_true (show pl2 (Fin.last _) = pu_e 0 ∧ pu_e (Fin.last _) = pr2 0 from
        ⟨c5.symm, c3.symm⟩)),
      ite_eq_left_of_eq_true _ _ (eq_true (show pl2 (Fin.last _) = pu_d 0 ∧ pu_d (Fin.last _) = pr2 0 from
        ⟨c2, c4.trans c3.symm⟩)),
      ite_eq_left_of_eq_true _ _ (eq_true (show pl1 (Fin.last _) = pu_d 0 ∧ pu_d (Fin.last _) = pr1 0 from
        ⟨hj1.1.trans (c5.trans c2), c4.trans hj1.2⟩))]
    rw [glueP_assoc (List.ofFn pr2) (List.ofFn pu_d) (ne_nil_ofFn_succ pl2),
      lkval_rotWordEPW ρ.letter cmpCup (fun _ => rfl) (fun _ => rfl) s σ f j P hj hsd wt hwt hcupW (l ++ u) _
        (List.ofFn pr2) (glueP (List.ofFn pl2) (List.ofFn pu_d)) (m₀ := pr2 (Fin.last _)) (List.ofFn er)
        (List.ofFn el ++ List.ofFn du) (pu_e (Fin.last _)) List.length_ofFn
        (by rw [length_glueP _ _ List.length_ofFn, List.length_ofFn]; simp only [List.length_map, List.length_append];
            omega)
        (getLast?_ofFn_succ pr2) (by rw [head?_glueP _ (ne_nil_ofFn_succ pl2), head?_ofFn_succ, c1]) List.length_ofFn
        (by rw [List.length_append, List.length_ofFn, List.length_ofFn, List.map_append, strandLen_append]),
      ite_eq_left_of_eq_true _ _ (eq_true (show (List.ofFn pr2).head? = some (pu_e (Fin.last _)) ∧
        (glueP (List.ofFn pl2) (List.ofFn pu_d)).getLast? = some (pu_e (Fin.last _)) from
        ⟨by rw [head?_ofFn_succ, c3],
          by rw [getLast?_glueP (by rw [getLast?_ofFn_succ, head?_ofFn_succ, c2]), getLast?_ofFn_succ, c4]⟩)),
      ← List.append_assoc (List.ofFn eu) (List.ofFn er) (List.ofFn el),
      lkval_rotWordEPW ρ.letter cmpCup (fun _ => rfl) (fun _ => rfl) s σ f j P hj hsd wt hwt hcupW l _
        (glueP (List.ofFn pu_e) (List.ofFn pr2)) (List.ofFn pl2) (m₀ := pr2 (Fin.last _))
        (List.ofFn eu ++ List.ofFn er) (List.ofFn el) (pu_e 0)
        (by rw [length_glueP _ _ List.length_ofFn, List.length_ofFn, List.length_append]; omega)
        (by simp only [List.length_ofFn, List.length_map])
        (by rw [getLast?_glueP (by rw [getLast?_ofFn_succ, head?_ofFn_succ, c3]), getLast?_ofFn_succ])
        (by rw [head?_ofFn_succ, c1])
        (by rw [List.length_append, List.length_ofFn, List.length_ofFn, strandLen_append]) List.length_ofFn,
      ite_eq_left_of_eq_true _ _ (eq_true (show (glueP (List.ofFn pu_e) (List.ofFn pr2)).head? = some (pu_e 0) ∧
        (List.ofFn pl2).getLast? = some (pu_e 0) from
        ⟨by rw [head?_glueP _ (ne_nil_ofFn_succ pu_e), head?_ofFn_succ], by rw [getLast?_ofFn_succ, c5]⟩)),
      lkval_castP, lkval_castP, lkval_embedR_copyAt s σ f true Q, c1,
      List.append_assoc (List.ofFn el) (List.ofFn du) (List.ofFn er),
      ← glueP_assoc (List.ofFn pl2) (List.ofFn pr2) (ne_nil_ofFn_succ pu_e)]
    have hd : (if LetterwiseAt ρ.letter s P (l ++ u) (glueP (List.ofFn pl2) (List.ofFn pu_d))
        (List.ofFn el ++ List.ofFn du) then (1 : K) else 0) *
        PExpr.lkval s (fun a => f (true, a)) Q (glueP (glueP (List.ofFn pl2) (List.ofFn pu_d)) (List.ofFn pr2))
          (List.ofFn el ++ (List.ofFn du ++ List.ofFn er)) [pl2 0] [] =
        PExpr.lkval s (fun a => f (true, a)) Q (glueP (glueP (List.ofFn pl2) (List.ofFn pu_d)) (List.ofFn pr2))
          (List.ofFn el ++ (List.ofFn du ++ List.ofFn er)) [pl2 0] [] := by
      by_cases h0 : PExpr.lkval s (fun a => f (true, a)) Q (glueP (glueP (List.ofFn pl2) (List.ofFn pu_d))
          (List.ofFn pr2)) (List.ofFn el ++ (List.ofFn du ++ List.ofFn er)) [pl2 0] [] = 0
      · rw [h0, mul_zero]
      · rw [ite_eq_left_of_eq_true _ _ (eq_true (hsupp pl2 pu_d pr2 el du er (pl2 0) h0)), one_mul]
    have he : (if LetterwiseAt ρ.letter s P l (List.ofFn pl2) (List.ofFn el) then (1 : K) else 0) *
        PExpr.lkval s (fun a => f (true, a)) Q (glueP (glueP (List.ofFn pl2) (List.ofFn pu_e)) (List.ofFn pr2))
          (List.ofFn el ++ (List.ofFn eu ++ List.ofFn er)) [pl2 0] [] =
        PExpr.lkval s (fun a => f (true, a)) Q (glueP (glueP (List.ofFn pl2) (List.ofFn pu_e)) (List.ofFn pr2))
          (List.ofFn el ++ (List.ofFn eu ++ List.ofFn er)) [pl2 0] [] := by
      by_cases h0 : PExpr.lkval s (fun a => f (true, a)) Q (glueP (glueP (List.ofFn pl2) (List.ofFn pu_e))
          (List.ofFn pr2)) (List.ofFn el ++ (List.ofFn eu ++ List.ofFn er)) [pl2 0] [] = 0
      · rw [h0, mul_zero]
      · have hw := hsupp pl2 pu_e pr2 el eu er (pl2 0) h0
        rw [letterwiseAt_append ρ.letter s P l u (List.ofFn pl2) (List.ofFn pu_e) (List.ofFn el) (List.ofFn eu)
          (by simp only [List.length_ofFn, List.length_map]) List.length_ofFn
          (by rw [getLast?_ofFn_succ, head?_ofFn_succ, c5])] at hw
        rw [ite_eq_left_of_eq_true _ _ (eq_true hw.1), one_mul]
    rw [hd, he]
    ring
  · have hL : (if (pr2 (Fin.last _) = pl2 0 ∧ pl2 (Fin.last _) = pu_d 0) ∧ pr2 0 = pu_e (Fin.last _) ∧
        pu_d (Fin.last _) = pu_e (Fin.last _) then
        σ (PExpr.lkval s (kerRL σ f) (rotWordE ρ.letter cmpCup (fun _ => rfl) (fun _ => rfl) (l ++ u)
            (r := r.map ρ.letter) (castP rfl (by simp) (PExpr.embedR (PExpr.copyAt true Q))))
          (glueP (glueP (List.ofFn pr2) (List.ofFn pl2)) (List.ofFn pu_d))
          (List.ofFn er ++ (List.ofFn el ++ List.ofFn du)) [pu_e (Fin.last _)] []) *
        (if pu_e 0 = pl2 (Fin.last _) then
          PExpr.lkval s (kerRL σ f) (rotWordE ρ.letter cmpCup (fun _ => rfl) (fun _ => rfl) l
              (r := u.map ρ.letter ++ r.map ρ.letter) (castP rfl (by simp) (PExpr.embedR (PExpr.copyAt true Q))))
            (glueP (glueP (List.ofFn pu_e) (List.ofFn pr2)) (List.ofFn pl2))
            (List.ofFn eu ++ (List.ofFn er ++ List.ofFn el)) [pu_e 0] [] *
          PExpr.lkval s (fun a => f (false, a)) Q (glueP (glueP (List.ofFn pl1) (List.ofFn pu_d)) (List.ofFn pr1))
            (List.ofFn dl ++ (List.ofFn du ++ List.ofFn dr)) [x] []
        else 0) else 0) = 0 := by
      by_cases h1 : (pr2 (Fin.last _) = pl2 0 ∧ pl2 (Fin.last _) = pu_d 0) ∧ pr2 0 = pu_e (Fin.last _) ∧
          pu_d (Fin.last _) = pu_e (Fin.last _)
      · rw [ite_eq_left_of_eq_true _ _ (eq_true h1),
          ite_eq_right_of_eq_false _ _ (eq_false fun h5 => hC ⟨h1, h5⟩), mul_zero]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false h1)]
    rw [hL]
    symm
    by_contra hne
    obtain ⟨⟨he1, he2⟩, hTe⟩ := ite_ne_zero_iff' (left_ne_zero_of_mul (left_ne_zero_of_mul hne))
    have hσd := right_ne_zero_of_mul (left_ne_zero_of_mul hne)
    obtain ⟨⟨hd1, hd2⟩, -⟩ := ite_ne_zero_iff' (fun h => hσd (by rw [h, map_zero]))
    obtain ⟨-, hlast⟩ := lkval_ends s (fun a => f (true, a)) Q _ _ _ _
      (by rw [length_glue3]; simp only [List.length_map, List.length_append]) rfl hTe
    rw [getLast?_glue3 _ _ _ he1 he2, List.getLast?_singleton, Option.some.injEq] at hlast
    exact hC ⟨⟨⟨hlast, hd1⟩, he2.symm, hd2.trans he2.symm⟩, he1.symm⟩

end Trace

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
