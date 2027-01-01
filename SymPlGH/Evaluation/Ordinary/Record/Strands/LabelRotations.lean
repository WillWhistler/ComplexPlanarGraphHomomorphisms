module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.LabelFlips
public import SymPlGH.Evaluation.Ordinary.Record.Strands.RotationKernels

/-!
# Rotations by letters on labelled lists

See Lemmas 17.27, 17.26 and 12.8.

* The cup of a letter and its reflected copy keep their outer labels (`lkval_letterCupE`, `lkval_letterCapE`).
* **A rotation by a letter at label lists** (`lkval_rotLetterE`): the rotated state at the outer label `a` reads the
  state at the outer label `m`, the label in front of the moved letter in the rotated state, with the label list of
  the rotated state behind `m` and the strand list of the moved letter in front; the first label of the rotated
  state is `a`, and the condition of the cup of the letter is read at the outer label `a` and the inner label `m`.
  This holds when the cup of every letter at every pair of labels pairs the reversed letter half with the dual half
  after an involution `j` of the strand coordinates, over a condition on the letter half at those labels.
* **A rotation by a word** (`lkval_rotWordE`): the labels of the letters of the word move to the end with their
  strand lists, the state is read at the label in front of the word, and the conditions of the cups are read letter
  by letter at the labels of the faces of the word in the state (`LetterwiseAt`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Evaluation.Odd.Record Strand LabelProp
open Matrix
open scoped Matrix BigOperators

section Letterwise

variable {n N : ℕ} (letter : CompiledLetter N → Fin n) (s : Fin n → ℕ) {d : ℕ} {Λ : Type}

/-- **A condition on the letter halves of a word at the labels of its faces**, letter by letter: the strand list
splits at the strand counts of the letters, and the piece of the letter `x` between the labels `m` (in front) and `l`
(behind) satisfies the condition of `x` at the outer label `l` and the inner label `m` of its cup. -/
def LetterwiseAt (P : CompiledLetter N → Λ → Λ → List (Fin d) → Prop) :
    List (CompiledLetter N) → List Λ → List (Fin d) → Prop
  | [], _, c => c = []
  | x :: u, m :: l :: ls, c => P x l m (c.take (s (letter x))) ∧ LetterwiseAt P u (l :: ls) (c.drop (s (letter x)))
  | _ :: _, _, _ => False

end Letterwise

section Lists

variable {α : Type}

/-- The last entry of a rotated list with matching ends. -/
theorem getLast?_append_of_ends {X Y : List α} {m a : α} (hX : X ≠ []) (h1 : (m :: X).getLast? = some a)
    (h2 : (a :: Y).getLast? = some m) : (X ++ Y).getLast? = some m := by
  rcases List.eq_nil_or_concat Y with hY | ⟨Y', y, hY⟩
  · subst hY
    have ham : a = m := by simpa using h2
    rw [List.append_nil, ← ham, ← h1, List.getLast?_cons, List.getLast?_eq_some_getLast hX]
    rfl
  · rw [List.getLast?_append_of_ne_nil _ (by rw [hY]; simp), ← h2, hY, List.concat_eq_append, List.getLast?_append,
      List.getLast?_singleton, ← List.cons_append, List.getLast?_append, List.getLast?_singleton]
    rfl

/-- A list of length three has three entries. -/
theorem exists_three_of_length {L : List α} (h : L.length = 3) : ∃ p0 p1 p2 : α, L = [p0, p1, p2] := by
  match L, h with
  | [p0, p1, p2], _ => exact ⟨p0, p1, p2, rfl⟩

end Lists

section Rotations

variable {n N : ℕ} {A : Type} {inp out : A → List (Fin n)} (letter : CompiledLetter N → Fin n)
  (cup : CompiledLetter N → A) (hin : ∀ x, inp (cup x) = [])
  (hout : ∀ x, out (cup x) = [letter (CompiledLetter.dualL x), letter x])
  {K : Type} [CommRing K] {sd : ℕ} [NeZero sd] (s : Fin n → ℕ) (σ : K →+* K) {Λ : Type} [Fintype Λ]
  [DecidableEq Λ] (f : A → List Λ → List Λ → List (Fin sd) → List (Fin sd) → K)

/-- The cup of a letter at label lists: it keeps its outer labels. -/
theorem lkval_letterCupE (x : CompiledLetter N) (l0 m l3 a : Λ) (zs : List (Fin sd)) :
    PExpr.lkval s (kerRL σ f) (letterCupE letter cup hin hout x) [l0, m, l3] zs [a] [] =
      if l0 = a ∧ l3 = a then f (cup x) [a] [l0, m, l3] zs [] else 0 := by
  simp only [letterCupE, lkval_castP, PExpr.lkval, kerRL, List.head?_cons, List.getLast?_cons_cons,
    List.getLast?_singleton, Option.some.injEq]

/-- The reflected cup of a letter at label lists: it keeps its outer labels. -/
theorem lkval_letterCapE (x : CompiledLetter N) (q p0 p1 p2 : Λ) (zs : List (Fin sd)) :
    PExpr.lkval s (kerRL σ f) (letterCapE letter cup hin hout x) [q] [] [p0, p1, p2] zs =
      if q = p0 ∧ q = p2 then σ (f (cup x) [q] [p0, p1, p2] zs []) else 0 := by
  simp only [letterCapE, lkval_castP, PExpr.lkval, kerRL, List.head?_cons, List.getLast?_cons_cons,
    List.getLast?_singleton, Option.some.injEq]

/-- The inner part of a rotation by a letter at label lists: the cup of the letter at the outer label, then the state
between its two strands at the inner label. -/
theorem lkval_rot_inner (x : CompiledLetter N) {r : List (Fin n)}
    (E : PExpr (A ⊕ A) (inpR inp out) (outR inp out) [] (letter x :: r)) {M' : List (Fin n)}
    (hu : [letter (CompiledLetter.dualL x)] ++ ([] ++ [letter x]) = [letter (CompiledLetter.dualL x), letter x])
    (hv : [letter (CompiledLetter.dualL x)] ++ ((letter x :: r) ++ [letter x]) = M')
    (l0 l3 : Λ) (XQ : List Λ) {lh ll : Λ} (hXQ : XQ.length = r.length + 2) (hh : XQ.head? = some lh)
    (hl : XQ.getLast? = some ll) (er c zs : List (Fin sd)) (her : er.length = strandLen s r)
    (hc : c.length = s (letter x)) (hzs : zs.length = s (letter (CompiledLetter.dualL x)) + s (letter x)) (a : Λ) :
    PExpr.lkval s (kerRL σ f) (.comp (letterCupE letter cup hin hout x) (castP hu hv
      (.tensor (.id [letter (CompiledLetter.dualL x)]) (.tensor E (.id [letter x]))))) ([l0] ++ (XQ ++ [l3]))
      (zs ++ (er ++ c)) [a] [] =
    if lh = ll then
      PExpr.lkval s (kerRL σ f) E XQ (zs.drop (s (letter (CompiledLetter.dualL x))) ++ er) [ll] [] *
        (if l0 = a ∧ l3 = a then
          f (cup x) [a] [l0, ll, l3] (zs.take (s (letter (CompiledLetter.dualL x))) ++ c) [] else 0)
    else 0 := by
  have e : zs ++ (er ++ c) = zs.take (s (letter (CompiledLetter.dualL x))) ++
      ((zs.drop (s (letter (CompiledLetter.dualL x))) ++ er) ++ c) := by
    rw [List.append_assoc (zs.drop _) er c, ← List.append_assoc (zs.take _), List.take_append_drop]
  rw [e, lkval_comp_ins s (kerRL σ f) hu hv (letterCupE letter cup hin hout x) E [l0] XQ [l3] rfl
    (by rw [hXQ, List.length_cons]) rfl hh hl _ _ c
    (by rw [List.length_take, hzs, strandLen_cons, strandLen_nil]; omega)
    (by rw [List.length_append, List.length_drop, hzs, her, strandLen_cons]; omega)
    (by rw [hc, strandLen_cons, strandLen_nil, Nat.add_zero]) [a] []]
  rw [show [l0] ++ ll :: [l3] = [l0, ll, l3] from rfl, lkval_letterCupE]

open Classical in
/-- **A rotation by a letter at label lists**: the rotated state at the outer label `a`, whose first label is `a`,
reads the state at the outer label `m` (the label in front of the moved letter) with the label list `m :: Q` and the
strand list of the moved letter in front, restricted to the condition of the cup at the outer label `a` and the
inner label `m`, when the cup of every letter at every pair of labels pairs the reversed letter half with the dual
half after the involution `j`, over the condition `P` on the letter half. -/
theorem lkval_rotLetterE (j : Fin sd → Fin sd) (P : CompiledLetter N → Λ → Λ → List (Fin sd) → Prop)
    (hj : Function.Involutive j) (hsd : ∀ x, s (letter (CompiledLetter.dualL x)) = s (letter x))
    (hcup : ∀ x (l m : Λ) (a c : List (Fin sd)), a.length = s (letter (CompiledLetter.dualL x)) →
      f (cup x) [l] [l, m, l] (a ++ c) [] = if P x l m c ∧ a.map j = c.reverse then 1 else 0)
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
          rw [List.take_left' List.length_ofFn, List.drop_left' List.length_ofFn, hcup x q₀ m _ _ List.length_ofFn,
            hcup x q₀ m _ _ List.length_ofFn, apply_ite σ, map_one, map_zero]
          exact cup_pair_ind j hj (List.ofFn eX) c (List.ofFn cA) (P x q₀ m (List.ofFn eX)) (P x q₀ m c)
            (fun h => by rw [h]) _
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
faces of the word in the state. -/
theorem lkval_rotWordE (j : Fin sd → Fin sd) (P : CompiledLetter N → Λ → Λ → List (Fin sd) → Prop)
    (hj : Function.Involutive j) (hsd : ∀ x, s (letter (CompiledLetter.dualL x)) = s (letter x))
    (hcup : ∀ x (l m : Λ) (a c : List (Fin sd)), a.length = s (letter (CompiledLetter.dualL x)) →
      f (cup x) [l] [l, m, l] (a ++ c) [] = if P x l m c ∧ a.map j = c.reverse then 1 else 0) :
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
    rw [e1, e2, lkval_rotWordE j P hj hsd hcup l _ a₀ (RQ ++ [p₁]) LQ' (m₀ := p₁) _ _ a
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
        lkval_rotLetterE letter cup hin hout s σ f j P hj hsd hcup x _ (p₁ :: (LQ' ++ RQ)) p₁ (by simp [hLQ', h_rq])
          hQl _ _ (by rw [List.length_append, List.length_drop, her, strandLen_append]; omega)
          (by rw [List.length_take]; omega) p₁,
        ite_eq_left_of_eq_true _ _ (eq_true (show (p₁ :: (LQ' ++ RQ)).head? = some p₁ ∧ p₁ = p₁ from ⟨rfl, rfl⟩)),
        lkval_castP, ← List.append_assoc, List.take_append_drop,
        List.cons_append]
      simp only [LetterwiseAt]
      by_cases h1 : P x p₁ m₀ (cl.take (s (letter x))) <;>
        by_cases h2 : LetterwiseAt letter s P l (p₁ :: LQ') (cl.drop (s (letter x))) <;> simp [h1, h2]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hc), ite_eq_right_of_eq_false _ _ (eq_false hc)]

end Rotations

end SymPlGH.Evaluation.Ordinary.TypedRecord
