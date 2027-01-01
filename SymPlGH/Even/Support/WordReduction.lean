module

public import SymPlGH.Even.Support.WordAppend

/-!
# Cancelling two adjacent powers

In Theorem 42.2, each cancellation turns the middle pair into
two code letters. Each code moves out through its own power. The application of
`cancel_many` uses equal lengths, leaving only the two blocks of code letters.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Even.Support

open SymPlGH.TwoSorted Matrix NativeObject
open scoped Matrix Kronecker

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} (Mi : MirrorData R) {α : Type}
  (M : α → NativeObject R)

include Mi

/-- **Domination in a context**: `u ⪯ u'` gives `p u s ⪯ p u' s`. -/
theorem Dominated.in_context (p s : List α) {u u' : List α}
    (h : Dominated (wordObj M u) (fun _ : Unit => wordObj M u')) :
    Dominated (wordObj M (p ++ (u ++ s))) (fun _ : Unit => wordObj M (p ++ (u' ++ s))) := by
  have inner : Dominated (wordObj M (u ++ s)) (fun _ : Unit => wordObj M (u' ++ s)) := by
    refine (dominated_append M Mi u s).trans fun _ => ?_
    have t := (h.tensor (Dominated.single (B := fun _ : Unit => wordObj M s) () rfl)).reindex
      (C := fun _ : Unit => (wordObj M u').tensor (wordObj M s)) (fun _ => ()) (fun _ => rfl)
    exact t.trans fun _ => append_dominated M Mi u' s
  refine (dominated_append M Mi p (u ++ s)).trans fun _ => ?_
  have t := ((Dominated.single (B := fun _ : Unit => wordObj M p) () rfl).tensor inner).reindex
    (C := fun _ : Unit => (wordObj M p).tensor (wordObj M (u' ++ s))) (fun _ => ()) (fun _ => rfl)
  exact t.trans fun _ => append_dominated M Mi p (u' ++ s)

omit Mi in
/-- Domination of words is transitive. -/
theorem wordDominated_trans {u u' u'' : List α} (h : Dominated (wordObj M u) (fun _ : Unit => wordObj M u'))
    (h' : Dominated (wordObj M u') (fun _ : Unit => wordObj M u'')) :
    Dominated (wordObj M u) (fun _ : Unit => wordObj M u'') :=
  h.trans fun _ => h'

omit Mi in
/-- Rewriting a word along an equality of lists. -/
theorem wordDominated_of_eq {u u' : List α} (e : u = u') : Dominated (wordObj M u) (fun _ : Unit => wordObj M u') := by
  subst e
  exact Dominated.single () rfl

omit Mi in
/-- A word of one repeated letter is the power of its object. -/
theorem wordObj_replicate (c : α) : ∀ n : ℕ,
    wordObj M (List.replicate n c) = wordObj (fun _ : Unit => M c) (List.replicate n ())
  | 0 => rfl
  | n + 1 => by
    show (M c).tensor (wordObj M (List.replicate n c)) = (M c).tensor (wordObj (fun _ : Unit => M c) (List.replicate n ()))
    rw [wordObj_replicate c n]

/-- **A domination of tensor products of two letters is a domination of the two-letter words.** -/
theorem pairWord_dominated {x y x' y' : α}
    (h : Dominated ((M x).tensor (M y)) (fun _ : Unit => (M x').tensor (M y'))) :
    Dominated (wordObj M [x, y]) (fun _ : Unit => wordObj M [x', y']) := by
  have drop : Dominated ((M y).tensor (unitObj R)) (fun _ : Unit => M y) := by
    refine Dominated.of_isometry () (runit (M y))ᴴ (adjoint_mem Mi (runit_mem _)) ?_
    rw [Matrix.conjTranspose_conjTranspose]
    exact runit_coiso _
  have first := ((Dominated.single (B := fun _ : Unit => M x) () rfl).tensor drop).reindex
    (C := fun _ : Unit => (M x).tensor (M y)) (fun _ => ()) (fun _ => rfl)
  refine first.trans fun _ => h.trans fun _ => ?_
  have add : Dominated (M y') (fun _ : Unit => (M y').tensor (unitObj R)) :=
    Dominated.of_isometry () (runit (M y')) (runit_mem _) (runit_iso _)
  exact ((Dominated.single (B := fun _ : Unit => M x') () rfl).tensor add).reindex (fun _ => ()) (fun _ => rfl)

variable (w v a b : α)
  (hwa : Dominated (wordObj M [w, a]) (fun _ : Unit => wordObj M [a, w]))
  (hbv : Dominated (wordObj M [b, v]) (fun _ : Unit => wordObj M [v, b]))
  (hwv : Dominated (wordObj M [w, v]) (fun _ : Unit => wordObj M [a, b]))

include hwa in
/-- **`a` moves to the left through a power of `w`.** -/
theorem moveLeft : ∀ k : ℕ,
    Dominated (wordObj M (List.replicate k w ++ [a])) (fun _ : Unit => wordObj M (a :: List.replicate k w))
  | 0 => Dominated.single () rfl
  | k + 1 => by
    have step := Dominated.in_context Mi M (List.replicate k w) [] hwa
    have e1 : List.replicate (k + 1) w ++ [a] = List.replicate k w ++ ([w, a] ++ []) := by
      rw [List.replicate_succ', List.append_assoc]; rfl
    have e2 : List.replicate k w ++ ([a, w] ++ []) = (List.replicate k w ++ [a]) ++ [w] := by
      simp
    have e3 : (a :: List.replicate k w) ++ [w] = a :: List.replicate (k + 1) w := by
      rw [List.cons_append, List.replicate_succ']
    refine wordDominated_trans M (wordDominated_of_eq M e1) (wordDominated_trans M step ?_)
    refine wordDominated_trans M (wordDominated_of_eq M e2) ?_
    have mv := Dominated.in_context Mi M [] [w] (moveLeft k)
    simp only [List.nil_append] at mv
    exact wordDominated_trans M mv (wordDominated_of_eq M e3)

include hbv in
/-- **`b` moves to the right through a power of `v`.** -/
theorem moveRight : ∀ k : ℕ,
    Dominated (wordObj M (b :: List.replicate k v)) (fun _ : Unit => wordObj M (List.replicate k v ++ [b]))
  | 0 => Dominated.single () rfl
  | k + 1 => by
    have step := Dominated.in_context Mi M [] (List.replicate k v) hbv
    have e1 : b :: List.replicate (k + 1) v = [] ++ ([b, v] ++ List.replicate k v) := by
      rw [List.replicate_succ]; rfl
    have e2 : [] ++ ([v, b] ++ List.replicate k v) = [v] ++ ((b :: List.replicate k v) ++ []) := by
      simp
    have e3 : [v] ++ ((List.replicate k v ++ [b]) ++ []) = List.replicate (k + 1) v ++ [b] := by
      simp [List.replicate_succ]
    refine wordDominated_trans M (wordDominated_of_eq M e1) (wordDominated_trans M step ?_)
    refine wordDominated_trans M (wordDominated_of_eq M e2) ?_
    exact wordDominated_trans M (Dominated.in_context Mi M [v] [] (moveRight k)) (wordDominated_of_eq M e3)

include hwa hbv hwv in
/-- **One cancellation**: `w^(k+1) v^(m+1) ⪯ a w^k v^m b`. -/
theorem cancel_one (k m : ℕ) :
    Dominated (wordObj M (List.replicate (k + 1) w ++ List.replicate (m + 1) v))
      (fun _ : Unit => wordObj M (a :: (List.replicate k w ++ (List.replicate m v ++ [b])))) := by
  have e1 : List.replicate (k + 1) w ++ List.replicate (m + 1) v =
      List.replicate k w ++ ([w, v] ++ List.replicate m v) := by
    rw [List.replicate_succ', List.replicate_succ, List.append_assoc]; rfl
  have step := Dominated.in_context Mi M (List.replicate k w) (List.replicate m v) hwv
  have e2 : List.replicate k w ++ ([a, b] ++ List.replicate m v) =
      (List.replicate k w ++ [a]) ++ ((b :: List.replicate m v) ++ []) := by
    simp
  have left := Dominated.in_context Mi M [] (b :: List.replicate m v) (moveLeft Mi M w a hwa k)
  simp only [List.nil_append] at left
  have right := Dominated.in_context Mi M (a :: List.replicate k w) [] (moveRight Mi M v b hbv m)
  have e3 : (a :: List.replicate k w) ++ ((List.replicate m v ++ [b]) ++ []) =
      a :: (List.replicate k w ++ (List.replicate m v ++ [b])) := by
    simp
  refine wordDominated_trans M (wordDominated_of_eq M e1) (wordDominated_trans M step ?_)
  refine wordDominated_trans M (wordDominated_of_eq M e2) (wordDominated_trans M ?_ (wordDominated_trans M right
    (wordDominated_of_eq M e3)))
  have e4 : (List.replicate k w ++ [a]) ++ ((b :: List.replicate m v) ++ []) =
      [] ++ ((List.replicate k w ++ [a]) ++ (b :: List.replicate m v)) := by simp
  have e5 : [] ++ ((a :: List.replicate k w) ++ (b :: List.replicate m v)) =
      (a :: List.replicate k w) ++ ((b :: List.replicate m v) ++ []) := by simp
  exact wordDominated_trans M (wordDominated_of_eq M e4) (wordDominated_trans M left (wordDominated_of_eq M e5))

include hwa hbv hwv in
/-- **Repeated cancellation**: `a^x w^k v^m b^y ⪯ a^(x+m) w^(k-m) b^(y+m)` for `m ≤ k`. -/
theorem cancel_many : ∀ m k : ℕ, m ≤ k → ∀ x y : ℕ,
    Dominated (wordObj M (List.replicate x a ++ (List.replicate k w ++ (List.replicate m v ++ List.replicate y b))))
      (fun _ : Unit => wordObj M (List.replicate (x + m) a ++ (List.replicate (k - m) w ++ List.replicate (y + m) b)))
  | 0, k, _, x, y => wordDominated_of_eq M (by simp)
  | m + 1, k, hm, x, y => by
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have one := Dominated.in_context Mi M (List.replicate x a) (List.replicate y b) (cancel_one Mi M w v a b hwa hbv hwv k' m)
    have e1 : List.replicate x a ++ (List.replicate (k' + 1) w ++ (List.replicate (m + 1) v ++ List.replicate y b)) =
        List.replicate x a ++ ((List.replicate (k' + 1) w ++ List.replicate (m + 1) v) ++ List.replicate y b) := by
      simp
    have e2 : List.replicate x a ++ ((a :: (List.replicate k' w ++ (List.replicate m v ++ [b]))) ++
        List.replicate y b) =
        List.replicate (x + 1) a ++ (List.replicate k' w ++ (List.replicate m v ++ List.replicate (y + 1) b)) := by
      rw [List.replicate_succ' (n := x), List.replicate_succ (n := y)]
      simp
    have rest := cancel_many m k' (by omega) (x + 1) (y + 1)
    have e3 : List.replicate (x + 1 + m) a ++ (List.replicate (k' - m) w ++ List.replicate (y + 1 + m) b) =
        List.replicate (x + (m + 1)) a ++ (List.replicate (k' + 1 - (m + 1)) w ++ List.replicate (y + (m + 1)) b) := by
      rw [show x + 1 + m = x + (m + 1) by omega, show y + 1 + m = y + (m + 1) by omega,
        show k' + 1 - (m + 1) = k' - m by omega]
    exact wordDominated_trans M (wordDominated_of_eq M e1) (wordDominated_trans M one
      (wordDominated_trans M (wordDominated_of_eq M e2) (wordDominated_trans M rest (wordDominated_of_eq M e3))))

end SymPlGH.Even.Support
