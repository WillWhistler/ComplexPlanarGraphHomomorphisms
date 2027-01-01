module

public import SymPlGH.Even.Direct.LabelSteps

/-!
# Label steps along a host path and along an unfolded segment

See Theorem 14.10 and Lemma 14.23. The corners of a host path, each reading the
ribbon the previous one writes, contract into one row: the legs of the corners in reverse order after the ribbon the
last corner writes (`cornerChain_steps`). The terms of an unfolded segment, a strip, a grouping junction and a corner
each, chained along the wire and along the host ribbons, contract into one row: the legs of the strips in reverse
order after the last host ribbon and the last wire (`termChain_steps`).
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Source.MapCode

variable {α : Type} [DecidableEq α] (p : α → α)

/-- The rows of a chain of corners `[r, in, out]`, each reading the mate of the ribbon the previous one writes. -/
def cornerRows : α → List (α × α) → List (List α)
  | _, [] => []
  | o, (r,o') :: cs => [r,p o,o'] :: cornerRows o' cs

/-- The rows of a chain of unfolded terms: for every term `(r, l, yo, y', x')` the strip `[r, p y, l, yo]` reading the
mate of the previous wire `y`, the junction `[p yo, y']` and the corner `[p l, p x, x']` reading the mate of the
previous host ribbon `x`. -/
def termRows : α → α → List (α × α × α × α × α) → List (List α)
  | _, _, [] => []
  | x, y, (r,l,yo,y',x') :: ts => [r,p y,l,yo] :: [p yo,y'] :: [p l,p x,x'] :: termRows x' y' ts

/-- The last host ribbon written by a chain of terms. -/
def termsLastX (x : α) (ts : List (α × α × α × α × α)) : α := (ts.getLast?.map fun t => t.2.2.2.2).getD x

/-- The last wire written by a chain of terms. -/
def termsLastY (y : α) (ts : List (α × α × α × α × α)) : α := (ts.getLast?.map fun t => t.2.2.2.1).getD y

omit [DecidableEq α] in
/-- Swapping the two halves of a concatenation is a rotation. -/
theorem isRotated_swap_append (l l' : List α) : (l ++ l').IsRotated (l' ++ l) := List.isRotated_append

/-- **A chain of corners on a host path contracts into one row** (Theorem 14.10): the row
`P ++ [o] ++ A` followed by the
corners of the chain becomes `P ++ [o'] ++ legs.reverse ++ A`, `o'` the ribbon written by the last corner. -/
theorem cornerChain_steps (P : List α) : ∀ (cs : List (α × α)) (o : α) (A : List α) (rest : List (List α)),
    LabelSteps p ((P ++ [o] ++ A) :: (cornerRows p o cs ++ rest))
      ((P ++ [(cs.getLast?.map Prod.snd).getD o] ++ (cs.map Prod.fst).reverse ++ A) :: rest)
  | [], o, A, rest => by simpa [cornerRows] using LabelSteps.refl _
  | (r,o') :: cs, o, A, rest => by
      have ih := cornerChain_steps P cs o' (r :: A) rest
      simp only [cornerRows,List.cons_append]
      refine .rotate _ (o :: (A ++ P)) _ _ ?_ ?_
      · simpa [List.append_assoc] using isRotated_swap_append P ([o] ++ A)
      refine LabelSteps.rotate_second (row' := [p o,o',r]) ⟨1,rfl⟩ ?_
      refine .contract o (A ++ P) [o',r] _ _ ?_
      refine .rotate _ (P ++ [o'] ++ (r :: A)) _ _ ?_ ?_
      · simpa [List.append_assoc] using isRotated_swap_append A (P ++ [o',r])
      have last : ((((r,o') :: cs).getLast?.map Prod.snd).getD o) = ((cs.getLast?.map Prod.snd).getD o') := by
        cases cs with
        | nil => rfl
        | cons c cs' => simp [List.getLast?_cons]
      rw [last]
      simpa [List.map_cons,List.reverse_cons,List.append_assoc] using ih

/-- **A chain of unfolded terms contracts into one row** (Theorem 14.10): the row `P ++ [x, y] ++ R`
followed by the rows
of the terms becomes `P ++ [x', y'] ++ legs.reverse ++ R`, `x'` and `y'` the host ribbon and the wire written last. -/
theorem termChain_steps (P : List α) :
    ∀ (ts : List (α × α × α × α × α)) (x y : α) (R : List α) (rest : List (List α)),
    LabelSteps p ((P ++ [x,y] ++ R) :: (termRows p x y ts ++ rest))
      ((P ++ [termsLastX x ts,termsLastY y ts] ++ (ts.map (·.1)).reverse ++ R) :: rest)
  | [], x, y, R, rest => by simpa [termRows,termsLastX,termsLastY] using LabelSteps.refl _
  | (r,l,yo,y',x') :: ts, x, y, R, rest => by
      have ih := termChain_steps P ts x' y' (r :: R) rest
      simp only [termRows,List.cons_append]
      -- the strip and the junction
      refine .perm _ ([r,p y,l,yo] :: [p yo,y'] :: (P ++ [x,y] ++ R) :: [p l,p x,x'] :: (termRows p x' y' ts ++ rest))
        _ ?_ ?_
      · exact (List.Perm.swap _ _ _).trans (List.Perm.cons _ (List.Perm.swap _ _ _))
      refine .rotate _ (yo :: [r,p y,l]) _ _ ⟨3,rfl⟩ ?_
      refine .contract yo [r,p y,l] [y'] _ _ ?_
      -- the corner
      refine .perm _ ([r,p y,l,y'] :: [p l,p x,x'] :: (P ++ [x,y] ++ R) :: (termRows p x' y' ts ++ rest)) _
        (List.Perm.cons _ (List.Perm.swap _ _ _)) ?_
      refine .rotate _ (l :: [y',r,p y]) _ _ ⟨2,rfl⟩ ?_
      refine .contract l [y',r,p y] [p x,x'] _ _ ?_
      -- the term joins the row along the wire, then the host ribbon closes a loop
      refine .perm _ ((P ++ [x,y] ++ R) :: [y',r,p y,p x,x'] :: (termRows p x' y' ts ++ rest)) _
        (List.Perm.swap _ _ _) ?_
      refine .rotate _ (y :: (R ++ P ++ [x])) _ _ ?_ ?_
      · simpa [List.append_assoc] using isRotated_swap_append (P ++ [x]) (y :: R)
      refine LabelSteps.rotate_second (row' := [p y,p x,x',y',r]) ⟨2,rfl⟩ ?_
      refine .contract y (R ++ P ++ [x]) [p x,x',y',r] _ _ ?_
      refine .rotate _ (x :: p x :: ([x',y',r] ++ R ++ P)) _ _ ?_ ?_
      · simpa [List.append_assoc] using isRotated_swap_append (R ++ P) [x,p x,x',y',r]
      refine .loop x ([x',y',r] ++ R ++ P) _ _ ?_
      refine .rotate _ (P ++ [x',y'] ++ (r :: R)) _ _ ?_ ?_
      · simpa [List.append_assoc] using isRotated_swap_append ([x',y',r] ++ R) P
      have lx : termsLastX x ((r,l,yo,y',x') :: ts) = termsLastX x' ts := by
        cases ts with
        | nil => rfl
        | cons c cs' => simp [termsLastX,List.getLast?_cons]
      have ly : termsLastY y ((r,l,yo,y',x') :: ts) = termsLastY y' ts := by
        cases ts with
        | nil => rfl
        | cons c cs' => simp [termsLastY,List.getLast?_cons]
      rw [lx,ly]
      simpa [List.map_cons,List.reverse_cons,List.append_assoc] using ih

end SymPlGH.Source.MapCode
