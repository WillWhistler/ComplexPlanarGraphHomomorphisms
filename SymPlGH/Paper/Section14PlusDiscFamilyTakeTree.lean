module

public import SymPlGH.Paper.Section14PlusDiscFamilyTokens

/-! Splitting the first symbolic tree off a list of tokens in prefix order. -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Paper.Section14Composite SymPlGH.Record.Direct SymPlGH.NativeOwner

variable {P : PlusData}

/-- The number of immediate subtrees encoded after this token. -/
def dTreeArity (i : ℕ) : ℕ :=
  if i = 0 ∨ i = 4 ∨ i = 5 ∨ i = 8 then 1
  else if i = 1 ∨ i = 2 ∨ i = 7 ∨ i = 11 ∨ i = 12 then 2
  else 0

/-- Count pending subtrees and consumed tokens. Stop counting after the last pending tree. -/
def dTreeStep (s : ℕ × ℕ) (t : DTok P) : ℕ × ℕ :=
  if s.1 = 0 then s else (s.1 - 1 + dTreeArity t.1, s.2 + 1)

/-- Split a prefix containing one complete tree, or the whole input if it ends early. -/
def takeDTrees (ts : List (DTok P)) : List (DTok P) × List (DTok P) :=
  let n := (ts.foldl dTreeStep (1, 0)).2
  (ts.take n, ts.drop n)

private def DTreePrefix (xs : List (DTok P)) : Prop :=
  ∀ a b : ℕ, xs.foldl dTreeStep (a + 1, b) = (a, b + xs.length)

private theorem dTree_leaf (t : DTok P) (h : dTreeArity t.1 = 0) : DTreePrefix [t] := by
  intro a b
  simp [dTreeStep, h]

private theorem dTree_unary (t : DTok P) (h : dTreeArity t.1 = 1)
    {xs : List (DTok P)} (hx : DTreePrefix xs) : DTreePrefix (t :: xs) := by
  intro a b
  rw [List.foldl_cons, dTreeStep]
  simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel, h, List.length_cons]
  rw [hx a (b+1)]
  congr 1
  omega

private theorem dTree_binary (t : DTok P) (h : dTreeArity t.1 = 2)
    {xs ys : List (DTok P)} (hx : DTreePrefix xs) (hy : DTreePrefix ys) :
    DTreePrefix (t :: (xs ++ ys)) := by
  intro a b
  rw [List.foldl_cons, dTreeStep]
  simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel, h, List.foldl_append,
    List.length_cons, List.length_append]
  rw [hx (a+1), hy]
  congr 1
  omega

private theorem dTree_rest (ts : List (DTok P)) (b : ℕ) : ts.foldl dTreeStep (0, b) = (0, b) := by
  induction ts with
  | nil => rfl
  | cons t ts ih => rw [List.foldl_cons]; exact ih

private theorem dTree_split {xs : List (DTok P)} (hx : DTreePrefix xs) (ts : List (DTok P)) :
    takeDTrees (xs ++ ts) = (xs, ts) := by
  unfold takeDTrees
  rw [List.foldl_append, hx 0 0, dTree_rest]
  simp

private theorem dTree_term : ∀ (t : STerm P), DTreePrefix (Term.stoks t)
  | .atom _ => by rw [Term.stoks]; exact dTree_leaf _ rfl
  | .ident _ => by rw [Term.stoks]; exact dTree_leaf _ rfl
  | .comp f g => by rw [Term.stoks]; exact dTree_binary _ rfl (dTree_term f) (dTree_term g)
  | .tensor f g => by rw [Term.stoks]; exact dTree_binary _ rfl (dTree_term f) (dTree_term g)

theorem takeDTrees_term (t : STerm P) (ts : List (DTok P)) :
    takeDTrees (Term.stoks t ++ ts) = (Term.stoks t, ts) :=
  dTree_split (dTree_term t) ts

variable (Cat : PlusCatalogue P) (ws : WordProgram)

mutual
private theorem dTree_disc : ∀ (d : SDisc P), DTreePrefix (Disc.stoks Cat ws d)
  | .local _ none b => by rw [Disc.stoks]; exact dTree_unary _ rfl (dTree_body b)
  | .local _ (some l) b => by rw [Disc.stoks]; exact dTree_binary _ rfl (dTree_term l) (dTree_body b)
  | .wrap _ _ chi d => by rw [Disc.stoks]; exact dTree_binary _ rfl (dTree_term chi) (dTree_disc d)
  | .bend _ => by rw [Disc.stoks]; exact dTree_leaf _ rfl
  | .pairing d _ _ _ _ => by rw [Disc.stoks]; exact dTree_unary _ rfl (dTree_disc d)
  | .bendFront _ d _ => by rw [Disc.stoks]; exact dTree_unary _ rfl (dTree_disc d)

private theorem dTree_body : ∀ (b : SBody P), DTreePrefix (Body.stoks Cat ws b)
  | .nil => by rw [Body.stoks]; exact dTree_leaf _ rfl
  | .disc d r => by rw [Body.stoks]; exact dTree_binary _ rfl (dTree_disc d) (dTree_body r)
  | .leg _ r => by rw [Body.stoks]; exact dTree_unary _ rfl (dTree_body r)
end

theorem takeDTrees_disc (d : SDisc P) (ts : List (DTok P)) :
    takeDTrees (Disc.stoks Cat ws d ++ ts) = (Disc.stoks Cat ws d, ts) :=
  dTree_split (dTree_disc Cat ws d) ts

theorem takeDTrees_body (b : SBody P) (ts : List (DTok P)) :
    takeDTrees (Body.stoks Cat ws b ++ ts) = (Body.stoks Cat ws b, ts) :=
  dTree_split (dTree_body Cat ws b) ts


end SymPlGH.Paper.Section14Record
