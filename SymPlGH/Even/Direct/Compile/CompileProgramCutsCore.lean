module

public import SymPlGH.Even.Direct.Compile.CompileProgram

/-!
# The cuts of a decorated word program as an iteration

See Section 14. A prefix or suffix (`DecoProgram.piece`) is computed in two phases: a
descent along one path of the program, which never changes the program and records, at every node
where the recursion pushes a node after returning, a wrap (`stepP`, `pieceF`); then the pushes,
innermost first (`finish`). `piece_eq_finish` identifies the two. The descent is a fold of one step
over a fuel list (`dfold_eq`), the lengths of all nodes come from one pass over the program
(`lensOf_getD`), and the pushes have a closed form (`finish_eq`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct.CompileProg

open SymPlGH SymPlGH.Record.Direct SymPlGH.Record.Direct.DecoProgram

/-- A wrap of the push phase: a tag and an argument (`0`: `cat l □`, `1`: `cat □ r`, `2`: `dual □`,
`3`: `deco h □`). -/
abbrev Wrap := ℕ × ℕ

/-- The node pushed by a wrap around the address `a`. -/
def wrapNode (w : Wrap) (a : ℕ) : DecoNode :=
  if w.1 = 0 then .cat w.2 a else if w.1 = 1 then .cat a w.2 else if w.1 = 2 then .dual a else .deco w.2 a

/-- The outcome of a descent: whether an empty node is pushed at the bottom, the bottom address
otherwise, and the wraps from the top. -/
abbrev PRes := Bool × ℕ × List Wrap

/-- One step of the descent: either a stop (with its push flag and address) or the next node with an
optional wrap. -/
abbrev StepRes := Bool × (Bool × ℕ) × ((ℕ × ℕ × Bool) × Option Wrap)

/-- A stop. -/
abbrev stopR (e : Bool) (a : ℕ) : StepRes := (true,(e,a),((0,0,false),none))
/-- A step to the next node. -/
abbrev goR (i k : ℕ) (front : Bool) (w : Option Wrap) : StepRes := (false,(false,0),((i,k,front),w))

/-- **One step of the descent of `piece`.** -/
def stepP (ps : DecoProgram) (lens : ℕ → ℕ) (i k : ℕ) (front : Bool) : StepRes :=
  if front && decide (lens i ≤ k) then stopR false i
  else if !front && decide (k = 0) then stopR false i
  else if !front && decide (lens i ≤ k) then stopR true 0
  else match node ps i with
    | .empty => stopR false i
    | .letter _ => if front then stopR true 0 else stopR false i
    | .cat l r =>
      if l < i then
        if r < i then
          if front then
            if k ≤ lens l then goR l k true none else goR r (k - lens l) true (some (0,l))
          else
            if lens l ≤ k then goR r (k - lens l) false none else goR l k false (some (1,r))
        else goR l k front none
      else if r < i then goR r k front none else stopR false i
    | .dual j => if j < i then goR j (lens j - k) (!front) (some (2,0)) else stopR false i
    | .deco h j => if j < i then goR j k front (some (3,h)) else stopR false i

/-- Add a wrap at the top of a descent. -/
def wrapR (w : Option Wrap) (r : PRes) : PRes := (r.1,r.2.1,w.toList ++ r.2.2)

/-- **The descent of `piece`** with fuel. -/
def pieceF (ps : DecoProgram) (lens : ℕ → ℕ) : ℕ → ℕ → ℕ → Bool → PRes
  | 0, i, _, _ => (false,i,[])
  | f + 1, i, k, front =>
    if (stepP ps lens i k front).1 then
      ((stepP ps lens i k front).2.1.1,(stepP ps lens i k front).2.1.2,[])
    else wrapR (stepP ps lens i k front).2.2.2
      (pieceF ps lens f (stepP ps lens i k front).2.2.1.1 (stepP ps lens i k front).2.2.1.2.1
        (stepP ps lens i k front).2.2.1.2.2)

/-- **The pushes of `piece`**, innermost first. -/
def finish (ps : DecoProgram) (r : PRes) : DecoProgram × ℕ :=
  r.2.2.foldr (fun w acc => push acc.1 (wrapNode w acc.2)) (if r.1 then push ps .empty else (ps,r.2.1))

/-- The length at an address outside the program is zero. -/
theorem len_of_length_le {ps : DecoProgram} {i : ℕ} (h : ps.length ≤ i) : len ps i = 0 := by
  simp [len, word_of_length_le ps h]

/-- **`piece` is the pushes after the descent**, with enough fuel. -/
theorem piece_eq_finish (ps : DecoProgram) : ∀ (f i k : ℕ) (front : Bool), (i < f ∨ ps.length ≤ i) → 0 < f →
    piece ps i k front = finish ps (pieceF ps (len ps) f i k front)
  | 0, _, _, _, _, h => absurd h (Nat.lt_irrefl 0)
  | f + 1, i, k, front, hf, _ => by
    rw [piece]
    simp only [pieceF, stepP]
    by_cases h1 : (front && decide (len ps i ≤ k)) = true
    · simp [h1, finish]
    simp only [h1, Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : (!front && decide (k = 0)) = true
    · simp [h2, finish]
    simp only [h2, Bool.false_eq_true, ↓reduceIte]
    by_cases h3 : (!front && decide (len ps i ≤ k)) = true
    · simp [h3, finish]
    simp only [h3, Bool.false_eq_true, ↓reduceIte]
    rcases hf with hf | hf
    swap
    · rw [DecoProgram.node_of_length_le ps hf]
      simp [finish]
    have hrec : ∀ (j k2 : ℕ) (fr2 : Bool), j < i → piece ps j k2 fr2 = finish ps (pieceF ps (len ps) f j k2 fr2) := by
      intro j k2 fr2 hj
      rcases Nat.eq_zero_or_pos f with h0 | h0
      · omega
      · exact piece_eq_finish ps f j k2 fr2 (Or.inl (by omega)) h0
    cases hn : node ps i with
    | empty => simp [finish]
    | letter p => cases front <;> simp [finish]
    | cat l r =>
      simp only
      by_cases hl : l < i
      · by_cases hr : r < i
        · simp only [hl, hr, dite_true, ↓reduceIte]
          cases front
          · simp only [Bool.false_eq_true, ↓reduceIte]
            by_cases hk : len ps l ≤ k
            · simp only [hk, ↓reduceIte, wrapR]
              exact hrec r _ _ hr
            · simp only [hk, ↓reduceIte]
              rw [hrec l _ _ hl]
              rfl
          · simp only [↓reduceIte]
            by_cases hk : k ≤ len ps l
            · simp only [hk, ↓reduceIte, wrapR]
              exact hrec l _ _ hl
            · simp only [hk, ↓reduceIte]
              rw [hrec r _ _ hr]
              rfl
        · simp only [hl, hr, dite_true, dite_false, ↓reduceIte, wrapR]
          exact hrec l _ _ hl
      · by_cases hr : r < i
        · simp only [hl, hr, dite_true, dite_false, ↓reduceIte, wrapR]
          exact hrec r _ _ hr
        · simp [hl, hr, finish]
    | dual j =>
      simp only
      by_cases hj : j < i
      · simp only [hj, dite_true, ↓reduceIte]
        rw [hrec j _ _ hj]
        rfl
      · simp [hj, finish]
    | deco h j =>
      simp only
      by_cases hj : j < i
      · simp only [hj, dite_true, ↓reduceIte]
        rw [hrec j _ _ hj]
        rfl
      · simp [hj, finish]

end SymPlGH.Record.Direct.CompileProg
