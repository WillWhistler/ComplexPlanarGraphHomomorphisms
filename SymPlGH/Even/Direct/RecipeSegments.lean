module

public import SymPlGH.Even.Direct.Compile.CompileReplay
public import SymPlGH.Evaluation.Odd.Record.Even.EvenDecoSel

/-!
# The stored segments of the recipe words

Lemma 14.34 (each stored word is a list of
segments, each referencing a ribbon interval forward or in reversed dual order, or starting a fresh letter; at a join
the two lists are concatenated, at a turn reversed and dualized). The words of a state are read as lists of stored
segments, addressed by word: `segsAt p a` lists the segments `(address, orientation, direction, rank)` of the word at
the address `a` of the decorated program of the state, the direction `true` when the strands of the letters of the
segment travel in the reading direction of the word holding it, and the rank the distance of the segment along its
strands from their start, counted in passages. A turn reverses the list and flips the orientation and the direction
together, keeping the rank (`dualSegs`). For the words of the owner recipes:

* `RecipeWordsLabelled`: the decorated word at every recipe address, read forward, is the concatenation of the
  decorated words of its segments;
* `Expr.SegsTyped`, `RecipeSegsUniform`: every owner recipe is typed by segments, from the empty word to the segments
  of its ports: at every composite the target segments of the first arm are the source segments of the second, read
  by their address, orientation and direction (`segKey`). The ranks are read on the words of the ribbons, where a
  strand passing through a node goes up in rank; the typing inside a recipe does not compare them.

At a port `(e, b)` of a node the run of a segment enters the node exactly when the direction of the segment, read at
the port (`portSegsAt`), is `false`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

/-- The address, orientation and direction of a segment, without its rank. -/
def segKey (s : ℕ × Bool × Bool × ℕ) : ℕ × Bool × Bool := (s.1, s.2.1, s.2.2.1)

/-- The segments of the genuine dual of a word: reversed, each read in the other orientation and with the other
direction, at the same rank. -/
def dualSegs (l : List (ℕ × Bool × Bool × ℕ)) : List (ℕ × Bool × Bool × ℕ) :=
  (l.map fun s => (s.1, !s.2.1, !s.2.2.1, s.2.2.2)).reverse

/-- Dualizing segments twice gives them back. -/
theorem dualSegs_dualSegs (l : List (ℕ × Bool × Bool × ℕ)) : dualSegs (dualSegs l) = l := by
  simp [dualSegs, List.map_reverse, List.map_map, Function.comp_def]

/-- Dualizing segments reverses concatenations. -/
theorem dualSegs_append (l l' : List (ℕ × Bool × Bool × ℕ)) :
    dualSegs (l ++ l') = dualSegs l' ++ dualSegs l := by
  simp [dualSegs, List.map_append, List.reverse_append]

/-- The segments of a port `(e, b)` of a drawing: those of the word of its ribbon, dualized when `b = true`. -/
def portSegsAt (segs : ℕ → List (ℕ × Bool × Bool × ℕ)) (addr : ℕ → ℕ) (q : ℕ × Bool) :
    List (ℕ × Bool × Bool × ℕ) :=
  if q.2 then dualSegs (segs (addr q.1)) else segs (addr q.1)

namespace Expr

variable (segs : ℕ → List (ℕ × Bool × Bool × ℕ)) (ra : ℕ → ℕ)

/-- The segments of the source word of a recipe, its addresses read through `ra`. -/
def segSrc : SymPlGH.Record.Direct.Expr → List (ℕ × Bool × Bool × ℕ)
  | .coupon _ s _ => segs (ra s)
  | .identity w => segs (ra w)
  | .cup _ => []
  | .cap w => dualSegs (segs (ra w)) ++ segs (ra w)
  | .comp f _ => segSrc f
  | .tensor f g => segSrc f ++ segSrc g

/-- The segments of the target word of a recipe, its addresses read through `ra`. -/
def segTgt : SymPlGH.Record.Direct.Expr → List (ℕ × Bool × Bool × ℕ)
  | .coupon _ _ t => segs (ra t)
  | .identity w => segs (ra w)
  | .cup w => segs (ra w) ++ dualSegs (segs (ra w))
  | .cap _ => []
  | .comp _ g => segTgt g
  | .tensor f g => segTgt f ++ segTgt g

/-- **A recipe typed by segments** (Lemma 14.34): at every composite the target segments of the first arm are the source
segments of the second, by address, orientation and direction, so every junction of the recipe joins whole segments. -/
def SegsTyped : SymPlGH.Record.Direct.Expr → Prop
  | .comp f g => SegsTyped f ∧ SegsTyped g ∧ (segTgt segs ra f).map segKey = (segSrc segs ra g).map segKey
  | .tensor f g => SegsTyped f ∧ SegsTyped g
  | _ => True

end Expr

variable (progOf : MacroState → DecoProgram) (addrOf raOf : MacroState → ℕ → ℕ)
  (segsAt : MacroState → ℕ → List (ℕ × Bool × Bool × ℕ))

end SymPlGH.Record.Direct
