module

public import SymPlGH.Complexity.Structured.Natural
public import SymPlGH.Complexity.Structured.Product
public import SymPlGH.Complexity.Structured.ProductRouting
public import SymPlGH.Complexity.Structured.FramedListMap
public import SymPlGH.Complexity.Structured.FramedListAttachRetained
public import SymPlGH.Complexity.Structured.FramedListAnyBool

/-!
# Membership of a natural in a list of naturals

`natMemberProgram` decides whether a natural occurs in a list of naturals: it attaches the natural to every entry,
compares each pair (`equal`) and takes the disjunction of the answers (`natMemberProgram_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Complexity.Structured

/-- Membership of a natural in a list of naturals. -/
def natMemberProgram :
    Program (ℕ × List ℕ) Bool (prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding)) boolBitEncoding :=
  anyBoolFramedListProgram.comp ((mapFramedList equal).comp ((attachRetainedToFramedList natBitEncoding
    natBitEncoding).comp ((projectSecond natBitEncoding (listBitEncoding natBitEncoding)).fanout
      (projectFirst natBitEncoding (listBitEncoding natBitEncoding)))))

private theorem foldl_or_map (l : List ℕ) (i : ℕ) : ∀ acc : Bool,
    (l.map fun q => decide (q = i)).foldl (fun a b => a || b) acc = (acc || decide (i ∈ l)) := by
  induction l with
  | nil => intro acc; simp
  | cons x l ih =>
    intro acc
    simp only [List.map_cons, List.foldl_cons, ih, List.mem_cons]
    by_cases h : x = i
    · subst h; simp
    · simp [h, Ne.symm h]

/-- The program decides whether a natural number occurs in a list. -/
@[simp] theorem natMemberProgram_run (i : ℕ) (l : List ℕ) : natMemberProgram.run (i, l) = decide (i ∈ l) := by
  have e : natMemberProgram.run (i, l) =
      ((l.map fun q => (q, i)).map equal.run).foldl (fun a b => a || b) false := by
    simp only [natMemberProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
      attachRetainedToFramedList_run, mapFramedList_run, anyBoolFramedListProgram_run]
  have e2 : (equal.run ∘ fun q => (q, i)) = fun q => decide (q = i) := funext fun q => equal_run q i
  rw [e, List.map_map, e2, foldl_or_map l i false, Bool.false_or]

end SymPlGH.Complexity.Structured
