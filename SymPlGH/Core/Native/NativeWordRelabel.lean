module

public import SymPlGH.Core.Native.NativeWordCursorDepth
public import SymPlGH.Core.Native.NativeWordCursorReplay

/-!
# Relabel the leaves of an addressed word

Leaf labels can refer to slots in a binding row. Changing the row
keeps every instruction address, concatenation, and orientation.
-/

@[expose] public section

namespace SymPlGH.NativeOwner

namespace WordNode

variable {A B I J : Type*}

/-- Relabel the letters of a word node. -/
def relabel (f : A → B) : WordNode A I → WordNode B I
  | .empty => .empty
  | .letter a h => .letter (f a) h
  | .cat x y => .cat x y
  | .dual x => .dual x

/-- Mapping commutes with relabelling. -/
@[simp] theorem map_relabel (f : A → B) (g : I → J) (node : WordNode A I) :
    (node.relabel f).map g = (node.map g).relabel f := by cases node <;> rfl

/-- Relabelling the leaves of a node relabels the letters of its word. -/
theorem read_relabel (f : A → B) (earlier : I → List (A × Bool)) (node : WordNode A I) :
    (node.relabel f).read (fun i => (earlier i).map (fun x => (f x.1,x.2))) =
      (node.read earlier).map (fun x => (f x.1,x.2)) := by
  cases node <;> simp [relabel,read,dualWord,List.map_map,Function.comp_def]

/-- Relabelling keeps the height of a node. -/
@[simp] theorem height_relabel (f : A → B) (before : I → ℕ) (node : WordNode A I) :
    (node.relabel f).height before = node.height before := by cases node <;> rfl

end WordNode

namespace WordDag

variable {A B : Type*}

/-- Relabel the letters of every node of a word program. -/
def relabel (f : A → B) : {n : ℕ} → WordDag A n → WordDag B n
  | _, .nil => .nil
  | _, .push previous node => .push (relabel f previous) (node.relabel f)

/-- Relabelling a word graph maps its code. -/
@[simp] theorem code_relabel (f : A → B) {n : ℕ} (d : WordDag A n) :
    (relabel f d).code = d.code.map (WordNode.relabel f) := by
  induction d with
  | nil => rfl
  | push previous node ih => simp [relabel,ih]

/-- Relabelling the leaves of a word table relabels the letters of every word. -/
theorem read_relabel (f : A → B) {n : ℕ} (d : WordDag A n) (i : Fin n) :
    (relabel f d).read i = (d.read i).map (fun x => (f x.1,x.2)) := by
  induction d with
  | nil => exact i.elim0
  | push previous node ih =>
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [relabel,read_push_last]
      rw [show (relabel f previous).read = fun i => (previous.read i).map (fun x => (f x.1,x.2)) from funext ih]
      exact WordNode.read_relabel f previous.read node
    · simpa only [relabel,read_push_castSucc] using ih j

/-- Relabelling keeps the heights. -/
theorem height_relabel (f : A → B) {n : ℕ} (d : WordDag A n) (i : Fin n) :
    (relabel f d).height i = d.height i := by
  induction d with
  | nil => exact i.elim0
  | push previous node ih =>
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [relabel,height_push_last,WordNode.height_relabel]
      rw [funext ih]
    · simpa only [relabel,height_push_existing] using ih j

end WordDag
end SymPlGH.NativeOwner
