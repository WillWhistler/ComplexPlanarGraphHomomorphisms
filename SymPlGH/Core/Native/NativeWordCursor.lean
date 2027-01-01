module

public import SymPlGH.Core.Native.NativeWordDag
public import Mathlib.Data.Nat.Basic
public import Batteries.Linter.Misc

/-!
# Persistent splitting of an indexed old word

The cursor specifies a path through actual operand addresses.
A split keeps all the original addresses. At each visited
concatenation it appends one node, and at each visited dual
it appends two nodes.
-/

@[expose] public section

namespace SymPlGH.NativeOwner

namespace WordDag

variable {A : Type*} {n : ℕ} {d : WordDag A n}

/-- An extension with the original address reads preserved. -/
structure Extension (d : WordDag A n) where
  size : ℕ
  dag : WordDag A size
  grows : n ≤ size
  keeps : ∀ i : Fin n, dag.read (i.castLE grows) = d.read i

namespace Extension

/-- The trivial extension of a word program. -/
def initial (d : WordDag A n) : Extension d :=
  ⟨n, d, Nat.le_refl n, fun _ => rfl⟩

/-- Add one node whose operands are addresses in the existing extension. -/
def push (p : Extension d) (k : WordNode A (Fin p.size)) : Extension d :=
  ⟨p.size+1, p.dag.push k, Nat.le_trans p.grows (Nat.le_succ _), fun i => by
    have same : i.castLE (Nat.le_trans p.grows (Nat.le_succ _)) = (i.castLE p.grows).castSucc := Fin.ext rfl
    rw [same, WordDag.read_push_castSucc, p.keeps]⟩

end Extension

end WordDag

variable {A : Type*} {n : ℕ} {d : WordDag A n}

/-- A path to a cut in the ordered expansion. Dual steps reverse
the order of the two resulting pieces. -/
inductive WordCursor (d : WordDag A n) : Fin n → Type where
  | before (i : Fin n) : WordCursor d i
  | after (i : Fin n) : WordCursor d i
  | catLeft {i j k : Fin n} (node : d.node i = .cat j k) (left : WordCursor d j) : WordCursor d i
  | catRight {i j k : Fin n} (node : d.node i = .cat j k) (right : WordCursor d k) : WordCursor d i
  | dual {i j : Fin n} (node : d.node i = .dual j) (cut : WordCursor d j) : WordCursor d i

namespace WordCursor

/-- Number of ancestors traversed by the given cursor. -/
def depth : {i : Fin n} → WordCursor d i → ℕ
  | _, .before _ => 0
  | _, .after _ => 0
  | _, .catLeft _ tail => tail.depth + 1
  | _, .catRight _ tail => tail.depth + 1
  | _, .dual _ tail => tail.depth + 1

/-- The semantic cut in the ordered word selected by the cursor. -/
def pieces : {i : Fin n} → WordCursor d i → List (A × Bool) × List (A × Bool)
  | _, .before i => ([], d.read i)
  | _, .after i => (d.read i, [])
  | _, @catLeft _ _ _ _ _ k _ tail =>
    let p := tail.pieces
    (p.1, p.2 ++ d.read k)
  | _, @catRight _ _ _ _ j _ _ tail =>
    let p := tail.pieces
    (d.read j ++ p.1, p.2)
  | _, .dual _ tail =>
    let p := tail.pieces
    (WordNode.dualWord p.2, WordNode.dualWord p.1)

/-- The two actual returned addresses and the count of appended nodes. -/
structure Split {i : Fin n} (c : WordCursor d i) where
  extended : WordDag.Extension d
  left : Fin extended.size
  right : Fin extended.size
  leftRead : extended.dag.read left = c.pieces.1
  rightRead : extended.dag.read right = c.pieces.2
  bound : extended.size ≤ n + 2*c.depth

/-- Follow the given cursor and write just the nodes needed to
refer to its two pieces. The empty-word address is provided once. -/
def split (empty : Fin n) (emptyRead : d.read empty = []) {i : Fin n} :
    (c : WordCursor d i) → Split c
  | .before i => ⟨.initial d, empty, i, emptyRead, rfl, by simp [WordDag.Extension.initial, depth]⟩
  | .after i => ⟨.initial d, i, empty, rfl, emptyRead, by simp [WordDag.Extension.initial, depth]⟩
  | @catLeft _ _ _ _ _ k same tail =>
    let r := split empty emptyRead tail
    let target := k.castLE r.extended.grows
    let next := r.extended.push (.cat r.right target)
    ⟨next, r.left.castSucc, Fin.last r.extended.size, by
      simpa only [next, WordDag.Extension.push, WordDag.read_push_castSucc, pieces] using r.leftRead, by
      simp only [next, WordDag.Extension.push, WordDag.read_push_last, WordNode.read, r.rightRead,
        target, r.extended.keeps, pieces], by
      have b := r.bound
      change r.extended.size + 1 ≤ n + 2*(tail.depth+1)
      omega⟩
  | @catRight _ _ _ _ j _ same tail =>
    let r := split empty emptyRead tail
    let target := j.castLE r.extended.grows
    let next := r.extended.push (.cat target r.left)
    ⟨next, Fin.last r.extended.size, r.right.castSucc, by
      simp only [next, WordDag.Extension.push, WordDag.read_push_last, WordNode.read, r.leftRead,
        target, r.extended.keeps, pieces], by
      simpa only [next, WordDag.Extension.push, WordDag.read_push_castSucc, pieces] using r.rightRead, by
      have b := r.bound
      change r.extended.size + 1 ≤ n + 2*(tail.depth+1)
      omega⟩
  | .dual same tail =>
    let r := split empty emptyRead tail
    let first := r.extended.push (.dual r.right)
    let second := first.push (.dual r.left.castSucc)
    ⟨second, (Fin.last r.extended.size).castSucc, Fin.last first.size, by
      simp only [second, first, WordDag.Extension.push, WordDag.read_push_castSucc, WordDag.read_push_last,
        WordNode.read, r.rightRead, pieces], by
      simp only [second, first, WordDag.Extension.push, WordDag.read_push_last, WordNode.read,
        WordDag.read_push_castSucc, r.leftRead, pieces], by
      have b := r.bound
      change r.extended.size + 1 + 1 ≤ n + 2*(tail.depth+1)
      omega⟩

end WordCursor
end SymPlGH.NativeOwner
