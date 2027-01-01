module

public import SymPlGH.Paper.Section14RecordMoveWBPieces
public import SymPlGH.Paper.Section14OpenUnmarkedSubdivide

/-!
# Subdividing an edge of a record by two vertices of degree two (proof of Lemma 14.11)

The record counterpart of `OState.subdivide`. The edge of the dart `j` (to `b = right j`) of a record with `n` darts
is replaced by a path through two new vertices of degree two, with the darts `n, n + 1` (next to `j`) and
`n + 2, n + 3` (next to `b`): the pairing is `j ↔ n`, `n + 1 ↔ n + 2`, `n + 3 ↔ b`, the rotation exchanges the two
darts of each new vertex, the darts `n, n + 1` have the other shore than `j`, the darts `n + 2, n + 3` its shore, and
the face colours alternate from the other colour than `j` at `n`. The two new vertices have the empty equality
tensor as their trees, rooted at `n + 1` and `n + 3`, with the corner names `c` and `c + 1`. The stretch on the edge
of `b` moves to the edge of `n`. In every face the darts `n + 1, n + 3` follow `j`, with empty item lists. Dart numbers
from `n` on, which name no dart, are moved past the new darts (`Record.subShift`), so that nothing is read twice.

* `Record.subdivide r j c`: the record with the edge of `j` subdivided.
* `Equiv.subdivide`: the enumeration of the darts after the subdivision (the new darts `inr i` at `n + i`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack

namespace Record

/-- A dart number after the subdivision of a record with `n` darts: the numbers from `n` on move past the four new
darts. -/
def subShift (n i : ℕ) : ℕ := if i < n then i else i + 4

/-- A list of `n` entries read from `l`, followed by the entries `new`. -/
def subExt {α : Type} (l : List α) (d : α) (n : ℕ) (new : List α) : List α :=
  (List.range n).map (fun i => l.getD i d) ++ new

/-- The key of a stretch after the subdivision: the edge of `b` becomes the edge of `n`. -/
def subKey (n b k : ℕ) : ℕ := if k = b then n else subShift n k

/-- The item lists of a face after the subdivision: two empty lists after the list of each occurrence of `j`. -/
def subItems (j : ℕ) : List ℕ → List (List RItem) → List (List RItem)
  | x :: xs, y :: ys => if x = j then y :: [] :: [] :: subItems j xs ys else y :: subItems j xs ys
  | _, ys => ys

/-- A face after the subdivision: the dart numbers of darts, the darts `n + 1, n + 3` after `j`, with empty item
lists. -/
def subFace (n j : ℕ) (f : List ℕ × List (List RItem) × ℕ) : List ℕ × List (List RItem) × ℕ :=
  (Subdivide.insAfter j [n + 1, n + 3] (f.1.filter (· < n)), subItems j (f.1.filter (· < n)) f.2.1, f.2.2)

variable (r : Record) (j c : ℕ)

/-- The dart paired with `j`. -/
def subB : ℕ := r.graph.right.getD j 0

/-- **The dart code after the subdivision** of the edge of `j`, the new corner names `c`, `c + 1`. -/
def subGraph : DartCode where
  count := r.graph.count + 4
  left := (List.range r.graph.count).map (fun i => subShift r.graph.count (r.graph.left.getD i 0)) ++
    [r.graph.count + 1, r.graph.count, r.graph.count + 3, r.graph.count + 2]
  right := (List.range r.graph.count).map (fun i =>
      if i = j then r.graph.count
      else if i = r.subB j ∧ r.graph.right.getD i 0 = j then r.graph.count + 3
      else subShift r.graph.count (r.graph.right.getD i 0)) ++
    [j, r.graph.count + 2, r.graph.count + 1, r.subB j]
  shore := subExt r.graph.shore false r.graph.count
    [!r.graph.shore.getD j false, !r.graph.shore.getD j false, r.graph.shore.getD j false,
      r.graph.shore.getD j false]
  shaded := subExt r.graph.shaded false r.graph.count
    [!r.graph.shaded.getD j false, r.graph.shaded.getD j false, !r.graph.shaded.getD j false,
      r.graph.shaded.getD j false]
  cornerNames := subExt r.graph.cornerNames 0 r.graph.count [0, c, 0, c + 1]

/-- **The record with the edge of the dart `j` subdivided by two vertices of degree two**, with the corner names `c`,
`c + 1` at the new vertices. -/
def subdivide : Record where
  graph := r.subGraph j c
  vertexTrees := r.vertexTrees ++ [(r.graph.count + 1, .equality .nil), (r.graph.count + 3, .equality .nil)]
  stretches := r.stretches.map fun s => (subKey r.graph.count (r.subB j) s.1, s.2)
  faces := r.faces.map (subFace r.graph.count j)
  program := r.program
  exprs := r.exprs
  forms := r.forms
  q := r.q

@[simp] theorem subdivide_count : (r.subdivide j c).graph.count = r.graph.count + 4 := rfl
@[simp] theorem subdivide_program : (r.subdivide j c).program = r.program := rfl
@[simp] theorem subdivide_exprs : (r.subdivide j c).exprs = r.exprs := rfl
@[simp] theorem subdivide_forms : (r.subdivide j c).forms = r.forms := rfl

end Record

/-- **The enumeration of the darts after the subdivision**: the old darts as before, the new dart `inr i` at
`m + i`. -/
def _root_.Equiv.subdivide {Dt : Type} {m : ℕ} (e : Dt ≃ Fin m) : Dt ⊕ Fin 4 ≃ Fin (m + 4) :=
  (Equiv.sumCongr e (Equiv.refl (Fin 4))).trans finSumFinEquiv

@[simp] theorem Equiv.subdivide_inl {Dt : Type} {m : ℕ} (e : Dt ≃ Fin m) (x : Dt) :
    ((e.subdivide) (.inl x)).val = (e x).val := by
  simp [Equiv.subdivide]

@[simp] theorem Equiv.subdivide_inr {Dt : Type} {m : ℕ} (e : Dt ≃ Fin m) (i : Fin 4) :
    ((e.subdivide) (.inr i)).val = m + i.val := by
  simp [Equiv.subdivide]

end SymPlGH.Paper.Section14Record
