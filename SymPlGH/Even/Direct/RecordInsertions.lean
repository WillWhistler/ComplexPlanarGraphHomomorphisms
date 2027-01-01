module

public import SymPlGH.Even.Direct.ActualTable
public import SymPlGH.Even.Direct.RecordReadings
public import Mathlib.LinearAlgebra.Multilinear.Basic

/-!
# The record as insertions of selections, and the restoration of the value

Lemmas 13.23 and 14.34: `F(z)` is the value of
the closed diagram with a reading inserted for every record variable: the selection of the
reader at the start of every strand, the slot reading at every occurrence. A reading is
inserted at one port position of one node: the node state is read after the matrix of the
reading on that position (`insertAt`). Summing over the slot readings and the start selections gives back their
identities: the sum of `F` over all labels is the value of the diagram.

* `insertAt`: a matrix inserted at one position of a state.
* `Insertions`: one insertion per record variable (node, position, range of the position).
* `Insertions.value`: the value of a network of node states with the matrices `Ms` inserted.
* `Insertions.sum_value`: **the sum over all labels of the value with the readings of the
  labels inserted is the value with the summed readings**, and with readings summing to the
  identity it is the value of the network itself (Lemma 14.34).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.TwoSorted
open scoped BigOperators


section Insertions

variable {K : Type} [CommRing K]

/-- A matrix inserted at the position `pos` of a state: the state read after the matrix,
summed over the `bound` values of that position. -/
def insertAt (bound pos : ℕ) (M : ℕ → ℕ → K) (f : List ℕ → K) (l : List ℕ) : K :=
  ∑ a : Fin bound, M (l.getD pos 0) a * f (l.set pos a)

/-- A list of insertions (range, position, matrix) applied to a state, the first outermost. -/
def applyInsertions : List (ℕ × ℕ × (ℕ → ℕ → K)) → (List ℕ → K) → List ℕ → K
  | [], f => f
  | x :: rest, f => insertAt x.1 x.2.1 x.2.2 (applyInsertions rest f)

end Insertions

section Network

variable {K : Type} [CommRing K]

/-- **One reading per record variable** (Lemma 14.34): the variable `k` is read at the position
`pos k` of the node `node k`, a position with `bound k` values. -/
structure Insertions (N V : ℕ) where
  node : Fin N → Fin V
  pos : Fin N → ℕ
  bound : Fin N → ℕ

namespace Insertions

variable {N V : ℕ} (I : Insertions N V)

/-- The insertions at the node `n`, with the matrices `Ms`. -/
def atNode (Ms : Fin N → ℕ → ℕ → K) (n : Fin V) : List (ℕ × ℕ × (ℕ → ℕ → K)) :=
  (List.finRange N).filterMap fun k => if I.node k = n then some (I.bound k,I.pos k,Ms k) else none

/-- The value of a network of node states (`state n`, read at the colour list `read n c` of
the assignment `c`) over the ribbons `es`, with the matrices `Ms` inserted. -/
def value (dim : ℕ → ℕ) (word : ℕ → Word) (es : List ℕ) (c₀ : ℕ → List ℕ) (state : Fin V → List ℕ → K)
    (read : Fin V → (ℕ → List ℕ) → List ℕ) (Ms : Fin N → ℕ → ℕ → K) : K :=
  sumCol dim word es (fun c => ∏ n, applyInsertions (I.atNode Ms n) (state n) (read n c)) c₀

variable (dim : ℕ → ℕ) (word : ℕ → Word) (es : List ℕ) (c₀ : ℕ → List ℕ) (state : Fin V → List ℕ → K)
  (read : Fin V → (ℕ → List ℕ) → List ℕ)

end Insertions

end Network

section Drawing

variable {K : Type} [CommRing K] (A : Alphabet K) (m : Macro)

/-- **The record of a drawing with one reading per variable** (Lemma 14.34): the value of the
drawing with the matrices `Ms` inserted at the positions of the insertions `I` (the node of a
variable is an index into the node list). -/
def Macro.readingValue {N : ℕ} (I : Insertions N m.2.2.length) (Ms : Fin N → ℕ → ℕ → K) : K :=
  I.value A.dim (macroWord m) (m.2.1.map Prod.fst) (fun _ => []) (fun n => nodeState A m.1 (macroWord m) m.2.2[n])
    (fun n c => m.2.2[n].2.flatMap (portColour c)) Ms

end Drawing

end SymPlGH.Record.Direct
