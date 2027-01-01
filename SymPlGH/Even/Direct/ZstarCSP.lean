module

public import SymPlGH.Even.Direct.ZstarValues

/-!
# `Z_*` as the projection of a bounded-arity constraint instance, and its witness frame

See Section 21.

The variables are the `n` record variables followed by one block of `Q = ∑_c q_c` auxiliary
variables for every node of the word program, holding the slot images of its value. The
tables (`RecordLayout.groups`, five groups of arities `Q`, `1`, `2Q`, `3Q`, `Q + 1`):

* every occurrence: its slot images form a list of `S_f`;
* every start: its label is a position of its code;
* every node: its block is the value of the node from the blocks of its children (a leaf
  reads the slot images of its occurrence), the children ranging over their value sets;
* the root: its block is the unit list;
* every circle: the slot image of its accumulated word at the start of the cut is the start.

`zstar_iff` proves that `Z_*` is the projection of the solutions onto the record variables
(the auxiliary blocks are forced to the values of the nodes), and `zstarFrame` prints a
witness frame of `Z_*` with the Mal'tsev constraint fold `malTsevConstraintFoldProgram`, every table being preserved by a
slot operation closed on the layout (`groups_spec`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Core SymPlGH.Complexity.Structured
open scoped Classical

variable {d : ℕ}

/-- The group word value at an address beyond the words is one. -/
theorem groupWordValue_of_ge {G : Type} [Group G] (words : List GroupWordNode) (leaf : ℕ → G) (a : ℕ)
    (ha : words.length ≤ a) : groupWordValue words leaf a = 1 := by
  unfold groupWordValue
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_none]
  · rfl
  · rw [groupWordValuesFrom_eq,length_snocFold]
    simpa using ha

namespace RecordLayout

variable {σ : SlotFrame d} {n : ℕ} (L : RecordLayout σ n)

/-! ## The instance -/

/-- The slot variable of a block coordinate. -/
def slotVar (f : Fin L.occurrences) (p : (c : Fin σ.codes) × Fin (σ.size c)) : Fin n := L.slot f p.1 p.2

/-- The slot variables of an occurrence, in block order. -/
def slotIdx (f : Fin L.occurrences) : List ℕ := List.ofFn fun t => (L.slotVar f (σ.blockSlot t)).val

/-- The auxiliary block of the node at the address `a`. -/
def auxIdx (_L : RecordLayout σ n) (a : ℕ) : List ℕ := List.ofFn fun t : Fin σ.blockSize => n + (t.val + σ.blockSize * a)

/-- An entry of the constraint instance: a list of variables and the allowed rows. -/
abbrev Entry (d : ℕ) := List ℕ × List (List (Fin d))

/-- The entries of the occurrences: their slot variables and the blocks of their allowed sets. -/
def occEntries : List (Entry d) :=
  (List.finRange L.occurrences).map fun f => (L.slotIdx f,(L.allowedSet f).toList.map σ.block)

/-- The entries of the starts: the start variable and the embedded colours of its code. -/
def startEntries : List (Entry d) :=
  (List.finRange L.starts).map fun s =>
    ([(L.start s).val],(List.finRange (σ.size (L.code s))).map fun x => [σ.embed _ x])

/-- The unary entries of the node at the address `a`. -/
def nodeQ (a : ℕ) : GroupWordNode → List (Entry d)
  | .one => [(L.auxIdx a,[σ.block 1])]
  | .leaf f => if f < L.occurrences then [] else [(L.auxIdx a,[σ.block 1])]
  | _ => []

/-- The binary entries of the node at the address `a`. -/
def node2Q (a : ℕ) : GroupWordNode → List (Entry d)
  | .leaf f => if h : f < L.occurrences then
      [(L.auxIdx a ++ L.slotIdx ⟨f,h⟩,(L.allowedSet ⟨f,h⟩).toList.map fun g => σ.block g ++ σ.block g)] else []
  | .inv b => [(L.auxIdx b ++ L.auxIdx a,(L.valueSet b).toList.map fun x => σ.block x ++ σ.block x⁻¹)]
  | _ => []

/-- The ternary entries of the node at the address `a`. -/
def node3Q (a : ℕ) : GroupWordNode → List (Entry d)
  | .mul b c => [(L.auxIdx b ++ L.auxIdx c ++ L.auxIdx a,
      (L.valueSet b ×ˢ L.valueSet c).toList.map fun p => σ.block p.1 ++ σ.block p.2 ++ σ.block (p.1 * p.2))]
  | _ => []

/-- The entry of the root, which forces its value to be one. -/
def rootEntries : List (Entry d) :=
  if L.root < L.words.length then [(L.auxIdx L.root,[σ.block 1])] else []

/-- The rows of a circle: lists of the value set of its word fixing a position. -/
def circleRows (w : ℕ) (s : Fin L.starts) : List (List (Fin d)) :=
  (Finset.univ.filter fun p : σ.SlotList × Fin (σ.size (L.code s)) =>
      p.1 ∈ L.valueSet w ∧ p.1 (L.code s) p.2 = p.2).toList.map fun p => σ.block p.1 ++ [σ.embed _ p.2]

/-- The entry of a circle, from the rows of the circle. -/
def circleEntry (circle : ℕ × Fin L.starts) : List (Entry d) :=
  if circle.1 < L.words.length then [(L.auxIdx circle.1 ++ [(L.start circle.2).val],L.circleRows circle.1 circle.2)]
  else []

/-- The five groups of the instance. -/
def groups : List (ConstraintGroup d) :=
  [(σ.blockSize,L.occEntries ++ (List.range L.words.length).flatMap (fun a => L.nodeQ a (L.words.getD a .one)) ++
      L.rootEntries),
    (1,L.startEntries),
    (σ.blockSize + σ.blockSize,(List.range L.words.length).flatMap fun a => L.node2Q a (L.words.getD a .one)),
    (σ.blockSize + σ.blockSize + σ.blockSize,
      (List.range L.words.length).flatMap fun a => L.node3Q a (L.words.getD a .one)),
    (σ.blockSize + 1,L.circles.flatMap L.circleEntry)]

/-- The number of variables of the instance. -/
abbrev cspArity : ℕ := n + L.words.length * σ.blockSize

/-! ## Reading keys -/

/-- The projected key of a list of in-range indices is the list of the values. -/
theorem key_ofFn {N m : ℕ} (default : Fin d) (τ : Fin N → Fin d) (ι : Fin m → ℕ) (h : ∀ t, ι t < N) :
    malTsevProjectedKey default (List.ofFn ι) (List.ofFn τ) = List.ofFn fun t => τ ⟨ι t,h t⟩ := by
  unfold malTsevProjectedKey
  rw [List.map_ofFn]
  congr 1
  funext t
  simp [List.getElem?_ofFn,h t]

/-! ## The canonical extension -/

/-- The values of the nodes at the lists of an assignment. -/
abbrev value (lists : Fin L.occurrences → σ.SlotList) (a : ℕ) : σ.SlotList :=
  groupWordValue L.words (L.leafOf lists) a

/-- An assignment extended by the blocks of the values of the nodes. -/
def extend (z : Fin n → Fin d) (lists : Fin L.occurrences → σ.SlotList) : Fin L.cspArity → Fin d :=
  Fin.append z fun k => σ.blockEntry (L.value lists (finProdFinEquiv.symm k).1) (σ.blockSlot (finProdFinEquiv.symm k).2)

end RecordLayout

end SymPlGH.Record.Direct
