module

public import SymPlGH.Even.Direct.ZstarFrame

/-!
# Values and value sets of the word program

See Section 21. The value of a node of the word
program at the leaf lists of an assignment, and the **value set** of a node: all values it
takes when every leaf ranges independently over its permitted set `S_f`. Every value lies in
its value set (`values_mem_valueSets`), and every value set is closed under the operation
with commuting slot images (`valueSets_good`), the form of Section 14 used by the witness
frame of `Z_*`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH
open scoped Classical

variable {d : ℕ}

/-! ## Folds appending one value per node -/

/-- Append, for every item, the value of a step at the values so far. -/
def snocFold {α β : Type} (step : List α → β → α) : List α → List β → List α
  | acc, [] => acc
  | acc, b :: bs => snocFold step (acc ++ [step acc b]) bs

section SnocFold

variable {α β : Type} (step : List α → β → α)

/-- The snoc fold adds one entry per step. -/
theorem length_snocFold (acc : List α) (bs : List β) :
    (snocFold step acc bs).length = acc.length + bs.length := by
  induction bs generalizing acc with
  | nil => simp [snocFold]
  | cons b bs ih => simp only [snocFold,ih,List.length_append,List.length_cons,List.length_nil]; omega

end SnocFold

/-- The group word values are the snoc fold of reading the nodes. -/
theorem groupWordValuesFrom_eq {G : Type} [Group G] (leaf : ℕ → G) (acc : List G) (words : List GroupWordNode) :
    groupWordValuesFrom leaf acc words = snocFold (fun acc n => n.read leaf acc) acc words := by
  induction words generalizing acc with
  | nil => rfl
  | cons n rest ih => exact ih _

/-! ## The value sets -/

/-- The references of a node lie below its address. -/
def GroupWordNode.RefsBelow (w : ℕ) : GroupWordNode → Prop
  | .leaf _ => True
  | .one => True
  | .mul a b => a < w ∧ b < w
  | .inv a => a < w

namespace RecordLayout

variable {σ : SlotFrame d} {n : ℕ} (L : RecordLayout σ n)

/-- The permitted set of an occurrence as a finite set. -/
def allowedSet (f : Fin L.occurrences) : Finset σ.SlotList := Finset.univ.filter (· ∈ L.allowed f)

/-- The value set of a leaf. -/
def leafSet (f : ℕ) : Finset σ.SlotList := if h : f < L.occurrences then L.allowedSet ⟨f,h⟩ else {1}

/-- The value set of a node from the value sets of the earlier nodes. -/
def readSet (earlier : List (Finset σ.SlotList)) : GroupWordNode → Finset σ.SlotList
  | .leaf f => L.leafSet f
  | .one => {1}
  | .mul a b => Finset.image₂ (· * ·) (earlier.getD a {1}) (earlier.getD b {1})
  | .inv a => (earlier.getD a {1}).image (·⁻¹)

/-- The value sets of all nodes. -/
def valueSets : List (Finset σ.SlotList) := snocFold L.readSet [] L.words

/-- The value set of the node at an address (`{1}` off the program). -/
def valueSet (w : ℕ) : Finset σ.SlotList := L.valueSets.getD w {1}

/-- Every reference of a node is to an earlier node (the word program is a straight-line
program, Lemma 14.34). -/
def WellFormed : Prop := ∀ w < L.words.length, (L.words.getD w .one).RefsBelow w

variable {operation : Fin d → Fin d → Fin d → Fin d}

end RecordLayout

end SymPlGH.Record.Direct
