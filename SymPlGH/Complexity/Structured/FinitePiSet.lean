module

public import SymPlGH.Complexity.Structured.FramedListFixedReplace
public import SymPlGH.Complexity.Structured.OfPolytime
public import SymPlGH.Encoding.FinitePi

/-!
# Physical replacement of a dependent finite-table cell

The finite-Pi encoding is a framed list of opaque cell words. Replacing a
fixed cell therefore requires only a framed-list edit; the cell's value is
never decoded by the machine.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

theorem payloads_update
    {n : ℕ} {α : Fin n → Type}
    (item : (index : Fin n) → BitEncoding (α index))
    (index : Fin n)
    (table : (index : Fin n) → α index)
    (replacement : α index) :
    List.ofFn (fun i => (item i).encode
      (Function.update table index replacement i)) =
    (List.ofFn (fun i => (item i).encode (table i))).set
      index.val ((item index).encode replacement) := by
  classical
  apply List.ext_getElem
  · simp
  · intro j hj₁ hj₂
    have hj : j < n := by simpa using hj₁
    simp only [List.getElem_ofFn, List.getElem_set]
    by_cases h : index.val = j
    · have hfin : index = (⟨j, hj⟩ : Fin n) := Fin.ext h
      subst hfin
      simp
    · have hfin : index ≠ (⟨j, hj⟩ : Fin n) := by
        intro heq
        exact h (congrArg Fin.val heq)
      simp [h, Function.update, Ne.symm hfin]

/-- Replace a selected dependent cell using a standard-TM2 framed-list
machine with a polynomial-time bound. -/
noncomputable def finitePiSet
    {n : ℕ} {α : Fin n → Type}
    (item : (index : Fin n) → BitEncoding (α index))
    (index : Fin n) :
    Program (((index : Fin n) → α index) × α index)
      ((index : Fin n) → α index)
      (prodBitEncoding (finitePiBitEncoding item) (item index))
      (finitePiBitEncoding item) := by
  let payloads : ((index : Fin n) → α index) →
      List (List Bool) :=
    fun table => List.ofFn (fun i => (item i).encode (table i))
  let raw := replaceFixedFramedList bitstringEncoding index.val
  let inputMap : (((index : Fin n) → α index) × α index) →
      List (List Bool) × List Bool :=
    fun pair => (payloads pair.1, (item index).encode pair.2)
  have input_encode
      (pair : ((index : Fin n) → α index) × α index) :
      (prodBitEncoding
        (listBitEncoding bitstringEncoding)
        bitstringEncoding).encode (inputMap pair) =
      (prodBitEncoding
        (finitePiBitEncoding item)
        (item index)).encode pair := rfl
  have output_encode
      (pair : ((index : Fin n) → α index) × α index) :
      (listBitEncoding bitstringEncoding).encode
        (raw.run (inputMap pair)) =
      (finitePiBitEncoding item).encode
        (Function.update pair.1 index pair.2) := by
    change (listBitEncoding bitstringEncoding).encode
      ((payloads pair.1).take index.val ++
        (item index).encode pair.2 ::
          (payloads pair.1).drop (index.val + 1)) = _
    rw [← List.set_eq_take_cons_drop
      ((item index).encode pair.2)
      (show index.val < (payloads pair.1).length by simp [payloads])]
    rw [← payloads_update item index pair.1 pair.2]
    rfl
  exact Program.ofPolytime
    (prodBitEncoding (finitePiBitEncoding item) (item index))
    (finitePiBitEncoding item)
    (fun pair => Function.update pair.1 index pair.2)
    (SymPlGH.Complexity.PolytimeComputable.transport_encoding
      inputMap
      (fun pair => Function.update pair.1 index pair.2)
      input_encode output_encode raw.polytime)

/-- The program replaces the cell at the fixed index by the replacement. -/
@[simp] theorem finitePiSet_run
    {n : ℕ} {α : Fin n → Type}
    (item : (index : Fin n) → BitEncoding (α index))
    (index : Fin n)
    (table : (index : Fin n) → α index)
    (replacement : α index) :
    (finitePiSet item index).run (table, replacement) =
      Function.update table index replacement :=
  rfl

end SymPlGH.Complexity.Structured
