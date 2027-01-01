module

public import SymPlGH.Reduction.OracleTM2ConfigurationEncoding
public import SymPlGH.Complexity.Structured.FinitePiGet
public import SymPlGH.Complexity.Structured.DependentEncodingCast
public import SymPlGH.Complexity.Structured.OfPolytime
public import SymPlGH.Complexity.Structured.FramedListSelect
public import SymPlGH.Complexity.Structured.FramedListDropPrefix
public import SymPlGH.Complexity.Structured.Constant
public import SymPlGH.Complexity.Structured.ProductRouting

/-!
# Physical reads from a fixed machine stack

The designated stack is selected from the dependent finite-Pi table. The
fixed stack enumeration does not change the bits of the selected word.
Head inspection and tail removal then use the framed-list machines.
-/

@[expose] public section

namespace PlanarHom.Complexity.OracleTM2

open SymPlGH
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

theorem dependent_value_reindex
    {Index : Type} {α : Index → Type}
    (values : (index : Index) → α index)
    {first second : Index} (h : first = second) :
    h ▸ values first = values second := by
  cases h
  rfl

/-- A fixed stack can be read in physical polynomial time from the
dependent family of all stacks. -/
noncomputable def stackReadProgram (m : OracleTM2)
    (k : m.core.tm.K) :
    Program
      ((j : m.core.tm.K) → List (m.core.tm.Γ j))
      (List (m.core.tm.Γ k))
      (stackBitEncoding m)
      (listBitEncoding (symbolBitEncoding m k)) := by
  let e := stackIndexEquiv m
  let item : (index : Fin (stackCount m)) →
      SymPlGH.BitEncoding
        (List (m.core.tm.Γ (e.symm index))) :=
    fun index => listBitEncoding (symbolBitEncoding m (e.symm index))
  let wordEncoding : (j : m.core.tm.K) →
      SymPlGH.BitEncoding (List (m.core.tm.Γ j)) :=
    fun j => listBitEncoding (symbolBitEncoding m j)
  let h : e.symm (e k) = k := e.symm_apply_apply k
  let raw : Program _ _ (stackTableBitEncoding m)
      (listBitEncoding (symbolBitEncoding m k)) :=
    (dependentCastProgram wordEncoding h).comp
      (finitePiGet item (e k))
  have input_encode
      (values : (j : m.core.tm.K) → List (m.core.tm.Γ j)) :
      (stackTableBitEncoding m).encode ((stackTableEquiv m) values) =
        (stackBitEncoding m).encode values := rfl
  have output_encode
      (values : (j : m.core.tm.K) → List (m.core.tm.Γ j)) :
      (listBitEncoding (symbolBitEncoding m k)).encode
        (raw.run ((stackTableEquiv m) values)) =
      (listBitEncoding (symbolBitEncoding m k)).encode (values k) := by
    change (listBitEncoding (symbolBitEncoding m k)).encode
      (h ▸ values (e.symm (e k))) = _
    rw [dependent_value_reindex values h]
  exact Program.ofPolytime
    (stackBitEncoding m)
    (listBitEncoding (symbolBitEncoding m k))
    (fun values => values k)
    (PolytimeComputable.transport_encoding
      (stackTableEquiv m) (fun values => values k)
      input_encode output_encode raw.polytime)

/-- Running `m.stackReadProgram` on `values` returns `values k`. -/
@[simp] theorem stackReadProgram_run (m : OracleTM2)
    (k : m.core.tm.K)
    (values : (j : m.core.tm.K) → List (m.core.tm.Γ j)) :
    (m.stackReadProgram k).run values = values k :=
  rfl

/-- Read the optional top symbol of a fixed stack. -/
noncomputable def stackHeadProgram (m : OracleTM2)
    (k : m.core.tm.K) :
    Program
      ((j : m.core.tm.K) → List (m.core.tm.Γ j))
      (Option (m.core.tm.Γ k))
      (stackBitEncoding m)
      (optionBitEncoding (symbolBitEncoding m k)) :=
  (selectOptionalFramedList (symbolBitEncoding m k)).comp
    ((constant (stackBitEncoding m)
        natBitEncoding 0).fanout (m.stackReadProgram k))

/-- The program reads the top of stack `k`. -/
@[simp] theorem stackHeadProgram_run (m : OracleTM2)
    (k : m.core.tm.K)
    (values : (j : m.core.tm.K) → List (m.core.tm.Γ j)) :
    (m.stackHeadProgram k).run values = (values k).head? := by
  simp only [stackHeadProgram, Program.comp_run,
    Program.fanout_run, constant_run, stackReadProgram_run,
    selectOptionalFramedList_run]
  cases values k <;> rfl

/-- Copy the tail of a fixed stack, leaving the input table untouched. -/
noncomputable def stackTailProgram (m : OracleTM2)
    (k : m.core.tm.K) :
    Program
      ((j : m.core.tm.K) → List (m.core.tm.Γ j))
      (List (m.core.tm.Γ k))
      (stackBitEncoding m)
      (listBitEncoding (symbolBitEncoding m k)) :=
  (dropFirstFramedList (symbolBitEncoding m k)).comp
    (m.stackReadProgram k)

/-- Running `m.stackTailProgram` on `values` returns `(values k).tail`. -/
@[simp] theorem stackTailProgram_run (m : OracleTM2)
    (k : m.core.tm.K)
    (values : (j : m.core.tm.K) → List (m.core.tm.Γ j)) :
    (m.stackTailProgram k).run values = (values k).tail := by
  simp only [stackTailProgram, Program.comp_run,
    stackReadProgram_run, dropFirstFramedList_run]
  cases values k <;> rfl

end PlanarHom.Complexity.OracleTM2
