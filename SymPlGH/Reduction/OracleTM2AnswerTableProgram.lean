module

public import SymPlGH.Reduction.OracleTM2AnswerStackProgram
public import SymPlGH.Complexity.Structured.FinitePiSet
public import SymPlGH.Complexity.Structured.ProductRouting
public import SymPlGH.Complexity.Structured.OfPolytime

/-!
# Physical answer-stack replacement in the dependent table

A raw Boolean answer is mapped through the fixed answer alphabet and then
replaces the designated stack in the finite-Pi configuration table.
-/

@[expose] public section

namespace PlanarHom.Complexity.OracleTM2

open SymPlGH
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

theorem OracleTM2AnswerTableProgram.map_cast
    {K : Type} {Γ : K → Type} {a b : K}
    (h : a = b) (f : Bool → Γ a) (bits : List Bool) :
    bits.map (fun bit => h ▸ f bit) =
      h ▸ bits.map f := by
  cases h
  rfl
open OracleTM2AnswerTableProgram

theorem update_cast
    {K : Type} {Γ : K → Type} [DecidableEq K]
    (values : (k : K) → Γ k) {a b : K}
    (h : a = b) (value : Γ b) :
    Function.update values a (h.symm ▸ value) =
      Function.update values b value := by
  cases h
  rfl

/-- The fixed alphabet conversion at the enumerated answer-stack index. -/
noncomputable def indexedAnswerWordProgram (m : OracleTM2) :
    Program (List Bool)
      (List (m.core.tm.Γ
        ((stackIndexEquiv m).symm ((stackIndexEquiv m) m.answerStack))))
      bitstringEncoding
      (listBitEncoding
        (symbolBitEncoding m
          ((stackIndexEquiv m).symm
            ((stackIndexEquiv m) m.answerStack)))) := by
  classical
  let e := stackIndexEquiv m
  let h : m.answerStack = e.symm (e m.answerStack) :=
    (e.symm_apply_apply m.answerStack).symm
  letI := m.finiteAlphabet (e.symm (e m.answerStack))
  let lookup :=
    fixedFiniteValueTableProgram
      boolBitEncoding
      (symbolBitEncoding m (e.symm (e m.answerStack)))
      ([false, true] : List Bool)
      (fun bit => h ▸ m.answerAlphabet.symm bit)
      (h ▸ m.answerAlphabet.symm false)
  exact (mapFramedList lookup).comp frameBoolList

/-- The answer word program writes each bit in the answer alphabet. -/
@[simp] theorem indexedAnswerWordProgram_run (m : OracleTM2)
    (bits : List Bool) :
    (m.indexedAnswerWordProgram).run bits =
      bits.map (fun bit =>
        ((stackIndexEquiv m).symm_apply_apply m.answerStack).symm ▸
          m.answerAlphabet.symm bit) := by
  classical
  let e := stackIndexEquiv m
  let h : m.answerStack = e.symm (e m.answerStack) :=
    (e.symm_apply_apply m.answerStack).symm
  letI := m.finiteAlphabet (e.symm (e m.answerStack))
  let lookup :=
    fixedFiniteValueTableProgram
      boolBitEncoding
      (symbolBitEncoding m (e.symm (e m.answerStack)))
      ([false, true] : List Bool)
      (fun bit => h ▸ m.answerAlphabet.symm bit)
      (h ▸ m.answerAlphabet.symm false)
  change ((mapFramedList lookup).comp frameBoolList).run bits = _
  simp only [Program.comp_run, frameBoolList_run,
    mapFramedList_run]
  apply List.map_congr_left
  intro bit hmem
  exact fixedFiniteValueTableProgram_mem
    boolBitEncoding
    (symbolBitEncoding m (e.symm (e m.answerStack)))
    ([false, true] : List Bool)
    (fun bit => h ▸ m.answerAlphabet.symm bit)
    (h ▸ m.answerAlphabet.symm false)
    bit (by cases bit <;> simp)

/-- On the enumerated table, replace only the answer-stack entry. -/
noncomputable def answerTableProgram (m : OracleTM2) :
    Program
      (((index : Fin (stackCount m)) →
        List (m.core.tm.Γ ((stackIndexEquiv m).symm index))) ×
        List Bool)
      ((index : Fin (stackCount m)) →
        List (m.core.tm.Γ ((stackIndexEquiv m).symm index)))
      (prodBitEncoding (stackTableBitEncoding m) bitstringEncoding)
      (stackTableBitEncoding m) := by
  let e := stackIndexEquiv m
  let item : (index : Fin (stackCount m)) →
      SymPlGH.BitEncoding
        (List (m.core.tm.Γ (e.symm index))) :=
    fun index => listBitEncoding (symbolBitEncoding m (e.symm index))
  exact (finitePiSet item (e m.answerStack)).comp
    ((Program.identity (stackTableBitEncoding m)).parallel
      m.indexedAnswerWordProgram)

/-- Running `m.answerTableProgram` on `(table, bits)` returns `Function.update table
    ((stackIndexEquiv m) m.answerStack) (m.indexedAnswerWordProgram.run bits)`. -/
@[simp] theorem answerTableProgram_run (m : OracleTM2)
    (table : (index : Fin (stackCount m)) →
      List (m.core.tm.Γ ((stackIndexEquiv m).symm index)))
    (bits : List Bool) :
    m.answerTableProgram.run (table, bits) =
      Function.update table
        ((stackIndexEquiv m) m.answerStack)
        (m.indexedAnswerWordProgram.run bits) :=
  rfl

/-- Replace the designated answer stack in the original dependent family.
The finite enumeration only changes how the same physical table bits are
interpreted. -/
noncomputable def answerStacksProgram (m : OracleTM2) :
    Program
      (((k : m.core.tm.K) → List (m.core.tm.Γ k)) × List Bool)
      ((k : m.core.tm.K) → List (m.core.tm.Γ k))
      (prodBitEncoding (stackBitEncoding m) bitstringEncoding)
      (stackBitEncoding m) := by
  classical
  let e := stackIndexEquiv m
  let h : e.symm (e m.answerStack) = m.answerStack :=
    e.symm_apply_apply m.answerStack
  let raw := m.answerTableProgram
  let inputMap :
      (((k : m.core.tm.K) → List (m.core.tm.Γ k)) × List Bool) →
      (((index : Fin (stackCount m)) →
        List (m.core.tm.Γ (e.symm index))) × List Bool) :=
    fun pair => ((stackTableEquiv m) pair.1, pair.2)
  have input_encode
      (pair : ((k : m.core.tm.K) → List (m.core.tm.Γ k)) × List Bool) :
      (prodBitEncoding (stackTableBitEncoding m) bitstringEncoding).encode
        (inputMap pair) =
      (prodBitEncoding (stackBitEncoding m) bitstringEncoding).encode
        pair := rfl
  have output_encode
      (pair : ((k : m.core.tm.K) → List (m.core.tm.Γ k)) × List Bool) :
      (stackTableBitEncoding m).encode
        (raw.run (inputMap pair)) =
      (stackBitEncoding m).encode
        (Function.update pair.1 m.answerStack
          (pair.2.map m.answerAlphabet.symm)) := by
    rw [answerTableProgram_run]
    change (stackTableBitEncoding m).encode
      (Function.update ((stackTableEquiv m) pair.1)
        (e m.answerStack) (m.indexedAnswerWordProgram.run pair.2)) =
      (stackTableBitEncoding m).encode
        ((stackTableEquiv m)
          (Function.update pair.1 m.answerStack
            (pair.2.map m.answerAlphabet.symm)))
    congr 1
    rw [indexedAnswerWordProgram_run]
    rw [map_cast h.symm m.answerAlphabet.symm pair.2]
    have hreindex := Function.piCongrLeft'_update
      (fun k : m.core.tm.K => List (m.core.tm.Γ k))
      e pair.1 (e m.answerStack)
      (h.symm ▸ pair.2.map m.answerAlphabet.symm)
    change (stackTableEquiv m)
      (Function.update pair.1 (e.symm (e m.answerStack))
        (h.symm ▸ pair.2.map m.answerAlphabet.symm)) =
      Function.update ((stackTableEquiv m) pair.1)
        (e m.answerStack)
        (h.symm ▸ pair.2.map m.answerAlphabet.symm) at hreindex
    change Function.update ((stackTableEquiv m) pair.1)
      (e m.answerStack) (h.symm ▸ pair.2.map m.answerAlphabet.symm) =
      (stackTableEquiv m)
        (Function.update pair.1 m.answerStack
          (pair.2.map m.answerAlphabet.symm))
    rw [← hreindex, update_cast pair.1 h
      (pair.2.map m.answerAlphabet.symm)]
  exact Program.ofPolytime
    (prodBitEncoding (stackBitEncoding m) bitstringEncoding)
    (stackBitEncoding m)
    (fun pair => Function.update pair.1 m.answerStack
      (pair.2.map m.answerAlphabet.symm))
    (PolytimeComputable.transport_encoding
      inputMap
      (fun pair => Function.update pair.1 m.answerStack
        (pair.2.map m.answerAlphabet.symm))
      input_encode output_encode raw.polytime)

/-- Running `m.answerStacksProgram` on `(stackValues, bits)` returns `Function.update stackValues
    m.answerStack (bits.map m.answerAlphabet.symm)`. -/
@[simp] theorem answerStacksProgram_run (m : OracleTM2)
    (stackValues : (k : m.core.tm.K) → List (m.core.tm.Γ k))
    (bits : List Bool) :
    m.answerStacksProgram.run (stackValues, bits) =
      Function.update stackValues m.answerStack
        (bits.map m.answerAlphabet.symm) :=
  rfl

end PlanarHom.Complexity.OracleTM2
