module

public import SymPlGH.Reduction.OracleTM2StackReadProgram
public import SymPlGH.Complexity.Structured.FinitePiSet

/-!
# Physical overwrite of one fixed machine stack

The selected dependent table cell is replaced by a new encoded stack word.
The input alphabet and all other stacks are copied as opaque frames; the
fixed stack enumeration changes no physical codeword.
-/

@[expose] public section

namespace PlanarHom.Complexity.OracleTM2

open SymPlGH
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

/-- Overwrite one fixed stack in polynomial time on the encoded dependent
stack family. -/
noncomputable def stackWriteProgram (m : OracleTM2)
    (k : m.core.tm.K) :
    Program
      (((j : m.core.tm.K) → List (m.core.tm.Γ j)) ×
        List (m.core.tm.Γ k))
      ((j : m.core.tm.K) → List (m.core.tm.Γ j))
      (prodBitEncoding (stackBitEncoding m)
        (listBitEncoding (symbolBitEncoding m k)))
      (stackBitEncoding m) := by
  classical
  let e := stackIndexEquiv m
  let item : (index : Fin (stackCount m)) →
      SymPlGH.BitEncoding
        (List (m.core.tm.Γ (e.symm index))) :=
    fun index => listBitEncoding (symbolBitEncoding m (e.symm index))
  let wordEncoding : (j : m.core.tm.K) →
      SymPlGH.BitEncoding (List (m.core.tm.Γ j)) :=
    fun j => listBitEncoding (symbolBitEncoding m j)
  let h : e.symm (e k) = k := e.symm_apply_apply k
  let indexed := dependentCastProgram wordEncoding h.symm
  let raw : Program _ _
      (prodBitEncoding (stackTableBitEncoding m)
        (listBitEncoding (symbolBitEncoding m k)))
      (stackTableBitEncoding m) :=
    (finitePiSet item (e k)).comp
      ((Program.identity (stackTableBitEncoding m)).parallel indexed)
  let inputMap :
      (((j : m.core.tm.K) → List (m.core.tm.Γ j)) ×
        List (m.core.tm.Γ k)) →
      (((index : Fin (stackCount m)) →
        List (m.core.tm.Γ (e.symm index))) ×
        List (m.core.tm.Γ k)) :=
    fun pair => ((stackTableEquiv m) pair.1, pair.2)
  have input_encode
      (pair : ((j : m.core.tm.K) → List (m.core.tm.Γ j)) ×
        List (m.core.tm.Γ k)) :
      (prodBitEncoding (stackTableBitEncoding m)
        (listBitEncoding (symbolBitEncoding m k))).encode
          (inputMap pair) =
      (prodBitEncoding (stackBitEncoding m)
        (listBitEncoding (symbolBitEncoding m k))).encode pair := rfl
  have output_encode
      (pair : ((j : m.core.tm.K) → List (m.core.tm.Γ j)) ×
        List (m.core.tm.Γ k)) :
      (stackTableBitEncoding m).encode
        (raw.run (inputMap pair)) =
      (stackBitEncoding m).encode
        (Function.update pair.1 k pair.2) := by
    change (stackTableBitEncoding m).encode
      (Function.update ((stackTableEquiv m) pair.1)
        (e k) (h.symm ▸ pair.2)) =
      (stackTableBitEncoding m).encode
        ((stackTableEquiv m) (Function.update pair.1 k pair.2))
    congr 1
    have hreindex := Function.piCongrLeft'_update
      (fun j : m.core.tm.K => List (m.core.tm.Γ j))
      e pair.1 (e k) (h.symm ▸ pair.2)
    change (stackTableEquiv m)
      (Function.update pair.1 (e.symm (e k))
        (h.symm ▸ pair.2)) =
      Function.update ((stackTableEquiv m) pair.1)
        (e k) (h.symm ▸ pair.2) at hreindex
    rw [← hreindex, dependentUpdate_cast pair.1 h pair.2]
  exact Program.ofPolytime
    (prodBitEncoding (stackBitEncoding m)
      (listBitEncoding (symbolBitEncoding m k)))
    (stackBitEncoding m)
    (fun pair => Function.update pair.1 k pair.2)
    (PolytimeComputable.transport_encoding
      inputMap (fun pair => Function.update pair.1 k pair.2)
      input_encode output_encode raw.polytime)

/-- The write program replaces stack `k` by a word. -/
@[simp] theorem stackWriteProgram_run (m : OracleTM2)
    (k : m.core.tm.K)
    (values : (j : m.core.tm.K) → List (m.core.tm.Γ j))
    (word : List (m.core.tm.Γ k)) :
    (m.stackWriteProgram k).run (values, word) =
      Function.update values k word :=
  rfl

end PlanarHom.Complexity.OracleTM2
