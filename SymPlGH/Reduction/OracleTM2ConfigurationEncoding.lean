module

public import SymPlGH.Encoding.FinitePi
public import SymPlGH.Encoding.FiniteType
public import SymPlGH.Reduction.OracleTM2TranscriptReplay

/-!
# A bit encoding of finite oracle TM2 configurations

The configuration of a fixed oracle machine consists of a finite label,
a finite control state, and finitely many stacks over finite alphabets.
The dependent stack family is reindexed by the fixed enumeration of stack
names before applying the length-certified finite-table encoding.
-/

@[expose] public section

namespace PlanarHom.Complexity.OracleTM2

open SymPlGH

/-- The fixed number of physical stacks of an oracle machine. -/
def stackCount (m : OracleTM2) : ℕ :=
  @Fintype.card m.core.tm.K m.core.tm.kFin

/-- A fixed enumeration of the oracle machine's stack names. -/
noncomputable def stackIndexEquiv (m : OracleTM2) :
    m.core.tm.K ≃ Fin (stackCount m) := by
  letI := m.core.tm.kFin
  exact Fintype.equivFin _

/-- Reindex the dependent stack family by the fixed finite enumeration of
the machine's stack names. -/
noncomputable def stackTableEquiv (m : OracleTM2) :
    ((k : m.core.tm.K) → List (m.core.tm.Γ k)) ≃
      ((index : Fin (stackCount m)) →
        List (m.core.tm.Γ ((stackIndexEquiv m).symm index))) :=
  Equiv.piCongrLeft'
    (fun k : m.core.tm.K => List (m.core.tm.Γ k))
    (stackIndexEquiv m)

/-- The fixed Boolean code of one stack alphabet. -/
noncomputable def symbolBitEncoding (m : OracleTM2)
    (k : m.core.tm.K) :
    SymPlGH.BitEncoding (m.core.tm.Γ k) := by
  classical
  letI := m.finiteAlphabet k
  exact finiteTypeBitEncoding (m.core.tm.Γ k)

/-- All stacks of a fixed oracle machine, including an empty stack-index
type, have a self-delimiting Boolean encoding. -/
noncomputable def stackTableBitEncoding (m : OracleTM2) :
    SymPlGH.BitEncoding
      ((index : Fin (stackCount m)) →
        List (m.core.tm.Γ ((stackIndexEquiv m).symm index))) := by
  classical
  exact finitePiBitEncoding (fun index =>
    listBitEncoding
      (symbolBitEncoding m ((stackIndexEquiv m).symm index)))

/-- The bit encoding of the stack contents of an oracle TM2 machine. -/
noncomputable def stackBitEncoding (m : OracleTM2) :
    SymPlGH.BitEncoding
      ((k : m.core.tm.K) → List (m.core.tm.Γ k)) := by
  exact {
    encode := fun tableValue =>
      (stackTableBitEncoding m).encode ((stackTableEquiv m) tableValue)
    decode := fun bits =>
      ((stackTableBitEncoding m).decode bits).map (stackTableEquiv m).symm
    decode_encode := by
      intro tableValue
      simp
  }

/-- The stack-word size is exactly the size of the enumerated dependent
table, so table-cell size bounds apply without a second framing loss. -/
theorem stackBitEncoding_size (m : OracleTM2)
    (tableValue : (k : m.core.tm.K) → List (m.core.tm.Γ k)) :
    (stackBitEncoding m).size tableValue =
      (stackTableBitEncoding m).size
        ((stackTableEquiv m) tableValue) :=
  rfl

/-- The bit encoding of the label, the local state and the stacks of an oracle TM2 configuration. -/
noncomputable def cfgFieldsBitEncoding (m : OracleTM2) :
    SymPlGH.BitEncoding
      ((Option m.core.tm.Λ × m.core.tm.σ) ×
        ((k : m.core.tm.K) → List (m.core.tm.Γ k))) := by
  classical
  letI := m.core.tm.ΛFin
  letI := m.core.tm.σFin
  exact prodBitEncoding
    (prodBitEncoding
      (optionBitEncoding (finiteTypeBitEncoding m.core.tm.Λ))
      (finiteTypeBitEncoding m.core.tm.σ))
    (stackBitEncoding m)

/-- The full finite-control configuration encoding. It keeps the machine
label and state separate from the encoded dependent stack table. -/
noncomputable def cfgBitEncoding (m : OracleTM2) :
    SymPlGH.BitEncoding m.Cfg := by
  exact {
    encode := fun cfg =>
      (cfgFieldsBitEncoding m).encode ((cfg.l, cfg.var), cfg.stk)
    decode := fun bits => ((cfgFieldsBitEncoding m).decode bits).map
      (fun fields =>
        { l := fields.1.1
          var := fields.1.2
          stk := fields.2 })
    decode_encode := by
      intro cfg
      cases cfg
      simp
      rfl
  }

/-- The configuration codec is exactly the product codec on its three
physical components. -/
theorem cfgBitEncoding_size_eq_fields (m : OracleTM2)
    (cfg : m.Cfg) :
    (cfgBitEncoding m).size cfg =
      (cfgFieldsBitEncoding m).size
        ((cfg.l, cfg.var), cfg.stk) :=
  rfl

/-- The complete configuration word contains the entire framed family
of stacks. -/
theorem stack_size_le_cfg_size (m : OracleTM2)
    (cfg : m.Cfg) :
    (stackBitEncoding m).size cfg.stk ≤
      (cfgBitEncoding m).size cfg := by
  rw [cfgBitEncoding_size_eq_fields]
  classical
  letI := m.core.tm.ΛFin
  letI := m.core.tm.σFin
  change (stackBitEncoding m).size cfg.stk ≤
    (prodBitEncoding
      (prodBitEncoding
        (optionBitEncoding (finiteTypeBitEncoding m.core.tm.Λ))
        (finiteTypeBitEncoding m.core.tm.σ))
      (stackBitEncoding m)).size
        ((cfg.l, cfg.var), cfg.stk)
  simp only [prodBitEncoding_size]
  omega

/-- Every physical stack length is bounded by the complete configuration
word length, including for a machine with several different alphabets. -/
theorem stack_length_le_cfg_size (m : OracleTM2)
    (cfg : m.Cfg) (k : m.core.tm.K) :
    (cfg.stk k).length ≤ (cfgBitEncoding m).size cfg := by
  classical
  let e := stackIndexEquiv m
  let item : (index : Fin (stackCount m)) →
      SymPlGH.BitEncoding
        (List (m.core.tm.Γ (e.symm index))) := fun index =>
    listBitEncoding (symbolBitEncoding m (e.symm index))
  have htable :
      (item (e k)).size (((stackTableEquiv m) cfg.stk) (e k)) ≤
        (stackBitEncoding m).size cfg.stk := by
    rw [stackBitEncoding_size]
    change (item (e k)).size (((stackTableEquiv m) cfg.stk) (e k)) ≤
      (finitePiBitEncoding item).size ((stackTableEquiv m) cfg.stk)
    exact finitePiBitEncoding_entry_size_le item _ (e k)
  have hlength :
      ((((stackTableEquiv m) cfg.stk) (e k))).length ≤
        (item (e k)).size (((stackTableEquiv m) cfg.stk) (e k)) := by
    change _ ≤
      (listBitEncoding
        (symbolBitEncoding m (e.symm (e k)))).size _
    exact length_le_listBitEncodingSize _ _
  have hindex :
      (((stackTableEquiv m) cfg.stk) (e k)).length =
        (cfg.stk k).length := by
    change (cfg.stk (e.symm (e k))).length = (cfg.stk k).length
    rw [e.symm_apply_apply]
  calc
    (cfg.stk k).length =
        (((stackTableEquiv m) cfg.stk) (e k)).length := hindex.symm
    _ ≤ (item (e k)).size (((stackTableEquiv m) cfg.stk) (e k)) := hlength
    _ ≤ (stackBitEncoding m).size cfg.stk := htable
    _ ≤ (cfgBitEncoding m).size cfg := stack_size_le_cfg_size m cfg

end PlanarHom.Complexity.OracleTM2
