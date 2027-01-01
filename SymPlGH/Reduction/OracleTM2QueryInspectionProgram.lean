module

public import SymPlGH.Reduction.OracleTM2ConfigurationEncoding
public import SymPlGH.Complexity.Structured.BitListUnframe
public import SymPlGH.Complexity.Structured.FixedFiniteValueTable
public import SymPlGH.Complexity.Structured.FramedListMap
public import SymPlGH.Complexity.Structured.FinitePiGet
public import SymPlGH.Complexity.Structured.Product
public import SymPlGH.Complexity.Structured.OfPolytime
public import SymPlGH.Complexity.EncodingTransport

/-!
# Physical inspection of an oracle configuration's query stack

The complete configuration stores a dependent family of stacks. The fixed
stack enumeration, finite-table selector, product projection, and query-word
converter together print the exact raw Boolean query word in polynomial time.
-/

@[expose] public section

namespace PlanarHom.Complexity.OracleTM2

open SymPlGH
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

theorem map_dependent_cast
    {K : Type} {Γ : K → Type} {a b : K}
    (h : a = b) (word : List (Γ a)) (f : Γ b → Bool) :
    word.map (fun letter => f (h ▸ letter)) =
      (h ▸ word).map f := by
  cases h
  rfl

theorem dependent_reindex
    {K : Type} {Γ : K → Type}
    (values : (index : K) → Γ index) {a b : K} (h : a = b) :
    h ▸ values a = values b := by
  cases h
  rfl

/-- Select and convert the query stack from the enumerated dependent table. -/
noncomputable def queryTableWordProgram (m : OracleTM2) :
    Program
      ((index : Fin (stackCount m)) →
        List (m.core.tm.Γ ((stackIndexEquiv m).symm index)))
      (List Bool)
      (stackTableBitEncoding m)
      bitstringEncoding := by
  classical
  let e := stackIndexEquiv m
  let item : (index : Fin (stackCount m)) →
      SymPlGH.BitEncoding (List (m.core.tm.Γ (e.symm index))) :=
    fun index => listBitEncoding (symbolBitEncoding m (e.symm index))
  let selected := finitePiGet item (e m.queryStack)
  have h : e.symm (e m.queryStack) = m.queryStack :=
    e.symm_apply_apply m.queryStack
  letI := m.finiteAlphabet (e.symm (e m.queryStack))
  let lookup :=
    fixedFiniteValueTableProgram
      (symbolBitEncoding m (e.symm (e m.queryStack)))
      boolBitEncoding
      (Finset.univ.toList : List (m.core.tm.Γ (e.symm (e m.queryStack))))
      (fun letter => m.queryAlphabet (h ▸ letter))
      false
  exact (unframeBoolList.comp (mapFramedList lookup)).comp selected

/-- The query word program reads the query stack in the query alphabet. -/
theorem queryTableWordProgram_run (m : OracleTM2)
    (table : (index : Fin (stackCount m)) →
      List (m.core.tm.Γ ((stackIndexEquiv m).symm index))) :
    (m.queryTableWordProgram).run table =
      (table ((stackIndexEquiv m) m.queryStack)).map
        (fun letter => m.queryAlphabet
          (((stackIndexEquiv m).symm_apply_apply m.queryStack) ▸ letter)) := by
  classical
  let e := stackIndexEquiv m
  let h : e.symm (e m.queryStack) = m.queryStack :=
    e.symm_apply_apply m.queryStack
  letI := m.finiteAlphabet (e.symm (e m.queryStack))
  let lookup :=
    fixedFiniteValueTableProgram
      (symbolBitEncoding m (e.symm (e m.queryStack)))
      boolBitEncoding
      (Finset.univ.toList : List (m.core.tm.Γ (e.symm (e m.queryStack))))
      (fun letter => m.queryAlphabet (h ▸ letter))
      false
  change
    ((unframeBoolList.comp (mapFramedList lookup)).comp
      (finitePiGet
        (fun index => listBitEncoding (symbolBitEncoding m (e.symm index)))
        (e m.queryStack))).run table = _
  simp only [Program.comp_run, finitePiGet_run,
    unframeBoolList_run, mapFramedList_run]
  apply List.map_congr_left
  intro letter hmem
  exact fixedFiniteValueTableProgram_mem
    (symbolBitEncoding m (e.symm (e m.queryStack)))
    boolBitEncoding
    (Finset.univ.toList : List (m.core.tm.Γ (e.symm (e m.queryStack))))
    (fun letter => m.queryAlphabet (h ▸ letter))
    false letter
    (Finset.mem_toList.mpr (Finset.mem_univ letter))

/-- Print the query word from the original dependent stack family. The
reindexing changes only the interpretation of the same encoded bits. -/
noncomputable def queryStacksWordProgram (m : OracleTM2) :
    Program
      ((k : m.core.tm.K) → List (m.core.tm.Γ k))
      (List Bool)
      (stackBitEncoding m)
      bitstringEncoding := by
  let raw := m.queryTableWordProgram
  exact Program.ofPolytime
    (stackBitEncoding m) bitstringEncoding
    (fun stackValues => (stackValues m.queryStack).map m.queryAlphabet)
    (PolytimeComputable.transport_encoding
      (stackTableEquiv m)
      (fun stackValues => (stackValues m.queryStack).map m.queryAlphabet)
      (by intro stackValues; rfl)
      (by
        intro stackValues
        rw [queryTableWordProgram_run]
        change bitstringEncoding.encode
          ((stackValues ((stackIndexEquiv m).symm
            ((stackIndexEquiv m) m.queryStack))).map
              (fun letter => m.queryAlphabet
                (((stackIndexEquiv m).symm_apply_apply m.queryStack) ▸ letter))) =
          bitstringEncoding.encode
            ((stackValues m.queryStack).map m.queryAlphabet)
        rw [map_dependent_cast]
        rw [dependent_reindex stackValues
          ((stackIndexEquiv m).symm_apply_apply m.queryStack)])
      raw.polytime)

/-- Running `m.queryStacksWordProgram` on `stackValues` returns `(stackValues m.queryStack).map
    m.queryAlphabet`. -/
@[simp] theorem queryStacksWordProgram_run (m : OracleTM2)
    (stackValues : (k : m.core.tm.K) → List (m.core.tm.Γ k)) :
    (m.queryStacksWordProgram).run stackValues =
      (stackValues m.queryStack).map m.queryAlphabet :=
  rfl

/-- A physical standard-TM2 program prints the exact query word held by a
complete oracle configuration. -/
noncomputable def queryWordProgram (m : OracleTM2) :
    Program m.Cfg (List Bool)
      (cfgBitEncoding m) bitstringEncoding := by
  classical
  letI := m.core.tm.ΛFin
  letI := m.core.tm.σFin
  let control : SymPlGH.BitEncoding
      (Option m.core.tm.Λ × m.core.tm.σ) :=
    prodBitEncoding
      (optionBitEncoding (finiteTypeBitEncoding m.core.tm.Λ))
      (finiteTypeBitEncoding m.core.tm.σ)
  let raw := m.queryStacksWordProgram.comp
    (projectSecond control (stackBitEncoding m))
  exact Program.ofPolytime
    (cfgBitEncoding m) bitstringEncoding m.queryWord
    (PolytimeComputable.transport_encoding
      (fun cfg => ((cfg.l, cfg.var), cfg.stk))
      m.queryWord
      (by intro cfg; rfl)
      (by intro cfg; simp [raw, queryWord])
      raw.polytime)

/-- Running `m.queryWordProgram` on `cfg` returns `m.queryWord cfg`. -/
@[simp] theorem queryWordProgram_run (m : OracleTM2)
    (cfg : m.Cfg) :
    (m.queryWordProgram).run cfg = m.queryWord cfg :=
  rfl

end PlanarHom.Complexity.OracleTM2
