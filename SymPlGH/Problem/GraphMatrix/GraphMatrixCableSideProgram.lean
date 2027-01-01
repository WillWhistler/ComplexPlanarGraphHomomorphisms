module

public import SymPlGH.Problem.GraphMatrix.GraphMatrixCableOutputSize
public import SymPlGH.Complexity.Structured.NaturalMultiplication
public import SymPlGH.Complexity.Structured.Natural
public import SymPlGH.Complexity.Structured.RetainedWordRow
public import SymPlGH.Complexity.Structured.Constant

/-!
# TM2 printing of one fixed-width cable side

For a fixed width `k`, the standard bit machines print the `k`
indices `slot + k * vertex` from one binary endpoint. The client uses
binary multiplication and addition; a retained-row host maps it over
the fixed slot list.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev GraphMatrixCableSideProgram.N := natBitEncoding
open GraphMatrixCableSideProgram
abbrev GraphMatrixCableSideProgram.S (k : ℕ) := finBitEncoding k
abbrev GraphMatrixCableSideProgram.I (k : ℕ) := prodBitEncoding N (S k)

/-- Erase a bounded slot proof without changing its binary word. -/
noncomputable def cableSlotValProgram (k : ℕ) :
    Program (Fin k) ℕ (S k) N := by
  have hpoly : PolytimeComputable (S k) N Fin.val := by
    apply PolytimeComputable.transport_encoding
      (inputMap := Fin.val)
      (raw := identity_polytime N)
    · intro slot; rfl
    · intro slot; rfl
  exact Program.ofPolytime (S k) N Fin.val hpoly

/-- `cableSlotValProgram` returns the value of the slot. -/
@[simp] theorem cableSlotValProgram_run (k : ℕ) (slot : Fin k) :
    (cableSlotValProgram k).run slot = slot.val := rfl

/-- One physical cable index, printed from a binary endpoint and a
bounded fixed-width slot. -/
noncomputable def cableSlotIndexProgram (k : ℕ) :
    Program (ℕ × Fin k) ℕ (I k) N := by
  let vertex : Program (ℕ × Fin k) ℕ (I k) N :=
    projectFirst N (S k)
  let slot : Program (ℕ × Fin k) ℕ (I k) N :=
    (cableSlotValProgram k).comp (projectSecond N (S k))
  let fixedK : Program (ℕ × Fin k) ℕ (I k) N :=
    constant (I k) N k
  let offset := multiplication.comp (fixedK.fanout vertex)
  exact add.comp (slot.fanout offset)

/-- The slot index of a slot at a vertex is `slot + k * vertex`. -/
@[simp] theorem cableSlotIndexProgram_run (k : ℕ)
    (vertex : ℕ) (slot : Fin k) :
    (cableSlotIndexProgram k).run (vertex, slot) =
      slot.val + k * vertex := by
  simp [cableSlotIndexProgram]

/-- The full ordered `k`-slot side of one graph edge. -/
noncomputable def cableSideProgram (k : ℕ) :
    Program ℕ (List ℕ) N (listBitEncoding N) := by
  let slots : Program ℕ (List (Fin k)) N
      (listBitEncoding (S k)) :=
    constant N (listBitEncoding (S k)) (List.ofFn id)
  let input := (Program.identity N).fanout slots
  exact (retainedWordRow (cableSlotIndexProgram k)).comp input

/-- The cable side of a vertex lists its `k` slot indices. -/
@[simp] theorem cableSideProgram_run (k vertex : ℕ) :
    (cableSideProgram k).run vertex =
      List.ofFn (fun slot : Fin k => slot.val + k * vertex) := by
  simp [cableSideProgram]

end SymPlGH.Problem.GraphMatrix
