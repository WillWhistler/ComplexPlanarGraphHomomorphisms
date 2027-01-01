module

public import SymPlGH.Problem.CaiChenPhysical.CaiChenPhysicalTypeTableQueryProgram
public import SymPlGH.Problem.CaiChen.CaiChenPinnedFrameNextProgram
public import SymPlGH.Encoding.FinListUniformSize

/-!
# Physical stack bounds for iterative Cai–Chen type discovery

The paper's recursive ComputeType can be scheduled as a depth-first
stack. A frame retains an entered flag, physical prefix, remaining
next values, and the child type rows already returned. The stack
cannot exceed the number of variables plus one. Under duplicate-free
remaining values and child rows, its bit size is polynomial in the
encoded variable-marker count for every fixed finite domain.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Complexity.Structured

abbrev F_caiChenPhysicalTypeStackBounds (d : ℕ) := finBitEncoding d
abbrev Row_caiChenPhysicalTypeStackBounds (d : ℕ) :=
  listBitEncoding (F_caiChenPhysicalTypeStackBounds d)
abbrev Rows_caiChenPhysicalTypeStackBounds (d : ℕ) :=
  listBitEncoding (Row_caiChenPhysicalTypeStackBounds d)

/-- One physical depth-first frame. -/
abbrev PhysicalTypeStackFrame (d : ℕ) :=
  Bool × (List (Fin d) ×
    (List (Fin d) × List (List (Fin d))))

/-- The direct bit encoding of one physical frame. -/
abbrev physicalTypeStackFrameEncoding (d : ℕ) :
    BitEncoding (PhysicalTypeStackFrame d) :=
  prodBitEncoding boolBitEncoding
    (prodBitEncoding (Row_caiChenPhysicalTypeStackBounds d)
      (prodBitEncoding (Row_caiChenPhysicalTypeStackBounds d) (Rows_caiChenPhysicalTypeStackBounds d)))

/-- The direct framed-list bit encoding of the complete stack. -/
abbrev physicalTypeStackEncoding (d : ℕ) :
    BitEncoding (List (PhysicalTypeStackFrame d)) :=
  listBitEncoding (physicalTypeStackFrameEncoding d)

/-- The state invariant needed for the explicit-stack scheduler.
The child rows and pending values contain no repeated class or
domain element, and no frame prefix exceeds the declared arity. -/
def IsBoundedPhysicalTypeStack
    (d n : ℕ)
    (stack : List (PhysicalTypeStackFrame d)) : Prop :=
  stack.length ≤ n + 1 ∧
    ∀ frame ∈ stack,
      frame.2.1.length ≤ n ∧
      frame.2.2.1.Nodup ∧
      frame.2.2.2.length ≤ d ∧
      ∀ child ∈ frame.2.2.2,
        child.Nodup

/-- The source-paid next-value scanner always returns a
duplicate-free physical value row, even on malformed inputs. -/
theorem pinnedFrameNextValuesProgram_nodup
    (d : ℕ) (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (markers : List Unit)
    (rows : List (List (Fin d)))
    (index : ℕ) (target : List (Fin d)) :
    ((pinnedFrameNextValuesProgram d default
      operation).run
        ((markers, rows),
          (index, target))).Nodup := by
  rw [pinnedFrameNextValuesProgram_run]
  simp only [frameNextValuesProgram,
    Program.comp_run]
  exact dedupFramedList_run_nodup
    (F_caiChenPhysicalTypeStackBounds d) _

/-- A duplicate-free physical child type row contains at most d
labels, so its encoding has a fixed-domain bit bound. -/
private theorem boundedChildRow_size_le
    (d : ℕ) (row : List (Fin d))
    (hrow : row.Nodup) :
    (Row_caiChenPhysicalTypeStackBounds d).size row ≤
      2 * (d *
        (finBitEncodingUniformBound d + 1) + 1) := by
  have hcount : row.length ≤ d := by
    simpa using hrow.length_le_card
  calc
    (Row_caiChenPhysicalTypeStackBounds d).size row ≤
        2 * (row.length *
          (finBitEncodingUniformBound d + 1) +
            1) :=
      finListBitEncoding_size_le_uniformBound
        d row
    _ ≤ _ := by gcongr

/-- One bounded frame has an explicit bit bound. The prefix is paid
by n; pending values and returned child rows are paid by d. -/
theorem boundedPhysicalTypeStackFrame_size_le
    (d n : ℕ)
    (frame : PhysicalTypeStackFrame d)
    (hprefix : frame.2.1.length ≤ n)
    (hremaining : frame.2.2.1.Nodup)
    (hchildrenCount :
      frame.2.2.2.length ≤ d)
    (hchildren : ∀ child ∈ frame.2.2.2,
      child.Nodup) :
    (physicalTypeStackFrameEncoding d).size
        frame ≤
      5 +
        2 * (2 * (n *
          (finBitEncodingUniformBound d + 1) + 1)) +
        2 * (2 * (d *
          (finBitEncodingUniformBound d + 1) + 1)) +
        2 * (d *
          (2 * (d *
            (finBitEncodingUniformBound d + 1) +
              1) + 1) + 1) := by
  let B := finBitEncodingUniformBound d
  have hremainingCount :
      frame.2.2.1.length ≤ d := by
    simpa using hremaining.length_le_card
  have hprefixSize : (Row_caiChenPhysicalTypeStackBounds d).size
      frame.2.1 ≤
        2 * (n * (B + 1) + 1) := by
    calc
      _ ≤ 2 * (frame.2.1.length *
        (B + 1) + 1) :=
        finListBitEncoding_size_le_uniformBound
          d frame.2.1
      _ ≤ _ := by gcongr
  have hremainingSize : (Row_caiChenPhysicalTypeStackBounds d).size
      frame.2.2.1 ≤
        2 * (d * (B + 1) + 1) := by
    calc
      _ ≤ 2 * (frame.2.2.1.length *
        (B + 1) + 1) :=
        finListBitEncoding_size_le_uniformBound
          d frame.2.2.1
      _ ≤ _ := by gcongr
  have hchildSize : ∀ child ∈
      frame.2.2.2,
      (Row_caiChenPhysicalTypeStackBounds d).size child ≤
        2 * (d * (B + 1) + 1) := by
    intro child hchild
    exact boundedChildRow_size_le
      d child (hchildren child hchild)
  have hchildrenSize :
      (Rows_caiChenPhysicalTypeStackBounds d).size frame.2.2.2 ≤
        2 * (d *
          (2 * (d * (B + 1) + 1) + 1)
            + 1) := by
    have hsize := listBitEncoding_size_le
      (Row_caiChenPhysicalTypeStackBounds d) frame.2.2.2
      (2 * (d * (B + 1) + 1)) hchildSize
    calc
      _ ≤ 2 * (frame.2.2.2.length *
        (2 * (d * (B + 1) + 1) + 1)
          + 1) := hsize
      _ ≤ _ := by gcongr
  simp only [physicalTypeStackFrameEncoding,
    prodBitEncoding_size,
    boolBitEncoding_size]
  dsimp only [B] at hprefixSize
  dsimp only [B] at hremainingSize
  dsimp only [B] at hchildrenSize
  omega

/-- The complete depth-first stack has an explicit quadratic bit
bound in n for each fixed domain. -/
theorem boundedPhysicalTypeStack_size_le
    (d n : ℕ)
    (stack : List (PhysicalTypeStackFrame d))
    (hstack : IsBoundedPhysicalTypeStack
      d n stack) :
    (physicalTypeStackEncoding d).size stack ≤
      2 * ((n + 1) *
        (5 +
          2 * (2 * (n *
            (finBitEncodingUniformBound d + 1) + 1)) +
          2 * (2 * (d *
            (finBitEncodingUniformBound d + 1) + 1)) +
          2 * (d *
            (2 * (d *
              (finBitEncodingUniformBound d + 1) +
                1) + 1) + 1) + 1) + 1) := by
  let bound :=
    5 +
      2 * (2 * (n *
        (finBitEncodingUniformBound d + 1) + 1)) +
      2 * (2 * (d *
        (finBitEncodingUniformBound d + 1) + 1)) +
      2 * (d *
        (2 * (d *
          (finBitEncodingUniformBound d + 1) +
            1) + 1) + 1)
  have hentry : ∀ frame ∈ stack,
      (physicalTypeStackFrameEncoding d).size
        frame ≤ bound := by
    intro frame hframe
    obtain ⟨hprefix, hremaining,
      hchildrenCount, hchildren⟩ :=
      hstack.2 frame hframe
    exact boundedPhysicalTypeStackFrame_size_le
      d n frame hprefix hremaining
      hchildrenCount hchildren
  have hsize := listBitEncoding_size_le
    (physicalTypeStackFrameEncoding d)
    stack bound hentry
  calc
    (physicalTypeStackEncoding d).size
        stack ≤
      2 * (stack.length * (bound + 1) +
        1) := hsize
    _ ≤ 2 * ((n + 1) *
        (bound + 1) + 1) := by
      gcongr
      exact hstack.1

end SymPlGH.Problem.CaiChen
