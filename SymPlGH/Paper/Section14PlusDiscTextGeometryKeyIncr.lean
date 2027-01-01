module

public import SymPlGH.Paper.Section14PlusDiscTextGeometryDetKeysP

/-! Cost of the prefix and offset passed to each child of a detached tree. -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Record.Direct SymPlGH.NativeOwner
open SymPlGH.Paper.Section14Record SymPlGH.Paper.Decorations

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) (r : Record) (i : ℕ) (s : Bool)

/-- All children inherit the same outer prefix and leaf offset. The rest of
their data are independent of those two inputs. -/
theorem dChild_rebase (t : RTree) (a : DAttr) :
    (Record.dStepItem Cat K r i s t a).2 =
    (Record.dStepItem Cat K r i s t ([], 0, a.2.2.1, a.2.2.2)).2.map fun v =>
      (v.1, a.1 ++ v.2.1, a.2.1 + v.2.2.1, v.2.2.2) := by
  obtain ⟨pre,o,G,j⟩ := a
  simp only [Record.dStepItem]
  split_ifs <;> first | rfl | simp [Nat.add_assoc]
  cases readoutSplit r.program (t.code[3]?.getD 0) <;> rfl

private theorem dChild_size (st : List DItem × KeyList) (v : DItem) (h : v ∈ st.1) :
    stepsBits.size v.2.1 + NB.size v.2.2.1 ≤ dstB.size st := by
  have h₁ := elementSize_le_listBitEncodingSize ditemB h
  rw [show ditemB.size v = (prodBitEncoding rtreeBits dattrB).size v from rfl,
      prodBitEncoding_size] at h₁
  simp only [dattrB, prodBitEncoding_size] at h₁
  rw [dstB, prodBitEncoding_size]
  omega

/-- One step from an empty prefix and zero offset pays the complete increase
in the two inherited fields of any child. -/
theorem dChild_incr (t : RTree) (a : DAttr) (v : DItem)
    (hv : v ∈ (Record.dStepItem Cat K r i s t a).2) :
    stepsBits.size v.2.1 + NB.size v.2.2.1 ≤ stepsBits.size a.1 + NB.size a.2.1 +
      100 * (dstB.size (Record.dStep Cat K r i s ([(t, [], 0, a.2.2.1, a.2.2.2)], [])) + 1) := by
  rw [dChild_rebase] at hv
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
  have hs := dChild_size (Record.dStep Cat K r i s ([(t, [], 0, a.2.2.1, a.2.2.2)], [])) w
    (by simpa only [Record.dStep, List.append_nil] using hw)
  have hp : stepsBits.size (a.1 ++ w.2.1) ≤ stepsBits.size a.1 + stepsBits.size w.2.1 :=
    lsize_append_le stepBits _ _
  have ho : NB.size (a.2.1 + w.2.2.1) ≤ NB.size a.2.1 + NB.size w.2.2.1 + 1 :=
    natBitEncoding_size_add_le _ _
  dsimp only
  omega


end SymPlGH.Paper.Section14Composite
