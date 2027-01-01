module

public import SymPlGH.Paper.Section14PlusDiscTextGeometryKeyNorm
public import SymPlGH.Paper.Section14PlusDiscTextGeometryKeyBudget
public import SymPlGH.Paper.Section14PlusDiscTextGeometryKeyTreeCost
public import SymPlGH.Paper.Section14PlusDiscTextGeometryKeyJCost
public import SymPlGH.Paper.Section14PlusDiscTextGeometryKeyIter
public import SymPlGH.Paper.Section14PlusDiscTextGeometryKeyIncr

/-! The staged size estimate for subtrees on the stack (Lemma 14.36). -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Record.Direct SymPlGH.NativeOwner
open SymPlGH.Paper.Section14Record SymPlGH.Paper.Decorations
open SymPlGH.Record.Direct.CoreProg (wordLens mapWithProgram_run inProgram_run)


variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) (r : Record) (i : ℕ) (s : Bool)
    (W B : ℕ → ℕ) (n : ℕ)

/-- A singleton step measures either a subtree's full output or its prefix and offset increment. -/
theorem dHead_estimate (hB : Monotone B)
    (h : ∀ st, dstB.size (Record.dStep Cat K r i s st) ≤ B (dstB.size st + n))
    (v : DItem) (k : ℕ) (hv : dMass v ≤ k) :
    dstB.size (Record.dStep Cat K r i s ([v], [])) ≤ dHeadBill B n k := by
  have hs := dstB_le [v] [] k (by simpa using hv)
  have hn : geomKeysBits.size [] ≤ 9 := by simp only [geomKeysBits, lsize_nil]; decide
  simp only [List.length_singleton] at hs
  apply (h _).trans
  apply hB
  omega

/-- Gaps shrink. The tree can gain one program address per step. With these two sizes under
control we can bound the counter, independently of the current prefix and offset. -/
theorem dStack_small (hw : programBits.size r.program ≤ W n) (v : DItem) (hv : dMass v ≤ n) :
    ∀ k ≤ n, ∀ z ∈ ((Record.dStep Cat K r i s)^[k] ([v], [])).1,
      rtreeBits.size z.1 + LNB.size z.2.2.2.1 + NB.size z.2.2.2.2 + 10 ≤ dSmallBill W n := by
  unfold dMass at hv
  have ht : ∀ k ≤ n, ∀ z ∈ ((Record.dStep Cat K r i s)^[k] ([v], [])).1,
      rtreeBits.size z.1 ≤ dTBill W n := by
    have h := dStack_bound Cat K r i s v n (fun z => rtreeBits.size z.1) (100 * (W n + 1))
      (by intro l hl u hu z hz
          exact (dChild_tree Cat K r i s u.1 u.2 z hz).trans
            (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add_right hw 1)) _))
    intro k hk z hz
    exact (h k hk z hz).trans (Nat.add_le_add_right (by omega : rtreeBits.size v.1 ≤ n) _)
  have hj := dStack_bound Cat K r i s v n (fun z => NB.size z.2.2.2.2) (100 * (dTBill W n + 1))
    (by intro l hl u hu z hz
        exact (dChild_j Cat K r i s u.1 u.2 z hz).trans
          (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add_right (ht l hl u hu) 1)) _))
  have hg := dStack_bound Cat K r i s v n (fun z => LNB.size z.2.2.2.1) 0
    (fun _ _ u _ z hz => dChild_G Cat K r i s u.1 u.2 z hz)
  intro k hk z hz
  specialize hj k hk z hz
  specialize ht k hk z hz
  specialize hg k hk z hz
  simp only [Nat.mul_zero] at hg
  unfold dSmallBill dJBill
  omega


end SymPlGH.Paper.Section14Composite
