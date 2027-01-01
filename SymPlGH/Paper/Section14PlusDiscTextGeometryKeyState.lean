module

public import SymPlGH.Paper.Section14PlusDiscTextGeometryKeyHead

/-! A single bound on every intermediate stack and the running list of keys (Lemma 14.36). -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Record.Direct SymPlGH.NativeOwner
open SymPlGH.Paper.Section14Record SymPlGH.Paper.Decorations
open SymPlGH.Record.Direct.CoreProg (wordLens mapWithProgram_run inProgram_run)


variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) (r : Record) (i : ℕ) (s : Bool)
    (W B : ℕ → ℕ) (n : ℕ)

/-- Erase the prefix and offset when computing their increment. Only the bound on the small
fields is needed to pay for that increment. -/
theorem dStack_mass (hw : programBits.size r.program ≤ W n) (hB : Monotone B)
    (h : ∀ st, dstB.size (Record.dStep Cat K r i s st) ≤ B (dstB.size st + n))
    (v : DItem) (hv : dMass v ≤ n) :
    ∀ k ≤ n, ∀ z ∈ ((Record.dStep Cat K r i s)^[k] ([v], [])).1,
      dMass z ≤ dFullBill W B n := by
  have hs := dStack_small Cat K r i s W n hw v hv
  have hp := dStack_bound Cat K r i s v n (fun z => stepsBits.size z.2.1 + NB.size z.2.2.1)
    (100 * (dHeadBill B n (dSmallBill W n) + 1))
    (by
      intro l hl u hu z hz
      have hh := dHead_estimate Cat K r i s B n hB h _ _ ((dMass_zero_le u).trans (hs l hl u hu))
      exact (dChild_incr Cat K r i s u.1 u.2 z hz).trans
        (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add_right hh 1)) _))
  intro k hk z hz
  specialize hs k hk z hz
  specialize hp k hk z hz
  unfold dMass at hv ⊢
  unfold dFullBill dPreBill
  omega

/-- Apply the same step program to the complete head to bound the number of bits appended
at that step, then sum over the stack and all the steps. -/
theorem dStack_state (hw : programBits.size r.program ≤ W n) (hB : Monotone B)
    (h : ∀ st, dstB.size (Record.dStep Cat K r i s st) ≤ B (dstB.size st + n))
    (v : DItem) (hv : dMass v ≤ n) (k : ℕ) (hk : k ≤ n) :
    dstB.size ((Record.dStep Cat K r i s)^[k] ([v], [])) ≤ dBill W B n := by
  have hm := dStack_mass Cat K r i s W B n hw hB h v hv
  have ho : geomKeysBits.size ((Record.dStep Cat K r i s)^[k] ([v], [])).2 ≤ dOutBill W B n :=
    dStack_out Cat K r i s v n (dHeadBill B n (dFullBill W B n))
      (fun l hl u hu => dHead_estimate Cat K r i s B n hB h u _ (hm l hl u hu)) k hk
  have hl := (dStack_length Cat K r i s v k).trans (Nat.add_le_add_right hk 1)
  apply (dstB_le _ _ _ (hm k hk)).trans
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_right
    (Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.add_le_add_right hl 1)) ho) 1)


end SymPlGH.Paper.Section14Composite
