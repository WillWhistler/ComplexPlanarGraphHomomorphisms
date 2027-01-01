module

public import SymPlGH.Paper.Section14PlusDiscTextGeometryKeyTable

/-!
# A cost for the keys of a node (Lemma 14.36)

Count paths by length and split the paired counter into its two coordinates. This permits shifts to pay
only for the new offset at each level. Both components of a row are bounded by the same maximum.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Record.Direct SymPlGH.NativeOwner
open SymPlGH.Paper.Section14Record SymPlGH.Paper.Decorations
open SymPlGH.Record.Direct.CoreProg (wordLens mapWithProgram_run inProgram_run)

def kCell (v : List Step × OccKey) : ℕ :=
  v.1.length + NB.size v.2.1 + (listBitEncoding (prodBitEncoding NB NB)).size v.2.2.1 +
    NB.size (Nat.unpair v.2.2.2).1 + NB.size (Nat.unpair v.2.2.2).2

def kCost (ks : KeyList) : ℕ := max ks.length ((ks.map kCell).foldr max 0)

def kkCost (d : KK) : ℕ := max (kCost d.1) (kCost d.2)

theorem kCost_le {ks : KeyList} {n : ℕ} :
    kCost ks ≤ n ↔ ks.length ≤ n ∧ ∀ v ∈ ks, kCell v ≤ n := by
  have hm (l : KeyList) : (l.map kCell).foldr max 0 ≤ n ↔ ∀ v ∈ l, kCell v ≤ n := by
    induction l with
    | nil => simp
    | cons a l ih => simp only [List.map_cons, List.foldr_cons, max_le_iff, ih, List.forall_mem_cons]
  simp only [kCost, max_le_iff, hm]

theorem kCost_length (ks : KeyList) : ks.length ≤ kCost ks := (kCost_le.mp le_rfl).1

theorem kCost_mem {v : List Step × OccKey} {ks : KeyList} (h : v ∈ ks) :
    kCell v ≤ kCost ks := (kCost_le.mp le_rfl).2 _ h

@[simp] theorem kCost_nil : kCost [] = 0 := rfl

@[simp] theorem kkCost_nil : kkCost ([], []) = 0 := rfl

theorem kkCost_fst (d : KK) : kCost d.1 ≤ kkCost d := le_max_left _ _
theorem kkCost_snd (d : KK) : kCost d.2 ≤ kkCost d := le_max_right _ _

end SymPlGH.Paper.Section14Composite
