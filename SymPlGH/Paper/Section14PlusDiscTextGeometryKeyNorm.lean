module

public import SymPlGH.Paper.Section14PlusDiscTextGeometryDetKeysP

/-! Bit costs of the subtree stack and the input of the detached-key fold (Lemma 14.36). -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Record.Direct SymPlGH.NativeOwner
open SymPlGH.Paper.Section14Record SymPlGH.Paper.Decorations

/-- The sum of the individual field sizes of a subtree on the stack. -/
def dMass (v : DItem) : ℕ :=
  rtreeBits.size v.1 + LNB.size v.2.2.2.1 + NB.size v.2.2.2.2 +
    (stepsBits.size v.2.1 + NB.size v.2.2.1)

theorem dMass_le (v : DItem) : dMass v ≤ dstB.size ([v], []) := by
  simp only [dMass, dstB, ditemB, dattrB, prodBitEncoding_size, lsize_singleton]
  omega

theorem dMass_zero_le (v : DItem) :
    dMass (v.1, [], 0, v.2.2.2.1, v.2.2.2.2) ≤
      rtreeBits.size v.1 + LNB.size v.2.2.2.1 + NB.size v.2.2.2.2 + 10 := by
  simp only [dMass, stepsBits, lsize_nil, nb_size_zero]
  omega

theorem dstB_le (vs : List DItem) (ks : KeyList) (B : ℕ) (h : ∀ v ∈ vs, dMass v ≤ B) :
    dstB.size (vs, ks) ≤ 1000 * ((vs.length + 1) * (B + 1) + geomKeysBits.size ks + 1) := by
  simp only [dstB, prodBitEncoding_size]
  induction vs with
  | nil =>
    rw [lsize_nil, List.length_nil, Nat.zero_add, Nat.one_mul]
    omega
  | cons v vs ih =>
    have hv := h v List.mem_cons_self
    have ht := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    have hsize : ditemB.size v ≤ 2 * B + 4 := by
      simp only [ditemB, dattrB, prodBitEncoding_size, dMass] at hv ⊢
      omega
    rw [listBitEncoding_size_cons', List.length_cons, Nat.succ_mul (vs.length + 1) (B + 1)]
    omega

theorem dInput_cost {Y : Type} (eY : BitEncoding Y) (y : Y) (v : DItem) (k : ℕ) (hk : 0 < k) :
    dMass v + k + eY.size y ≤
      4 * ((prodBitEncoding dstB (listBitEncoding eY)).size (([v], []), List.replicate k y) + 1) := by
  have hm := dMass_le v
  rw [prodBitEncoding_size]
  dsimp only
  cases k with
  | zero => omega
  | succ k =>
    have hlen : k ≤ (listBitEncoding eY).size (List.replicate k y) := by
      clear hk
      induction k with
      | zero => exact Nat.zero_le _
      | succ n ih =>
        rw [List.replicate_succ, listBitEncoding_size_cons']
        omega
    rw [List.replicate_succ, listBitEncoding_size_cons']
    omega


end SymPlGH.Paper.Section14Composite
