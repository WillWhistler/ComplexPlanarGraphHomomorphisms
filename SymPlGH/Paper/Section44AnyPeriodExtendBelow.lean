module

public import SymPlGH.Paper.Section44ExtendBelow
public import SymPlGH.Paper.Section44AnyPeriodWithinBoundsVB1

/-!
# Extensions below the matrices of rule (VB1), at candidate data of any period

The bounds of Table 45.bounds and of rules (VB1) to (VB5) of Section 41.4 for the sorted odd branch are computed from the order `n` and the period `2^t` of the weighted Hadamard matrix of the candidate data (Section 44.1). Here they are formed at the index `t` of the candidate data themselves: the integers `candIntsAny c w` have the tag period `2^(t+1)` of the candidate `w`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace SymPlGH.Paper.PrintedRows

open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Compile.Bal.Graded
open SymPlGH.Decision.Run SymPlGH.Decision.Branch

/-- **The completion of a certificate within (VB1) reads its own slots only**, given that its further identities
after the header are identities that validity asks for and that these and the requests of its grading part name
slots of the shape. -/
theorem slotsBelow_fill_ofAny {c : SheetCode} {w : PrimCert} {s : Shape} {g : GPart} {lay : Cols.ColsLayout}
    {dGr : ℕ} (hlay : s.layout Cols.ColsLayout = some lay) (h : VB1AtAny c w s g lay dGr)
    (hrest : ∃ rest, s.extra = headerPair (Encodable.encode lay) :: rest ∧ ∀ e ∈ rest, e ∈ reqIdsAll c w s g lay)
    (hE : ∀ e ∈ reqIdsAll c w s g lay, ∀ k ∈ tokSlots e.1 ++ tokSlots e.2, k < s.mats.length)
    (hM : ∀ m ∈ reqTable s.fillUniv g, ∀ op ∈ m.drop 2, op.1 = 0 → op.2.1 < s.mats.length) :
    SlotsBelow s.fillUniv (fillReq s.fillUniv g) s.mats.length where
  swaps := lt_of_tableIn h.swaps
  remPass := lt_of_tableIn h.remPass
  actL := lt_of_tableIn h.actL
  actR := lt_of_tableIn h.actR
  bmaps b hb := (h.bmaps b hb).2.2
  eblocks row hr blk hb x hx := ((h.eblocks.2 row hr).2 blk hb x hx).2
  symGens t ht := (h.symGens t ht).1
  catGens e he := (h.catGens.2 e he).1
  lay lay' hl' k hk := by
    have e : s.fillUniv.layout Cols.ColsLayout = s.layout Cols.ColsLayout := rfl
    rw [e, hlay, Option.some.injEq] at hl'
    subst hl'
    exact h.slots_lt.1 k hk
  gslots k hk := h.slots_lt.2 k hk
  extra e he k hk := by
    have hx : s.fillUniv.extra = s.extra := rfl
    rw [hx] at he
    obtain ⟨rest, hrest, hin⟩ := hrest
    rw [hrest] at he
    rcases List.mem_cons.1 he with rfl | he
    · simp [headerPair, tokSlots] at hk
    · exact hE e (hin e he) k hk
  mems m hm op hop h0 := hM m hm op hop h0

/-! ### The slots of the projection token forms -/

section Proj

variable (V : LTab)

end Proj

end SymPlGH.Paper.PrintedRows

