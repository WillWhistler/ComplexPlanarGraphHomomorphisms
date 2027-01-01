module

public import SymPlGH.Paper.Section44WithinBoundsVB1B
public import SymPlGH.Paper.Section44AnyPeriodWithinBoundsVB1

/-!
# The test of rule (VB1) at candidate data of any period

The bounds of Table 45.bounds and of rules (VB1) to (VB5) of Section 41.4 for the sorted odd branch are computed from the order `n` and the period `2^t` of the weighted Hadamard matrix of the candidate data (Section 44.1). Here they are formed at the index `t` of the candidate data themselves: the integers `candIntsAny c w` have the tag period `2^(t+1)` of the candidate `w`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace SymPlGH.Paper.PrintedRows

open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Compile.Bal.Graded
open SymPlGH.Decision.Run SymPlGH.Decision.Branch

/-! ### Bounded lists as tests -/

instance : DecidablePred SymTok := fun t => inferInstanceAs (Decidable (_ = _))

/-! ### The outer letters -/

/-! ### The test of (VB1) -/

/-- **Rule (VB1) as a test.** -/
def vb1AtBAny (c : SheetCode) (w : PrimCert) (s : Shape) (g : GPart) (lay : Cols.ColsLayout) (dZ : ℕ) : Bool :=
  let M := s.mats.length
  let leaves := OddPal.oddLeafD ((SymPlGH.Decision.Branch.cycOf c w).getD default)
  (s.queries.all fun e => decide (e.2.2 = [])) && decide (g.mems = []) &&
  decide ((s.queries.map fun e => (e.1, e.2.1)).Nodup) &&
  (s.queries.all fun e => decide (Prog.nrm s.fillUniv e.1 = e.1) &&
    memE (e.1, e.2.1) (reqQueryKeys w s.fillUniv g lay)) &&
  headerB (reqIdsAll c w s g lay ++ dimIdsAll s.fillUniv g) lay s.extra &&
  decide (M ≤ matsN0Any c w + s.kdim + 2 * s.kdim * g.outer.length + gSlotCount g + g.wraps.length) &&
  (s.mats.all fun m => decide (m.1 ≤ slotSizeBAny c w) && decide (m.2.1 ≤ slotSizeBAny c w) &&
    (decide (m.2.2 = none) || (List.range s.kdim).any (fun i => decide (m.2.2 = some (unitCol s.kdim i))) ||
      (litConsts c w).any fun lit => decide (m.2.2 = some lit))) &&
  tableInB (List.range M) s.nsym s.nsym s.swaps && tableInB (List.range M) s.nsym s.nrem s.remPass &&
  tableInB (List.range M) (s.dims.length + 1) s.kdim s.actL &&
  tableInB (List.range M) (s.dims.length + 1) s.kdim s.actR &&
  (s.bmaps.all fun b => decide (b.1 ≤ s.nrem) && decide (b.2.1 ≤ s.nrem) && decide (b.2.2.2 < M)) &&
  decide (s.eblocks.length ≤ s.nrem + 1) &&
  (s.eblocks.all fun row => decide (row.length ≤ s.nrem) &&
    row.all fun blk => blk.all fun x => decide (x.1 ≤ s.nrem) && decide (x.2.2 < M)) &&
  (s.symGens.all fun t => decide (t.2.2 < M) && decide (SymTok t.1) && decide (SymTok t.2.1)) &&
  (s.bmaps.all fun b => decide (SymTok b.2.2.1)) &&
  (s.eblocks.all fun row => row.all fun blk => blk.all fun x => decide (SymTok x.2.1)) &&
  decide (s.catGens.length ≤ s.sharpItems.length + (origGens lay).length) &&
  (s.catGens.all fun e => decide (e.2.2 < M) &&
    ((s.sharpItems.any fun x => decide (e.1 = x.1) && decide (e.2.1 = x.2.1)) ||
      (origGens lay).any fun o => decide (olc e.1 = olc o.1) && decide (olc e.2.1 = olc o.2.1) &&
        decide (e.2.2 = o.2.2))) &&
  decide (lay.1.2.2.2.1.length = s.kdim) && (lay.1.2.2.2.1.all fun i => decide (i < M)) &&
  (lay.2.1.all fun a => decide (a.2.length ≤ lRep w.n (printedPeriod w))) &&
  decide (lay.1.2.2.1.length = 2) && decide (lay.1.2.2.2.2.length = 2) && decide (lay.2.2.2.1.length = 2) &&
  decide (lay.2.1.length ≤ nRep w.n (printedPeriod w) + 1) && (lay.2.1.all fun a => decide (a.1 < M)) &&
  decide (lay.2.2.2.2.length ≤ 1 + lay.2.1.length ^ 2 + 2 * lay.2.1.length + leaves.length) &&
  (lay.2.2.2.2.all fun r => decide (r.2.2.length ≤ OddCol.oddLeafN (candIntsAny c w) + 1) &&
    r.2.2.all fun t => decide (t.1 < M)) &&
  ((laySlots lay).all fun k => decide (k < M)) && ((gSlots g).all fun k => decide (k < M)) &&
  (lay.1.2.2.2.2.all fun x => decide (x.1.length = 1) &&
    x.1.all fun c => decide (c ≤ (layShape s g).dims.length)) &&
  (lay.2.1.all fun a => a.2.all fun c => decide (c ≤ (layShape s g).dims.length)) &&
  (lay.2.2.2.2.all fun r => memE (r.1, r.2.1) (reqRowKeys (layShape s g) lay leaves) &&
    r.2.2.all fun t => memE t.2 (lay.2.1.map Prod.fst)) &&
  (g.lets.all fun ℓ => memE ℓ.1 (allLets g.fac)) && (g.rules.all fun r => memE r.1 (allRules g.fac)) &&
  (g.wraps.all fun wr => decide (wr.1 < g.lets.length) && decide (wr.2.1 ≤ s.dims.length)) &&
  decide (g.lets.length ≤ 2 * g.fac.length) && decide (g.basis.length = s.kdim) &&
  decide (g.wraps.length ≤ g.lets.length * (s.dims.length + 1)) &&
  decide (g.rules.length ≤ (allRules g.fac).length) &&
  outerRowsB w.n (printedPeriod w) g &&
  (g.outer.all fun o => decide (o.2.1.length = s.kdim) && decide (o.2.2.length = s.kdim)) &&
  decide (g.ans.length ≤ 3 * g.brg.length ^ 2) &&
  (g.ans.all fun a => decide (a.1.length ≤ 4) && decide (a.2.1.length ≤ g.fac.length)) &&
  (g.rules.all fun r => decide (r.2.1.1.length = 1)) && (g.ans.all fun a => decide (a.2.2.1.1.length ≤ 1)) &&
  proofBoundsB dZ g

theorem vb1AtB_iffAny (c : SheetCode) (w : PrimCert) (s : Shape) (g : GPart) (lay : Cols.ColsLayout) (dZ : ℕ) :
    vb1AtBAny c w s g lay dZ = true ↔ VB1AtAny c w s g lay dZ := by
  simp only [vb1AtBAny, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.any_eq_true, Bool.or_eq_true,
    memE, tableInB_iff, headerB_iff, outerRowsB_iff, proofBoundsB_iff, List.mem_range, exists_eq_right, and_assoc,
    or_assoc]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22,
      h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38, h39, h40, h41, h42, h43, h44,
      h45, h46, h47, h48⟩
    exact ⟨h1, h2, ⟨h3, h4⟩, h5, h6, h7, h8, h9, h10, h11, h12, ⟨h13, h14⟩, h15, ⟨h16, h17⟩, ⟨h18, h19⟩,
      ⟨h20, h21⟩, h22, h23, h24, h25, ⟨h26, h27⟩, ⟨h28, h29⟩, ⟨h30, h31⟩, ⟨h32, h33⟩, h34, ⟨h35, h36, h37⟩, h38,
      h39, h40, h41, ⟨h42, h43⟩, ⟨h44, h45⟩, ⟨h46, h47⟩, h48⟩
  · intro h
    exact ⟨h.queries_bare, h.mems_nil, h.queries_req.1, h.queries_req.2, h.header, h.mats_len, h.mats_entries,
      h.swaps, h.remPass, h.actL, h.actR, h.bmaps, h.eblocks.1, h.eblocks.2, h.symGens, h.symToks.1, h.symToks.2,
      h.catGens.1, h.catGens.2, h.layBasis.1, h.layBasis.2, h.rep_le, h.layCups, h.layLits, h.layImages,
      h.layCols.1, h.layCols.2, h.layRows.1, h.layRows.2, h.slots_lt.1, h.slots_lt.2, h.layWords.1, h.layWords.2,
      h.layRowKeys, h.gKeys.1, h.gKeys.2.1, h.gKeys.2.2, h.lets, h.basis, h.wraps, h.rules, h.outer.1, h.outer.2,
      h.ans.1, h.ans.2, h.presLen.1, h.presLen.2, h.proof⟩

/-! ### The tests are computable -/

section Comp

open Primrec

variable {α : Type} [Primcodable α]

end Comp

end SymPlGH.Paper.PrintedRows

