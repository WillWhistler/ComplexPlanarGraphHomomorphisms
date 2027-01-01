module

public import SymPlGH.Paper.Section44ExtendBelowIds
public import SymPlGH.Paper.Section44AnyPeriodWithinBoundsVB1

/-!
# The identities below the matrices of rule (VB1), at candidate data of any period

The bounds of Table 45.bounds and of rules (VB1) to (VB5) of Section 41.4 for the sorted odd branch are computed from the order `n` and the period `2^t` of the weighted Hadamard matrix of the candidate data (Section 44.1). Here they are formed at the index `t` of the candidate data themselves: the integers `candIntsAny c w` have the tag period `2^(t+1)` of the candidate `w`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Paper.PrintedRows

open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Compile.Bal.Graded
open SymPlGH.Decision.Run SymPlGH.Decision.Branch

/-! ### Slot tokens below a bound -/

section Tok

variable {N : ℕ}

end Tok

/-! ### Entries of lists -/

/-! ### The letter table -/

section LTab

variable {N : ℕ} {V : LTab} (hV : LTabBelow N V)
include hV

end LTab

section TM

variable {N : ℕ}

end TM

/-! ### The entries of a grading part -/

section Entries

variable {N : ℕ}

end Entries

/-! ### The identities and memberships of a grading part -/

attribute [local simp] tb_tid tb_tassoc tb_tlam tb_trho tb_ttens tb_twl tb_twr tb_fPT tb_projJ

section Checks

variable {N : ℕ} {V : LTab} (hV : LTabBelow N V)
include hV

section Letter

variable {ℓ : GLetC} (hl : LetBelow N ℓ) {W : List WrapC} (hW : ∀ w ∈ W, SumsBelow N w.2.2)
include hl

include hW

end Letter

section Rules

variable {lets : List GLetC} (hlets : ∀ ℓ ∈ lets, LetBelow N ℓ) {W : List WrapC} (hW : ∀ w ∈ W, SumsBelow N w.2.2)
include hlets

include hW

end Rules

section Overlaps

variable {lets : List GLetC} (hlets : ∀ ℓ ∈ lets, LetBelow N ℓ) {W : List WrapC} (hW : ∀ w ∈ W, SumsBelow N w.2.2)
  {rules : List RulC} (hrules : ∀ r ∈ rules, RulBelow N r) (fac : List ℕ)
include hlets hW hrules

end Overlaps

end Checks

/-! ### The encoding blocks of a shape -/

section Blocks

variable {N : ℕ} {s : Shape} (hs : TablesBelow N s)
include hs

variable {bas : List ℕ} (hbas : ∀ k ∈ bas, k < N)
include hbas

end Blocks

/-! ### The identities of the column form -/

section ColsIds

open Cols RowsEnc

variable {N : ℕ} {t : Shape} (ht : TablesBelow N t)
include ht

variable {bas : List ℕ} (hbas : ∀ k ∈ bas, k < N)
include hbas

end ColsIds

/-! ### The palette of the odd branch and the blocks of the decoded span -/

section Palette

open Cols OddPal

variable {N : ℕ}

end Palette

/-! ### The answer tests and the decoding -/

section Forms

variable {N : ℕ} {V : LTab} (hV : LTabBelow N V)
include hV

variable {brg : List BrgC} (hb : ∀ i, (brg.getD i default).2.2.2 < N)
include hb

end Forms

section AnsForms

variable {N : ℕ} {V : LTab} (hV : LTabBelow N V) {lets : List GLetC} (hlets : ∀ ℓ ∈ lets, LetBelow N ℓ)
  {W : List WrapC} (hW : ∀ w ∈ W, SumsBelow N w.2.2) {rules : List RulC} (hrules : ∀ r ∈ rules, RulBelow N r)
  (fac : List ℕ) {ans : List AnsC} (hans : ∀ a ∈ ans, AnsBelow N a)
include hV hlets hW hrules hans

variable {brg : List BrgC} (hb : ∀ i, (brg.getD i default).2.2.2 < N)
include hb

end AnsForms

/-! ### The grading part at its letter table -/

section Graded

variable {N : ℕ} {s : Shape} {g : GPart} (hV : LTabBelow N (ltabOf s g)) (hg : GBelow N g)
include hV hg

end Graded

/-! ### The bounds read from rule (VB1) -/

section FromVB1

variable {c : SheetCode} {w : PrimCert} {s : Shape} {g : GPart} {lay : Cols.ColsLayout} {dGr : ℕ}

theorem vb1BoundsAny (h : VB1AtAny c w s g lay dGr) : VB1Bounds s g lay := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := laySlots_mem h.slots_lt.1
  have hN : 0 < s.mats.length := by omega
  obtain ⟨hg, hbas, hout⟩ := gBelow_of hN h.slots_lt.2
  have hT : TablesBelow s.mats.length s :=
    ⟨hN, tableIn_lt h.swaps, tableIn_lt h.remPass, tableIn_lt h.actL, tableIn_lt h.actR,
      fun row hr blk hb x hx => ((h.eblocks.2 row hr).2 blk hb x hx).2⟩
  have hrowsL : ∀ row ∈ (List.range (s.dims.length + 1)).map (fun c => s.actL.getD c []) ++ g.outer.map (·.2.1),
      ∀ k ∈ row, k < s.mats.length := by
    intro row hr k hk
    rcases List.mem_append.1 hr with hr | hr
    · obtain ⟨c, _, rfl⟩ := List.mem_map.1 hr
      exact listGetD_rows hT.actL c k hk
    · obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hr
      exact (hout o ho).1 k hk
  have hrowsR : ∀ row ∈ (List.range (s.dims.length + 1)).map (fun c => s.actR.getD c []) ++ g.outer.map (·.2.2),
      ∀ k ∈ row, k < s.mats.length := by
    intro row hr k hk
    rcases List.mem_append.1 hr with hr | hr
    · obtain ⟨c, _, rfl⟩ := List.mem_map.1 hr
      exact listGetD_rows hT.actR c k hk
    · obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hr
      exact (hout o ho).2 k hk
  refine ⟨⟨hN, h1, h2, h3, h4, h5, h6, h7, fun r hr t ht => ⟨h8 r hr t ht, ?_⟩⟩, hg, hT,
    ⟨hN, fun c i => listGetD2_lt hrowsL hN c i, fun c i => listGetD2_lt hrowsR hN c i,
      fun i => listGetD_lt hbas hN i⟩,
    ⟨hN, hT.swaps, hT.remPass, hrowsL, hrowsR, hT.eblocks⟩,
    fun e he => (h.catGens.2 e he).1, fun b hb => (h.bmaps b hb).2.2, fun t ht => (h.symGens t ht).1⟩
  obtain ⟨a, ha, he⟩ := List.mem_map.1 ((h.layRowKeys r hr).2 t ht)
  rw [← he]; exact h6 a ha

end FromVB1

/-! ### The rows of the layout -/

section Rows

open Cols OddPal

end Rows

/-! ### The required identities and the requests -/

section Main

open Cols OddPal

variable {c : SheetCode} {w : PrimCert} {s : Shape} {g : GPart} {lay : Cols.ColsLayout} {dGr : ℕ}

/-- **Every identity that validity asks for names slots of the shape**, on a certificate within rule (VB1), with
the encoding slots of the sorts after the palette and, without bridges, the slots of the blocks of the decoded span
below the number of the matrices. -/
theorem tokSlots_reqIdsAllAny (_hlay : s.layout Cols.ColsLayout = some lay) (h : VB1AtAny c w s g lay dGr)
    (hpal : (oddGensC ((cycOf c w).getD default)).length +
      2 * 2 ^ (((cycOf c w).getD default).1 + 1) ≤ s.mats.length)
    (hblk : g.brg = [] → BlockSlotsBelow s lay) :
    ∀ e ∈ reqIdsAll c w s g lay, ∀ k ∈ tokSlots e.1 ++ tokSlots e.2, k < s.mats.length := by
  have hB := vb1BoundsAny h
  have hT : TablesBelow s.mats.length s.fillUniv := tablesBelow_congr hB.tab rfl rfl rfl rfl rfl
  have hTc : TablesBelow s.mats.length (colShape s.fillUniv g lay) :=
    tablesBelow_congr hB.outerTab rfl rfl rfl rfl rfl
  have hTl : TablesBelow s.mats.length (layShape s g) := by
    unfold layShape; split_ifs
    · exact hT
    · exact hB.outerTab
  have hrows : ∀ r ∈ lay.2.2.2.2, TokBelow s.mats.length r.1 := fun r hr =>
    tb_reqRowKeys hTl hB.layB (tb_oddLeafD _ hpal) _ ((h.layRowKeys r hr).1)
  have hpb := tb_oddPullW hpal
  suffices hI : IdsBelow s.mats.length (reqIdsAll c w s g lay) by
    intro e he k hk
    rcases List.mem_append.1 hk with hk | hk
    · exact tokSlots_iff.2 (hI e he).1 k hk
    · exact tokSlots_iff.2 (hI e he).2 k hk
  simp only [reqIdsAll, ids_append]
  refine ⟨⟨?_, ids_reqIdsGraded hB.ltab hB.gB⟩, ids_slotEqIds hT hB.cat hB.bmaps hB.symGens⟩
  split_ifs with hbr
  · have hk := hblk hbr
    simp only [reqIdsPlain, ids_append]
    exact ⟨⟨⟨ids_colIds hT hB.layB hrows hpb, ids_blkReq hT hB.layB hk.cols hk.dec⟩,
      ids_sizeReq hT hB.layB.bas⟩, ids_oddMoreW hT hB.layB hpal⟩
  · simp only [reqIdsBrg, ids_append, ids_flatMap, ids_cons, ids_nil, and_true]
    refine ⟨⟨⟨⟨⟨ids_colIds hTc hB.layB hrows hpb, ids_blkSz hTc hB.layB, by simp [colId, hB.layB.ell]⟩,
      ids_oddMoreW hTc hB.layB hpal⟩, fun e he => ids_rdIds hB.ltab _ _ (origGens_lt hB.layB e he)⟩,
      fun t ht => (ansTestsAll_below hB.ltab hB.gB lay (origGens_lt hB.layB) t ht).2⟩, fun e he => ?_⟩
    have := decEntsLay_below hB.ltab hB.gB hT lay hB.layB.bas hB.layB.ell hB.layB.cols e he
    have hm : s.fillUniv.mats.length = s.mats.length := rfl
    rw [hm]
    exact ⟨ids_slotIdsOf this.1, ids_slotIdsOf this.2⟩

/-- **Every request of the completed grading part names slots of the shape**, on a certificate within rule
(VB1). -/
theorem tokSlots_reqTableAny (hlay : s.layout Cols.ColsLayout = some lay) (h : VB1AtAny c w s g lay dGr) :
    ∀ m ∈ reqTable s.fillUniv g, ∀ op ∈ m.drop 2, op.1 = 0 → op.2.1 < s.mats.length := by
  have hB := vb1BoundsAny h
  have hT : TablesBelow s.mats.length s.fillUniv := tablesBelow_congr hB.tab rfl rfl rfl rfl rfl
  have hl : s.fillUniv.layout Cols.ColsLayout = some lay := hlay
  have hM : TMsBelow s.mats.length (reqList s.fillUniv g) := by
    simp only [reqList, tms_append, hl, Option.elim]
    refine ⟨⟨tms_reqMems hB.ltab hB.gB hB.cat, ?_⟩, ?_⟩
    · simp only [tms_flatMap]
      intro a ha
      exact tms_ansMems hB.ltab hB.gB.lets hB.gB.wraps _ (hB.gB.ans a ha)
    · split_ifs
      · simp
      · simp only [tms_flatMap]
        intro t ht
        exact (ansTestsAll_below hB.ltab hB.gB lay (origGens_lt hB.layB) t ht).1
  intro m hm op hop h0
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hm
  simp only [packRequest, List.drop_succ_cons, List.drop_zero, List.mem_map] at hop
  obtain ⟨a, ha, rfl⟩ := hop
  exact hM x hx a ha h0

section Append

set_option smartUnfolding false

variable (t : Shape) (vs : List DSlot) (ids : List (List MTok × List MTok))

end Append

end Main

end SymPlGH.Paper.PrintedRows

