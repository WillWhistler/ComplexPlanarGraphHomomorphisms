module

public import SymPlGH.Problem.Checkerboard.CheckerboardMacroTrackRenumber
public import Mathlib.Data.List.Perm.Subperm

/-!
# Charge changes of ranks only to the printed track order
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record

open SymPlGH SymPlGH.Complexity.Structured
open scoped Classical

/-- Affected physical track and its contact sites in forward order. -/
abbrev CheckerboardMacroTrackOrder := (ℕ ⊕ ℕ) × List ℕ

/-- The bit encoding of `CheckerboardMacroTrackOrder`. -/
abbrev checkerboardMacroTrackOrderBits : BitEncoding CheckerboardMacroTrackOrder :=
  prodBitEncoding (sumBitEncoding natBitEncoding natBitEncoding) (listBitEncoding natBitEncoding)

private abbrev Row := optionBitEncoding checkerboardMacroSiteBits
private abbrev Role := optionBitEncoding checkerboardMacroSiteRoleBits
private abbrev N := natBitEncoding

private theorem natSize_le_succ (n : ℕ) : N.size n ≤ n+1 := by
  rw [natBitEncoding_size_eq_natSize]
  apply Nat.size_le.mpr
  exact (show n < 2^n from Nat.lt_two_pow_self).trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_succ n))

def newRankCost (order : CheckerboardMacroTrackOrder) : ℕ :=
  8*(checkerboardMacroTrackOrderBits.size order+1)

private theorem freshRank_cost (order : CheckerboardMacroTrackOrder) (i : ℕ)
    (used : i ∈ order.2) :
    2*Role.size (some (.inr (.inr (order.1,order.2.idxOf i)))) ≤ newRankCost order := by
  have rank := natSize_le_succ (order.2.idxOf i)
  have fits := List.idxOf_lt_length_iff.mpr used
  have encoded := length_le_listBitEncodingSize N order.2
  rw [newRankCost,checkerboardMacroTrackOrderBits,prodBitEncoding_size]
  simp only [Role,optionBitEncoding_size_some,checkerboardMacroSiteRoleBits,
    sumBitEncoding_size_inr,checkerboardMacroTrackSlotBits,prodBitEncoding_size,N] at *
  change 2 * (2 * (sumBitEncoding N N).size order.1 + 1 + N.size (order.2.idxOf i) + 1 + 1 + 1) ≤
    8 * (2 * (sumBitEncoding N N).size order.1 + 1 + (listBitEncoding N).size order.2 + 1)
  change N.size (order.2.idxOf i) ≤ order.2.idxOf i + 1 at rank
  change order.2.length ≤ (listBitEncoding N).size order.2 at encoded
  omega

private theorem siteRank_cost (order : CheckerboardMacroTrackOrder) (i : ℕ)
    (site : Option CheckerboardMacroSite) :
    Row.size (site.map (checkerboardMacroRenumberTrackSite order.1 order.2 i)) ≤
      Row.size site + (if i ∈ order.2 then newRankCost order else 0) := by
  cases site with
  | none => simp
  | some s =>
    rcases s with ⟨role,ports⟩
    cases old_read : checkerboardMacroTrackSlot (some (role,ports)) with
    | none =>
      simp only [Option.map_some,checkerboardMacroRenumberTrackSite,old_read]
      exact Nat.le_add_right _ _
    | some stamp =>
      simp only [Option.map_some,checkerboardMacroRenumberTrackSite,old_read]
      by_cases same : stamp.1 = order.1
      · simp only [same,ite_true]
        by_cases used : i ∈ order.2
        · simp only [used,ite_true,Row,optionBitEncoding_size_some,checkerboardMacroSiteBits,prodBitEncoding_size]
          have cost := freshRank_cost order i used
          simp only [Role,optionBitEncoding_size_some] at cost
          omega
        · simp only [used,ite_false,Row,optionBitEncoding_size_some,checkerboardMacroSiteBits,prodBitEncoding_size,
            Nat.add_zero]
          have nonempty : 1 ≤ Role.size role := by
            cases role <;> simp [Role]
          rw [optionBitEncoding_size_none]
          change 1 ≤ (optionBitEncoding checkerboardMacroSiteRoleBits).size role at nonempty
          omega
      · rw [ite_eq_right same]
        exact Nat.le_add_right _ _

private theorem siteRowsRank_cost (order : CheckerboardMacroTrackOrder)
    (rows : List (Option CheckerboardMacroSite)) (start : ℕ) :
    listEncodingTokenCount Row (rows.mapIdx fun i site =>
      site.map (checkerboardMacroRenumberTrackSite order.1 order.2 (start+i))) ≤
      listEncodingTokenCount Row rows +
        newRankCost order * ((List.range' start rows.length).filter fun i => decide (i ∈ order.2)).length := by
  induction rows generalizing start with
  | nil => simp
  | cons row rows step =>
    simp only [List.mapIdx_cons,List.length_cons,List.range'_succ,
      listEncodingTokenCount,Nat.add_zero]
    have shift : (fun i site => (site : Option CheckerboardMacroSite).map
        (checkerboardMacroRenumberTrackSite order.1 order.2 (start+(i+1)))) =
      (fun i site => site.map (checkerboardMacroRenumberTrackSite order.1 order.2 (start+1+i))) := by
      funext i site
      rw [show start+(i+1) = start+1+i by omega]
    rw [shift]
    have next := step (start+1)
    have first := siteRank_cost order start row
    by_cases used : start ∈ order.2
    · simp only [used,ite_true] at first
      have present : (fun i : ℕ => decide (i ∈ order.2)) start = true := decide_eq_true used
      rw [List.filter_cons_of_pos (p := fun i : ℕ => decide (i ∈ order.2)) present, List.length_cons, Nat.mul_add,
          Nat.mul_one]
      omega
    · simp only [used,ite_false,Nat.add_zero] at first
      have absent : ¬ (fun i : ℕ => decide (i ∈ order.2)) start = true :=
        fun present => used (of_decide_eq_true present)
      rw [List.filter_cons_of_neg (p := fun i : ℕ => decide (i ∈ order.2)) absent]
      omega

/-- The positions that can grow are drawn from the written contact
order. Its charge therefore does not depend on the size of the
unaffected layout. -/
def checkerboardMacroTrackOrderCharge (order : CheckerboardMacroTrackOrder) : ℕ :=
  4 * newRankCost order * order.2.length

/-- Track renumbering increases the placement size by at most the charge of the order. -/
theorem checkerboardMacroTrackRenumberProgram_size (old : CheckerboardMacroPlacement)
    (order : CheckerboardMacroTrackOrder) :
    checkerboardMacroPlacementBits.size (checkerboardMacroTrackRenumberProgram.run (old,order)) ≤
      checkerboardMacroPlacementBits.size old + checkerboardMacroTrackOrderCharge order := by
  have bound := siteRowsRank_cost order old.1 0
  have count : ((List.range' 0 old.1.length).filter fun i => decide (i ∈ order.2)).length ≤ order.2.length := by
    apply List.Subperm.length_le
    have indices : (List.range' 0 old.1.length).Nodup := by
      simpa only [List.range_eq_range'] using (List.nodup_range (n := old.1.length))
    exact (indices.filter _).subperm (fun i used => of_decide_eq_true (List.mem_filter.mp used).2)
  have paid := Nat.mul_le_mul_left (newRankCost order) count
  rcases order with ⟨track,order⟩
  simp only [checkerboardMacroTrackRenumberProgram_run,checkerboardMacroPlacementBits,prodBitEncoding_size,
    checkerboardMacroTrackOrderCharge,listBitEncoding_size,Nat.mul_assoc]
  simp only [Nat.zero_add,Row] at bound
  dsimp only at paid
  omega

end SymPlGH.Record
