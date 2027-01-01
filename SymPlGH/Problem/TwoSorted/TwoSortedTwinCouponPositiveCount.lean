module

public import SymPlGH.Problem.TwoSorted.TwoSortedTwinCouponSolve
public import SymPlGH.Complexity.Structured.FramedListZipDefault
public import SymPlGH.Complexity.Structured.FramedListAllBool

/-! Positive coupon counts on the flagged joining occurrences. -/

@[expose] public section

namespace SymPlGH.TwoSorted.TwinPhaseCompletionData

open PlanarCounting.Statement
open SymPlGH SymPlGH.IncidenceCongruence
open SymPlGH.Bridge.FiniteNetworkCyclicSmith
open SymPlGH.Complexity SymPlGH.Complexity.Structured
open scoped Matrix

noncomputable section

abbrev TwoSortedTwinCouponPositiveCount.CountBits := natBitEncoding
open TwoSortedTwinCouponPositiveCount
abbrev FlagBits_twoSortedTwinCouponPositiveCount := boolBitEncoding
abbrev CountWordBits := listBitEncoding CountBits
abbrev FlagWordBits := listBitEncoding FlagBits_twoSortedTwinCouponPositiveCount
abbrev TwoSortedTwinCouponPositiveCount.EntryBits := prodBitEncoding CountBits FlagBits_twoSortedTwinCouponPositiveCount

def positiveConnectorEntryProgram (M : ℕ) :
    Program (ℕ × Bool) ℕ EntryBits CountBits := by
  let count := projectFirst CountBits FlagBits_twoSortedTwinCouponPositiveCount
  let flag := projectSecond CountBits FlagBits_twoSortedTwinCouponPositiveCount
  let zero := equal.comp (count.fanout (constant EntryBits CountBits 0))
  let needsCopy := andBoolProgram.comp (flag.fanout zero)
  let fullPeriod := constant EntryBits CountBits M
  exact (selectByBool CountBits).comp (needsCopy.fanout (fullPeriod.fanout count))

private theorem positiveConnectorEntryProgram_run (M count : ℕ) (flag : Bool) :
    (positiveConnectorEntryProgram M).run (count, flag) =
      if flag = true ∧ count = 0 then M else count := by
  cases flag <;> by_cases hzero : count = 0 <;> simp [positiveConnectorEntryProgram, hzero]

def positiveConnectorRowsProgram (M : ℕ) :
    Program (List ℕ × List Bool) (List ℕ) (prodBitEncoding CountWordBits FlagWordBits)
      CountWordBits :=
  (mapFramedList (positiveConnectorEntryProgram M)).comp
    (zipFramedListsWithDefault CountBits FlagBits_twoSortedTwinCouponPositiveCount false)

private theorem positiveConnectorRowsProgram_run (M : ℕ) (count : List ℕ) (flags : List Bool)
    (hlen : count.length = flags.length) :
    (positiveConnectorRowsProgram M).run (count, flags) =
      (count.zip flags).map (fun entry => if entry.2 = true ∧ entry.1 = 0 then M else entry.1) := by
  rw [positiveConnectorRowsProgram, Program.comp_run, mapFramedList_run,
    zipFramedListsWithDefault_eq_zip_of_length_eq CountBits FlagBits_twoSortedTwinCouponPositiveCount false count flags hlen]
  apply congrArg (fun f => List.map f (count.zip flags))
  funext entry
  exact positiveConnectorEntryProgram_run M entry.1 entry.2

variable {field : ExactFieldPresentation} {l r c d : ℕ}
    (D : TwinPhaseCompletionData field l r c d)

/-- A zero count on a required joining occurrence is written as a
full period. All other canonical counts are retained. -/
def couponPositiveCountProgram :
    Program D.CouponSupportInput (List ℕ) D.couponSupportInputBits CountWordBits := by
  let support := (projectSecond (singleResidueBits D.completedPalette)
    flaggedPlaneInputBits).restrictInput (predicate := D.CouponSupportLaw)
  let flags := flaggedFlagsProgram.comp support
  exact (positiveConnectorRowsProgram D.couponModulus).comp
    (D.couponResidueProgram.fanout flags)

/-- The positive count program writes a bounded positive multiplicity per edge. -/
theorem couponPositiveCountProgram_run (input : D.CouponSupportInput) :
    D.couponPositiveCountProgram.run input =
      List.ofFn fun e : Fin input.val.2.val.1.val.edges.length =>
        boundedMultiplicity
          (residueWordVector D.couponModulus input.val.2.val.1.val.edges.length
            (D.couponResidueProgram.run input) e)
          (input.val.2.flag e) := by
  let M := D.couponModulus
  let support := input.val.2
  let n := support.val.1.val.edges.length
  let word := D.couponResidueProgram.run input
  have hword := D.couponResidueProgram_exact input
  have hlen : word.length = n := hword.1
  have hbound : ∀ entry ∈ word, entry < M := hword.2.1
  change (positiveConnectorRowsProgram M).run (word, support.val.2) = _
  rw [positiveConnectorRowsProgram_run M word support.val.2 (hlen.trans support.property.symm)]
  apply List.ext_getElem
  · simp only [List.length_map, List.length_zip, hlen, support.property, List.length_ofFn]
    exact min_self n
  · intro i hi hj
    have hin : i < n := by simpa only [List.length_ofFn] using hj
    have hiword : i < word.length := by simpa only [hlen] using hin
    have hvalue : (residueWordVector M n word ⟨i, hin⟩).val = word[i] := by
      have hlt := hbound word[i] (List.getElem_mem hiword)
      simp only [residueWordVector, List.getElem?_eq_getElem hiword, Option.getD_some,
        ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
    rw [List.getElem_map, List.getElem_zip, List.getElem_ofFn]
    change (if support.flag ⟨i, hin⟩ = true ∧ word[i] = 0 then M else word[i]) =
      boundedMultiplicity (residueWordVector M n word ⟨i, hin⟩) (support.flag ⟨i, hin⟩)
    rw [boundedMultiplicity, hvalue]

/-- The full-period replacement preserves every incidence relation and
keeps each physical multiplicity bounded by the fixed modulus. -/
theorem couponPositiveCountProgram_exact (input : D.CouponSupportInput) :
    let g := input.val.2.val.1.val
    let word := D.couponPositiveCountProgram.run input
    word.length = g.edges.length ∧ (∀ entry ∈ word, entry ≤ D.couponModulus) ∧
      (g.residueIncidenceMatrix D.couponModulus).mulVec
        (residueWordVector D.couponModulus g.edges.length word) =
        Fin.addCases (D.couponSupportLeftDemand input) (D.couponSupportRightDemand input) := by
  let _ : NeZero D.couponModulus := ⟨Nat.ne_of_gt D.couponModulus_pos⟩
  let n := input.val.2.val.1.val.edges.length
  let word := D.couponPositiveCountProgram.run input
  let canonical := D.couponResidueProgram.run input
  have hvec : residueWordVector D.couponModulus n word =
      residueWordVector D.couponModulus n canonical := by
    funext e
    have hindex : e.val < word.length := by
      change e.val < (D.couponPositiveCountProgram.run input).length
      rw [D.couponPositiveCountProgram_run, List.length_ofFn]
      exact e.isLt
    change (word[e.val]?.getD 0 : ZMod D.couponModulus) =
      residueWordVector D.couponModulus n canonical e
    rw [List.getElem?_eq_getElem hindex, Option.getD_some]
    have hword := D.couponPositiveCountProgram_run input
    have heq : word[e.val] = boundedMultiplicity
        (residueWordVector D.couponModulus n canonical e) (input.val.2.flag e) := by
      simp only [word, hword, List.getElem_ofFn, canonical, n]
    rw [heq, boundedMultiplicity_cast]
  change word.length = n ∧ (∀ entry ∈ word, entry ≤ D.couponModulus) ∧ _
  refine ⟨by simp [word, n, D.couponPositiveCountProgram_run], ?_, ?_⟩
  · intro entry hentry
    change entry ∈ D.couponPositiveCountProgram.run input at hentry
    rw [D.couponPositiveCountProgram_run, List.mem_ofFn] at hentry
    obtain ⟨edge, rfl⟩ := hentry
    exact boundedMultiplicity_le _ _
  · rw [hvec]
    exact (D.couponResidueProgram_exact input).2.2

end
end SymPlGH.TwoSorted.TwinPhaseCompletionData
