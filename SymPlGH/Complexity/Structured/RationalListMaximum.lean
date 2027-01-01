module

public import SymPlGH.Complexity.Structured.RationalNonnegativeProgram
public import SymPlGH.Complexity.Structured.RationalNormalization
public import SymPlGH.Complexity.Structured.ThreadedListFold
public import SymPlGH.Complexity.Structured.Conditional
public import SymPlGH.Complexity.Structured.Constant
public import SymPlGH.Complexity.Structured.ProductRouting
public import SymPlGH.Encoding.ListSizeMonotone
public import Mathlib.Tactic

/-!
# Exact maximum of a framed rational list

The accumulator is always the initial value or a physically present
entry. Its encoded length therefore fits in the source word at every
prefix of the fold.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

open SymPlGH.Complexity.TM2ThreadedListFold

abbrev RationalListMaximum.Q := ratBitEncoding
open RationalListMaximum
abbrev RationalListMaximum.QL := listBitEncoding Q
abbrev RationalListMaximum.QQ := prodBitEncoding Q Q

/-- Compute the maximum of two canonical rational values. -/
noncomputable def rationalMaximumProgram :
    Program (ℚ × ℚ) ℚ QQ Q := by
  let first := projectFirst Q Q
  let second := projectSecond Q Q
  let firstGeSecond :=
    rationalNonnegativeProgram.comp rationalSubtraction
  exact ((selectByBool Q).comp
    (firstGeSecond.fanout (first.fanout second))).transport
      (fun pair => max pair.1 pair.2)
      (by
        rintro ⟨a, b⟩
        change
          (if (rationalNonnegativeProgram.comp
                rationalSubtraction).run (a, b)
            then a else b) = max a b
        simp only [Program.comp_run,
          rationalNonnegativeProgram_run,
          rationalSubtraction_run]
        by_cases h : b ≤ a
        · have hs : 0 ≤ a - b := sub_nonneg.mpr h
          simp [hs, max_eq_left h]
        · have hba : a ≤ b := le_of_lt (lt_of_not_ge h)
          have hs : ¬ 0 ≤ a - b := by simpa [sub_nonneg] using h
          simp [hs, max_eq_right hba])

/-- The program computes the maximum of two rationals. -/
@[simp] theorem rationalMaximumProgram_run
    (first second : ℚ) :
    rationalMaximumProgram.run (first, second) =
      max first second := rfl

/-- The left-fold maximum is the initial value or an entry of the list. -/
theorem rationalFoldlMax_mem
    (initial : ℚ) (entries : List ℚ) :
    entries.foldl max initial ∈ initial :: entries := by
  induction entries generalizing initial with
  | nil => simp
  | cons entry entries ih =>
      simp only [List.foldl_cons]
      rcases le_total initial entry with h | h
      · rw [max_eq_right h]
        exact List.mem_cons_of_mem _ (ih entry)
      · rw [max_eq_left h]
        rcases List.mem_cons.mp (ih initial) with hfirst | htail
        · simp [hfirst]
        · exact List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ htail)

theorem rationalMaximum_prefixBound :
    IntermediateStateSizeBound Q Q
      rationalMaximumProgram.run
      (monomialMajorant 2 1) := by
  intro initial entries consumed remaining hsplit
  have hmember :
      stateAfter rationalMaximumProgram.run
        initial consumed ∈ initial :: consumed := by
    simpa [stateAfter] using rationalFoldlMax_mem initial consumed
  have hprefix :
      QL.size consumed ≤ QL.size entries :=
    SymPlGH.listBitEncoding_size_le_of_sublist Q
      (by rw [hsplit]; exact List.sublist_append_left consumed remaining)
  change (listBitEncoding Q).size consumed ≤
    (listBitEncoding Q).size entries at hprefix
  have hsize :
      Q.size (stateAfter rationalMaximumProgram.run
        initial consumed) ≤
        Q.size initial + (listBitEncoding Q).size entries := by
    rcases List.mem_cons.mp hmember with hfirst | hentry
    · rw [hfirst]
      omega
    · have hcell :=
        SymPlGH.bitEncoding_size_le_listBitEncoding_size_of_mem
          Q consumed _ hentry
      omega
  simp only [monomialMajorant_eval, pow_one,
    inputEncoding, prodBitEncoding_size] at ⊢
  omega

/-- Maximum of a framed rational list and an explicit initial value. -/
noncomputable def rationalMaximumFoldProgram :
    Program (ℚ × List ℚ) ℚ
      (inputEncoding Q Q) Q :=
  threadedListFold Q Q rationalMaximumProgram 2 1
    rationalMaximum_prefixBound

/-- The program folds the maximum over the list from the initial value. -/
@[simp] theorem rationalMaximumFoldProgram_run
    (initial : ℚ) (entries : List ℚ) :
    rationalMaximumFoldProgram.run (initial, entries) =
      entries.foldl max initial := rfl

/-- Maximum absolute value of a physically framed nonnegative
rational list. The empty list has maximum zero. -/
noncomputable def rationalListMaximumProgram :
    Program (List ℚ) ℚ QL Q :=
  rationalMaximumFoldProgram.comp
    ((constant QL Q (0 : ℚ)).fanout
      (Program.identity QL))

/-- The program returns the maximum of the list and zero. -/
@[simp] theorem rationalListMaximumProgram_run
    (entries : List ℚ) :
    rationalListMaximumProgram.run entries =
      entries.foldl max 0 := rfl

/-- The starting value is a lower bound on the completed maximum. -/
theorem rationalFoldlMax_initial_le
    (initial : ℚ) (entries : List ℚ) :
    initial ≤ entries.foldl max initial := by
  induction entries generalizing initial with
  | nil => simp
  | cons entry entries ih =>
      simp only [List.foldl_cons]
      exact (le_max_left initial entry).trans
        (ih (max initial entry))

/-- Every physically present entry is at most the completed maximum. -/
theorem rationalFoldlMax_entry_le
    (initial : ℚ) (entries : List ℚ)
    (entry : ℚ) (hentry : entry ∈ entries) :
    entry ≤ entries.foldl max initial := by
  induction entries generalizing initial with
  | nil => simp at hentry
  | cons head tail ih =>
      simp only [List.foldl_cons]
      rcases List.mem_cons.mp hentry with heq | htail
      · rw [heq]
        exact (le_max_right initial head).trans
          (rationalFoldlMax_initial_le (max initial head) tail)
      · exact ih (max initial head) htail

/-- A strictly positive maximum is attained by an input entry. -/
theorem rationalListMaximum_attained
    (entries : List ℚ)
    (hpositive : 0 < rationalListMaximumProgram.run entries) :
    ∃ entry ∈ entries,
      entry = rationalListMaximumProgram.run entries := by
  rw [rationalListMaximumProgram_run] at hpositive ⊢
  rcases List.mem_cons.mp
      (rationalFoldlMax_mem 0 entries) with hzero | hentry
  · rw [hzero] at hpositive
    exact (False.elim ((lt_irrefl 0) hpositive))
  · exact ⟨_, hentry, rfl⟩

end SymPlGH.Complexity.Structured
