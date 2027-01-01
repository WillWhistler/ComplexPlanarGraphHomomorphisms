module

public import SymPlGH.Problem.AddressedPostorderTape
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Insert

/-!
# Bound the expansion of an addressed postorder archive

Every referenced owner is consumed at most once and was
allocated earlier. The sum of the lengths of all still available
owner tapes increases by at most the new local row length.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record.AddressedPostorder

open SymPlGH
open scoped BigOperators

variable {Symbol : Type}

local notation "LocalRow" => List (Symbol ⊕ ℕ)
local notation "LocalRows" => List (List (Symbol ⊕ ℕ))
local notation "Tape" => List Symbol

/-- The earlier owner references in the exact local row order. -/
def rowReferences (row : LocalRow) : List ℕ := row.filterMap Sum.getRight?

/-- The sequence of all references emitted by the archived rows. -/
def references (rows : LocalRows) : List ℕ := rows.flatMap rowReferences

/-- Every reference is to an owner already appended. -/
def EarlierReferences (rows : LocalRows) : Prop :=
  ∀ i (row : LocalRow), rows[i]? = some row → ∀ owner ∈ rowReferences row, owner < i

private def openOwners (rows : LocalRows) : Finset ℕ :=
  Finset.range rows.length \ (references rows).toFinset

private def tapeWeight (weight : Symbol → ℕ) (tape : Tape) : ℕ := (tape.map weight).sum

private def ownerWeight (weight : Symbol → ℕ) (tapes : List Tape) (owner : ℕ) : ℕ :=
  tapeWeight weight (tapes[owner]?.getD [])

private def localWeight (weight : Symbol → ℕ) (row : LocalRow) : ℕ :=
  tapeWeight weight (row.filterMap Sum.getLeft?)

private def localRowsWeight (weight : Symbol → ℕ) (rows : LocalRows) : ℕ :=
  (rows.map (localWeight weight)).sum

private theorem expandRow_weight (weight : Symbol → ℕ) (row : LocalRow) (read : ℕ → Tape) :
    tapeWeight weight (row.flatMap (readInstruction read)) =
      localWeight weight row + ((rowReferences row).map (fun i => tapeWeight weight (read i))).sum := by
  induction row with
  | nil => simp [rowReferences,localWeight,tapeWeight]
  | cons first rest ih =>
    rcases first with literal | owner
    · unfold rowReferences localWeight tapeWeight at ih ⊢
      simp only [List.flatMap_cons,readInstruction,List.singleton_append,List.map_cons,List.sum_cons,
        List.filterMap_cons,Sum.getLeft?_inl,Sum.getRight?_inl]
      omega
    · unfold rowReferences localWeight tapeWeight at ih ⊢
      simp only [List.flatMap_cons,readInstruction,List.map_append,List.sum_append,
        List.filterMap_cons,Sum.getLeft?_inr,Sum.getRight?_inr,List.map_cons,List.sum_cons]
      omega

private theorem refSum_finset (indices : List ℕ) (distinct : indices.Nodup) (value : ℕ → ℕ) :
    ∑ i ∈ indices.toFinset, value i = (indices.map value).sum := by
  induction indices with
  | nil => simp
  | cons first rest ih =>
    obtain ⟨fresh,good⟩ := List.nodup_cons.mp distinct
    have off : first ∉ rest.toFinset := by simpa only [List.mem_toFinset] using fresh
    rw [List.toFinset_cons,Finset.sum_insert off,ih good,List.map_cons,List.sum_cons]

private theorem archive_frontier_append (rows : LocalRows) (row : LocalRow)
    (allocated : EarlierReferences (rows ++ [row])) :
    let used := (rowReferences row).toFinset
    let previous := openOwners rows
    openOwners (rows ++ [row]) = insert rows.length (previous \ used) := by
  intro used previous
  have old (j : ℕ) (seen : j ∈ references rows) : j < rows.length := by
    obtain ⟨source,inRows,mentions⟩ := List.mem_flatMap.mp seen
    obtain ⟨i,atRow⟩ := List.mem_iff_getElem?.mp inRows
    have fits := (List.getElem?_eq_some_iff.mp atRow).1
    have same : (rows ++ [row])[i]? = some source := (List.getElem?_append_left fits).trans atRow
    exact (allocated i source same j mentions).trans fits
  have thisRow (j : ℕ) (seen : j ∈ rowReferences row) : j < rows.length :=
    allocated rows.length row (by simp) j seen
  ext j
  simp only [openOwners,used,previous,references,List.flatMap_append,List.flatMap_cons,
    List.flatMap_nil,List.append_nil,List.length_append,List.length_singleton,Finset.mem_sdiff,Finset.mem_insert,
    Finset.mem_range,List.mem_toFinset,List.mem_append,not_or]
  constructor
  · rintro ⟨fits,notOld,notNew⟩
    by_cases same : j = rows.length
    · exact Or.inl same
    · exact Or.inr ⟨⟨by omega,notOld⟩,notNew⟩
  · rintro (rfl | ⟨⟨fits,notOld⟩,notNew⟩)
    · exact ⟨Nat.lt_succ_self _,fun h => (old _ h).false,fun h => (thisRow _ h).false⟩
    · exact ⟨fits.trans (Nat.lt_succ_self _),notOld,notNew⟩

private theorem postorders_frontierWeight (weight : Symbol → ℕ) (rows : LocalRows)
    (linear : (references rows).Nodup) (earlier : EarlierReferences rows) :
    (∑ i ∈ openOwners rows, ownerWeight weight (postorders rows) i) = localRowsWeight weight rows ∧
    ∀ tape ∈ postorders rows, tapeWeight weight tape ≤ localRowsWeight weight rows := by
  induction rows using List.reverseRecOn with
  | nil => simp [openOwners,references,postorders,localRowsWeight]
  | append_singleton rows row prior =>
    let children := rowReferences row
    let used := children.toFinset
    let frontier := openOwners rows
    let old := postorders rows
    let opened := row.flatMap (readInstruction (fun i => old[i]?.getD []))
    let all := rows ++ [row]
    have written : postorders all = old ++ [opened] := by
      simp only [all,postorders,appendRow,List.foldl_append,List.foldl_cons,List.foldl_nil,old,opened]
      rfl
    have refAppend : references all = references rows ++ children := by
      simp [all,references,children]
    have distinct : (references rows ++ children).Nodup := refAppend ▸ linear
    obtain ⟨oldDistinct,newDistinct,separated⟩ := List.nodup_append.mp distinct
    have earlierOld : EarlierReferences rows := by
      intro i source found owner reference
      have fits := (List.getElem?_eq_some_iff.mp found).1
      exact earlier i source ((List.getElem?_append_left fits).trans found) owner reference
    have prev := prior oldDistinct earlierOld
    have low (j : ℕ) (child : j ∈ used) : j < rows.length :=
      earlier rows.length row (by simp) j (List.mem_toFinset.mp child)
    have included : used ⊆ frontier := by
      intro j hj
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr (low j hj),fun hm =>
        separated j (List.mem_toFinset.mp hm) j (List.mem_toFinset.mp hj) rfl⟩
    let measured := ownerWeight weight
    have local_width : tapeWeight weight opened = localWeight weight row + ∑ i ∈ used, measured old i := by
      rw [refSum_finset children newDistinct (measured old)]
      exact expandRow_weight weight row (fun i => old[i]?.getD [])
    have roots : openOwners all = insert rows.length (frontier \ used) := archive_frontier_append rows row earlier
    have off : rows.length ∉ frontier \ used := by
      intro live
      exact (Finset.mem_range.mp (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp live).1).1).false
    have beforeWidth (j : ℕ) (fits : j < rows.length) : measured (postorders all) j = measured old j := by
      have h : j < old.length := by simpa only [old,postorders_length] using fits
      dsimp only [measured]
      rw [ownerWeight,written,List.getElem?_append_left h]
      rfl
    have newWidth : measured (postorders all) rows.length = tapeWeight weight opened := by
      dsimp only [measured]
      rw [ownerWeight,written,show rows.length = old.length from (postorders_length rows).symm]
      simp
    have sumWidths : (∑ i ∈ openOwners all, measured (postorders all) i) =
        tapeWeight weight opened + ∑ i ∈ frontier \ used, measured old i := by
      rw [roots,Finset.sum_insert off,newWidth]
      apply congrArg (tapeWeight weight opened + ·)
      apply Finset.sum_congr rfl
      intro i keep
      exact beforeWidth i (Finset.mem_range.mp (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp keep).1).1)
    have total := Finset.sum_sdiff (f := measured old) included
    have budget : localRowsWeight weight all = localRowsWeight weight rows + localWeight weight row := by
      simp [localRowsWeight,all]
    have frontierWidth : (∑ i ∈ openOwners all, measured (postorders all) i) = localRowsWeight weight all := by
      rw [sumWidths,budget]
      have oldWidth := prev.1
      change (∑ i ∈ frontier, measured old i) = localRowsWeight weight rows at oldWidth
      omega
    refine ⟨frontierWidth,?_⟩
    intro tape visible
    rw [written] at visible
    rcases List.mem_append.mp visible with saved | current
    · rw [budget]
      exact (prev.2 tape saved).trans (Nat.le_add_right _ _)
    · have added : tape = opened := List.mem_singleton.mp current
      have currentRoot : rows.length ∈ openOwners all := by rw [roots]; exact Finset.mem_insert_self ..
      rw [added,← newWidth]
      exact (Finset.single_le_sum (fun _ _ => Nat.zero_le _) currentRoot).trans frontierWidth.le

private theorem constant_weight (tokens : Tape) : (tokens.map (fun _ => (1 : ℕ))).sum = tokens.length := by
  induction tokens <;> simp_all [Nat.add_comm]

private theorem localRowsWeight_one_le (rows : LocalRows) :
    localRowsWeight (fun _ => 1) rows ≤ (rows.map List.length).sum := by
  induction rows with
  | nil => exact Nat.le_refl _
  | cons row rest ih =>
    change localWeight (fun _ => 1) row + localRowsWeight (fun _ => 1) rest ≤ row.length + (rest.map List.length).sum
    rw [localWeight,tapeWeight,constant_weight]
    exact Nat.add_le_add (List.length_filterMap_le _ _) ih

/-- A mixed archive with strictly earlier, single-use references
has no expanded tape longer than its raw local instruction count. -/
theorem postorders_length_le_localInstructions (rows : LocalRows)
    (linear : (references rows).Nodup) (earlier : EarlierReferences rows)
    (tape : Tape) (printed : tape ∈ postorders rows) :
    tape.length ≤ (rows.map List.length).sum := by
  have measured := (postorders_frontierWeight (fun _ => 1) rows linear earlier).2 tape printed
  rw [tapeWeight,constant_weight] at measured
  exact measured.trans (localRowsWeight_one_le rows)

/-- The standard bounded reader is exact on any mixed archive
whose physical ownership gives strictly earlier single-use rows. -/
theorem postordersProgram_exact_of_linearReferences (symbolBits : BitEncoding Symbol) (rows : LocalRows)
    (linear : (references rows).Nodup) (earlier : EarlierReferences rows) :
    (postordersProgram symbolBits).run rows = postorders rows := by
  apply postordersProgram_exact
  intro tape inRows
  have width := postorders_length_le_localInstructions rows linear earlier tape inRows
  have count := sum_lengths_le_nestedListBitEncodingSize (sumBitEncoding symbolBits natBitEncoding) rows
  refine width.trans (count.trans ?_)
  nlinarith

end SymPlGH.Record.AddressedPostorder
