module

public import SymPlGH.Problem.AddressedPostorderBound
public import SymPlGH.Problem.White.WhiteBigonProjectedInstructions

/-!
# Resolve the original labels in a projected host archive

Each resolved row is the full postorder for its named owner.
The archive expands only the placed host instructions. The
words carried by the paid strips remain at their addresses.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Complexity.Structured

/-- Execute the same polynomial-time archive reader on the
projected instruction alphabet, including its original corner labels. -/
def projectedHostPostordersProgram :=
  AddressedPostorder.postordersProgram projectedHostTokenBits

/-- At each original owner address, the literal projected
row reads its placed tree when earlier references read theirs. -/
def ProjectedHostArchiveRead (rows : List (List ProjectedHostLocalInstruction))
    (tree : ℕ → ProjectedHostTree) : Prop :=
  AddressedPostorder.EarlierReferences rows ∧
  ∀ i (row : List ProjectedHostLocalInstruction), rows[i]? = some row →
    row.flatMap (readProjectedHostInstruction (fun earlier => (tree earlier).postorder)) = (tree i).postorder

private theorem readInstruction_projected (read : ℕ → List ProjectedHostToken) :
    AddressedPostorder.readInstruction read = readProjectedHostInstruction read := by
  funext inst
  cases inst <;> rfl

private theorem ProjectedHostArchiveRead.postorders_get
    {rows : List (List ProjectedHostLocalInstruction)} {tree : ℕ → ProjectedHostTree}
    (read : ProjectedHostArchiveRead rows tree) (i : ℕ) (inside : i < rows.length) :
    (AddressedPostorder.postorders rows)[i]? = some (tree i).postorder := by
  induction i using Nat.strong_induction_on with
  | ind i previous =>
    let prior := AddressedPostorder.postorders (rows.take i)
    have chosen : (AddressedPostorder.postorders rows)[i]? =
        some (rows[i].flatMap (readProjectedHostInstruction (fun j => prior[j]?.getD []))) := by
      simpa only [prior,readInstruction_projected] using AddressedPostorder.postorders_get_row rows i inside
    rw [chosen,← read.2 i rows[i] (List.getElem?_eq_getElem inside)]
    apply congrArg some
    apply congrArg List.flatten
    apply List.map_congr_left
    intro instruction present
    rcases instruction with literal | owner
    · rfl
    · have named : owner ∈ AddressedPostorder.rowReferences rows[i] := by
        unfold AddressedPostorder.rowReferences
        exact List.mem_filterMap.mpr ⟨.inr owner,present,rfl⟩
      have earlier := read.1 i rows[i] (List.getElem?_eq_getElem inside) owner named
      have old := previous owner earlier (earlier.trans inside)
      change prior[owner]?.getD [] = (tree owner).postorder
      rw [AddressedPostorder.postorders_get_before rows i owner (lt_min earlier (earlier.trans inside)),
        old,Option.getD_some]

/-- Read the exact placed syntax at its original owner number.
Single-use earlier references pay for the emitted tape. -/
theorem projectedHostPostordersProgram_reads
    {rows : List (List ProjectedHostLocalInstruction)} {tree : ℕ → ProjectedHostTree}
    (read : ProjectedHostArchiveRead rows tree) (linear : (AddressedPostorder.references rows).Nodup)
    (i : ℕ) (inside : i < rows.length) :
    (projectedHostPostordersProgram.run rows)[i]? = some (tree i).postorder := by
  rw [projectedHostPostordersProgram,
    AddressedPostorder.postordersProgram_exact_of_linearReferences projectedHostTokenBits rows linear read.1]
  exact read.postorders_get i inside

end SymPlGH.Record
