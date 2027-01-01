module

public import SymPlGH.Problem.ArchivedLinearPostorderBound

/-!
# Read placed host trees from one chronological archive

A saved row may have COPY factors, old child references and unary
passages. The placed tree of each owner has the literal postorder of
its row with those references resolved. The machine reads these trees
at their original owner indices.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH

private abbrev Archive := listBitEncoding (listBitEncoding archivedHostLocalInstructionBits)

/-- Each row realizes the placed tree at the same owner index
when read against the placed trees of its earlier arguments. -/
def ArchivedHostPhysicalRead (rows : List (List ArchivedHostLocalInstruction))
    (tree : ℕ → SavedHostTree) : Prop :=
  ∀ i (valid : i < rows.length),
    rows[i].flatMap (readArchivedHostInstruction (fun j => (tree j).postorder)) = (tree i).postorder

/-- Physical reads of placed host trees extend along appended archive rows. -/
theorem ArchivedHostPhysicalRead.append {rows : List (List ArchivedHostLocalInstruction)} {tree : ℕ → SavedHostTree}
    (old : ArchivedHostPhysicalRead rows tree) (row : List ArchivedHostLocalInstruction) (placed : SavedHostTree)
    (earlier : ArchivedHostEarlierReferences (rows ++ [row]))
    (literal : row.flatMap (readArchivedHostInstruction (fun j => (tree j).postorder)) = placed.postorder) :
    ArchivedHostPhysicalRead (rows ++ [row]) (Function.update tree rows.length placed) := by
  intro i fits
  have atMost : i ≤ rows.length := by
    simp only [List.length_append,List.length_singleton] at fits
    omega
  let source := (rows ++ [row])[i]
  have agree : source.flatMap (readArchivedHostInstruction (fun j =>
      (Function.update tree rows.length placed j).postorder)) =
      source.flatMap (readArchivedHostInstruction (fun j => (tree j).postorder)) := by
    rw [List.flatMap,List.flatMap]
    apply congrArg List.flatten
    apply List.map_congr_left
    intro instruction used
    cases instruction with
    | inl token => rfl
    | inr j =>
      have same := earlier i source (List.getElem?_eq_getElem fits) j
        (List.mem_filterMap.mpr ⟨.inr j,used,rfl⟩)
      rw [readArchivedHostInstruction,readArchivedHostInstruction,Function.update_of_ne (same.trans_le atMost).ne]
  change _ = (Function.update tree rows.length placed i).postorder
  rw [agree]
  by_cases retained : i < rows.length
  · dsimp only [source]
    rw [List.getElem_append_left retained,Function.update_of_ne retained.ne]
    exact old i retained
  · have atEnd : i = rows.length := le_antisymm atMost (Nat.le_of_not_gt retained)
    subst i
    have printed : (rows ++ [row])[rows.length]? = some row := by
      rw [List.getElem?_append_right le_rfl,Nat.sub_self,List.getElem?_cons_zero]
    have same : source = row := Option.some.inj ((List.getElem?_eq_getElem fits).symm.trans printed)
    rw [same,Function.update_self]
    exact literal

variable (rows : List (List ArchivedHostLocalInstruction)) (tree : ℕ → SavedHostTree)

end SymPlGH.Record
