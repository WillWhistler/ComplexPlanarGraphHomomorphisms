module

public import SymPlGH.Problem.Projected.ProjectedHostArchiveRead

/-!
# Read the placed white layer after appending its projected instructions

Only the new owner is assigned a new tree. The literal white
row reads that tree between its outer projector and product,
and the older projected rows keep all their placed factors.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Complexity.Structured

/-- An appended projected row realizes its placed tree while
all earlier rows still read the same original owners. -/
theorem ProjectedHostArchiveRead.append {rows : List (List ProjectedHostLocalInstruction)}
    {tree : ℕ → ProjectedHostTree}
    (prior : ProjectedHostArchiveRead rows tree) (layer : List ProjectedHostLocalInstruction)
        (placed : ProjectedHostTree)
    (earlier : AddressedPostorder.EarlierReferences (rows ++ [layer]))
    (written : layer.flatMap (readProjectedHostInstruction (fun j => (tree j).postorder)) = placed.postorder) :
    ProjectedHostArchiveRead (rows ++ [layer]) (Function.update tree rows.length placed) := by
  refine ⟨earlier,?_⟩
  intro i row found
  have iBound : i ≤ rows.length := by
    have hi := (List.getElem?_eq_some_iff.mp found).1
    simp only [List.length_append,List.length_singleton] at hi
    omega
  have stable : row.flatMap (readProjectedHostInstruction (fun j =>
      (Function.update tree rows.length placed j).postorder)) =
      row.flatMap (readProjectedHostInstruction (fun j => (tree j).postorder)) := by
    apply List.flatMap_congr
    intro instruction used
    rcases instruction with token | owner
    · rfl
    · have below := earlier i row found owner (List.mem_filterMap.mpr ⟨.inr owner,used,rfl⟩)
      rw [readProjectedHostInstruction,readProjectedHostInstruction,Function.update_of_ne (below.trans_le iBound).ne]
  rw [stable]
  rcases lt_or_eq_of_le iBound with before | newest
  · rw [List.getElem?_append_left before] at found
    rw [Function.update_of_ne before.ne]
    exact prior.2 i row found
  · subst i
    rw [List.getElem?_append_right le_rfl,Nat.sub_self,List.getElem?_cons_zero] at found
    rw [← Option.some.inj found,Function.update_self]
    exact written

variable {Context : Type} (ctx : BitEncoding Context)
  (readOld : Program (Context × BoundHostSlot) (List ProjectedHostLocalInstruction)
    (prodBitEncoding ctx boundHostSlotBits) (listBitEncoding projectedHostLocalInstructionBits))

end SymPlGH.Record
